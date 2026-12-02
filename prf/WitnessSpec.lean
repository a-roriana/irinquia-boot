import Typing
import Semantics
import Runtime
import BridgeSpec

/-!
# Witnesses — the four representative end-to-end programs (specification)

The concrete programs, stores and machine configurations of the four witnesses of the
formalization, as *data*: nothing here is a proof.  They are part of the trusted computing
base and are audited together with the rest of `prf/*.lean`.

1. `lcProg`/`lcInit`/`lcFinal` — the linear-capability lifecycle;
2. `rfProg`/`rfInit`/`rfFinal`, `fixProg`/`fixInit` — mutable reference and fixed point;
3. `ccSlice`/`capInit`/`capFinal`/`capK1` — the single-shot delimited-continuation capture
   chain;
4. `wProto`/`wEnv`/`xProg`/`yFinal` — the unified Layer-2 fragment and its runtime run from
   the source initial store `srcS`.

Every derivation *about* these objects — typing, `BridgeFrag`, `StepStar` and no-trap —
lives in `Proofs/Witnesses.lean`.
-/

namespace Irinquia


/-- Store of the lifecycle witness: one empty active region. -/
def lcS : Store := [RegionState.active []]


/-- The lifecycle program `let x = allocLin 0 in consumeLin x`. -/
def lcProg : EExpr 0 := .letReg (.allocLin 0) (.consumeLin (.var 0))


/-- The initial machine state of the lifecycle witness. -/
def lcInit : MachineState := .running lcProg [] lcS []


/-- The store after allocating the capability. -/
def lcS1 : Store := storeAllocLinear lcS 0


/-- The store after entering the `let` region (the capability is bound). -/
def lcS2 : Store := lcS1 ++ [RegionState.active []]


/-- The store after consuming the capability. -/
def lcS3 : Store := storeConsumeLinear lcS2 ⟨0, 0⟩


/-- The final state: the capability is discharged and the region has been left. -/
def lcFinal : MachineState := .running (.val (.unit : EVal 0)) [] (storeFree lcS3 lcS1.length) []


/-- Store of the reference witness. -/
def rfS : Store := lcS


/-- **Mutable-reference program** `let x = refNew 0 #() in get x`: allocate a `l0` cell holding
    `()` and read it straight back. -/
def rfProg : EExpr 0 := .letReg (.refNew 0 (.unit : EVal 0)) (.get (.var 0))


/-- The initial state of the reference witness. -/
def rfInit : MachineState := .running rfProg [] rfS []


/-- The store after the allocation (region `0` holds the fresh cell). -/
def rfS1 : Store := storeAllocRef rfS 0 .unit


/-- The store after entering the `let` region (the location is bound). -/
def rfS2 : Store := rfS1 ++ [RegionState.active []]


/-- The final state of the reference witness: the value was read and the region left. -/
def rfFinal : MachineState := .running (.val (.unit : EVal 0)) [] (storeFree rfS2 1) []


/-- **Recursive fixed-point program** `fix (λx. #())`: one unfolding to `()`. -/
def fixProg : EExpr 0 := .fix (.lam (.val (.unit : EVal 1)))


/-- The initial state of the fixed-point witness (empty store, bound `0`). -/
def fixInit : MachineState := .running fixProg [] ([] : Store) []



/-! ## 3. Single-shot delimited continuation: `capture → promptReturn → letBind → resumeContD → letExit`

The cell below holds the captured slice `let x = #() in x` (a `unit`-context); resuming it
splices the slice back in front of the current stack and flips the cell's `used` flag, after
which the spliced slice runs to a final state.  The single-shot bookkeeping is the `used` field
plus `ContAccounting`, so re-entry into a used cell would be an accounting violation rather than
a machine trap — here the chain is fully inhabited.
-/

/-- The captured slice: `let x = #() in x`, a `unit`-context. -/
def ccSlice : List Frame := [.letCont (.val (.var 0))]


/-- Store of the capture witness. -/
def capS : Store := lcS ++ [RegionState.active []]


/-- The resume body stored below the prompt: `resume x 0 #()`. -/
def capEResume : EExpr 1 := .resume (.var 0) 0 (.unit : EVal 1)


/-- The capture stack: the canonical slice above prompt `1`, the resume binder below it. -/
def capF : List Frame := [.letCont (.val (.var 0)), .prompt 1, .letCont capEResume]


/-- The initial configuration, poised at `capture`. -/
def capInit : MachineState := .running (.capture) capF capS []


/-- The fresh cell allocated by capture. -/
def capK1 : List ContCell := contAlloc [] ccSlice


/-- The final state after leaving both let-regions. -/
def capFinal : MachineState :=
  .running (.val (.unit : EVal 0)) []
    (storeFree (storeFree (((storeFree capS 1) ++ [RegionState.active []]) ++ [RegionState.active []])
      (((storeFree capS 1) ++ [RegionState.active []]).length)) ((storeFree capS 1).length))
    (contMarkUsed capK1 0)



/-! ## 4. The unified Layer 2 fragment: closure, application, active algebra, references, `roll`/`unroll`

One closed program exercising every construct that the unified bridge adds:

```
let f = (λu. u) in                                -- closure + application (`vLam` / `tApp`)
withAlgAct (algAct .topReg aff 0 unit 0) in
  let x = refNew #() in                           -- mutable-reference allocation (`tNew`)
  let c = f #() in                                -- application of the closure
  let b = unroll (roll c) (w => w) in             -- iso-recursive `roll`/`unroll` round trip
  replace x b                                     -- write through the reference (`tReplace`)
```
-/

/-- A one-state, action-free protocol schema: the witness only needs `Δ.protos g = some proto`. -/
def wProto : ProtoSchema (Ty 0 0) where
  nP := 1
  nD := 1
  q0 := 0
  nActP := fun _ => 0
  nActD := fun _ => 0
  deltaP := fun _ k => nomatch k
  deltaD := fun _ k => nomatch k
  obligP := fun _ => .droppable
  obligD := fun _ => .droppable
  payloadP := fun _ k => nomatch k
  payloadD := fun _ k => nomatch k
  exitTy := fun _ k => nomatch k
  isResuming := fun _ => false
  onCycle := fun _ => false


/-- The type environment of the witness: every protocol id denotes `wProto`. -/
def wEnv : TyEnv 0 := { TyEnv.empty with protos := fun _ => some wProto }


/-! ## 9. A unified Layer 2 witness: `withAlgAct` + closure/application + `roll`/`unroll` +
`refNew`/`replace`

One closed program exercising every construct the unified fragment adds on top of the
reference lifecycle of witness 2:

```
let f = (λu. u) in                                -- closure + application (`vLam` / `tApp`)
withAlgAct (algAct .topReg aff 0 unit 0) in
  let x = refNew #() in                           -- mutable-reference allocation (`tNew`)
  let c = f #() in                                -- application of the closure
  let b = unroll (roll c) (w => w) in             -- iso-recursive `roll`/`unroll` round trip
  replace x b                                     -- write through the reference (`tReplace`)
```
-/

/-- The witness program. -/
def xProg : Expr 0 0 0 :=
  .letIn (.val (.lam .topReg Modality.any (.unit : Ty 0 0) (.val (.var 0))))
    (.withAlgAct .topReg (.algAct .topReg Modality.aff 0 (.unit : Ty 0 1) 0)
      (.letIn (.refNew .topReg (.unit : Val 0 2 2))
        (.letIn (.app (.var 2) (.unit : Val 0 3 3))
          (.letIn (.unroll (.roll (.unit : Ty 1 4) (.var 0)) (.val (.unit : Val 0 4 5)))
            (.replace (.var 2) (.var 0))))))


/-! ### 9.1 The run: `letPush`/`letBind` → `withAlgActEnter` → `refNewOk` → `appBeta` →
`unrollRoll` → `replaceOk` → region exits → `promptReturn` -/

def yS1 : Store := srcS ++ [RegionState.active []]

def yS2 : Store := yS1 ++ [RegionState.active []]

def yS3 : Store := storeAllocRef yS2 0 (.unit : EVal 0)

def yS4 : Store := yS3 ++ [RegionState.active []]

def yS5 : Store := yS4 ++ [RegionState.active []]

def yS6 : Store := yS5 ++ [RegionState.active []]

def yS7 : Store := storeUpdate yS6 ⟨0, 0⟩ (.unit : EVal 0)

def yS8 : Store := storeFree yS7 yS5.length

def yS9 : Store := storeFree yS8 yS4.length

def yS10 : Store := storeFree yS9 yS3.length

def yS11 : Store := storeFree yS10 yS1.length

def yS12 : Store := storeFree yS11 srcS.length


/-- The final state of the unified witness run. -/
def yFinal : MachineState := .running (.val (.unit : EVal 0)) [] yS12 []

end Irinquia
