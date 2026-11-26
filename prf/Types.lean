import Modality
import Region
import Protocol

namespace Irinquia

/-- Representation kinds (`Type ≤_K Unsized`). -/
inductive Kind where
  | type
  | unsized
  deriving DecidableEq, Repr, BEq

def Kind.sub : Kind → Kind → Bool
  | .type, _ => true
  | .unsized, .unsized => true
  | .unsized, .type => false

/-- Core ANF types intrinsically scoped in both type variables `tv` and lexical region depth `d`. -/
inductive Ty : (tv d : Nat) → Type where
  | var       {tv d : Nat} (idx : Fin tv) : Ty tv d
  | unit      {tv d : Nat} : Ty tv d
  | bot       {tv d : Nat} : Ty tv d
  | prod      {tv d : Nat} (a b : Ty tv d) : Ty tv d
  | sum       {tv d : Nat} (a b : Ty tv d) : Ty tv d
  | mu        {tv d : Nat} (body : Ty (tv + 1) d) : Ty tv d
  | arrow     {tv d : Nat} (r : Reg d) (m : Modality) (a b : Ty tv d) : Ty tv d
  | forallTy  {tv d : Nat} (k : Kind) (body : Ty (tv + 1) d) : Ty tv d
  | forallReg {tv d : Nat} (r : Reg d) (m : Modality) (bound : Reg d) (body : Ty tv d) : Ty tv d
  | forallMod {tv d : Nat} (m1 m2 : Modality) (body : Ty tv d) : Ty tv d
  | forallSig {tv d : Nat} (sig : SigId) (body : Ty tv d) : Ty tv d
  | algPass   {tv d : Nat} (r : Reg d) (m : Modality) (sig : SigId) (aid : AlgId) : Ty tv d
  | algAct    {tv d : Nat} (r : Reg d) (m : Modality) (g : ProtoId) (ret : Ty tv d) (aid : AlgId) : Ty tv d
  | dyn       {tv d : Nat} (sig : SigId) (ret : Ty tv d) : Ty tv d
  | ref       {tv d : Nat} (r : Reg d) (m : Modality) (a : Ty tv d) : Ty tv d
  | contP     {tv d : Nat} (r : Reg d) (m : Modality) (g : ProtoId) (qP : StateId) : Ty tv d
  | contD     {tv d : Nat} (r : Reg d) (m : Modality) (g : ProtoId) (qD : StateId) (ret : Ty tv d) : Ty tv d
  deriving DecidableEq, Repr, BEq

/-- Intrinsically type-variable-scoped constraint context `Δ` at type-var depth `tv`. -/
structure TyEnv (tv : Nat) where
  tyKinds     : Fin tv → Kind
  tyModBounds : Fin tv → Modality
  protos      : ProtoId → Option (ProtoSchema (Ty 0 0))

namespace TyEnv

def empty : TyEnv 0 :=
  ⟨Fin.elim0, Fin.elim0, fun _ => none⟩

def extendTy {tv : Nat} (Δ : TyEnv tv) (k : Kind) (m : Modality := Modality.lin) : TyEnv (tv + 1) :=
  { tyKinds     := Fin.cases k Δ.tyKinds
  , tyModBounds := Fin.cases m Δ.tyModBounds
  , protos      := Δ.protos }

end TyEnv

/-- Intrinsic type modality `tyMod(Δ, A)`. -/
def tyMod {tv d : Nat} (Δ : TyEnv tv) : Ty tv d → Modality
  | .var i             => Δ.tyModBounds i
  | .unit              => Modality.any
  | .bot               => Modality.any
  | .prod a b          => Modality.meet (tyMod Δ a) (tyMod Δ b)
  | .sum a b           => Modality.meet (tyMod Δ a) (tyMod Δ b)
  | .mu body           => tyMod (Δ.extendTy .type) body
  | .arrow _ m _ _     => m
  | .forallTy k body   => tyMod (Δ.extendTy k) body
  | .forallReg _ m _ _ => m
  | .forallMod _ _ a   => tyMod Δ a
  | .forallSig _ a     => tyMod Δ a
  | .algPass _ m _ _   => m
  | .algAct _ m _ _ _  => m
  | .dyn _ _           => Modality.lin
  | .ref _ m _         => m
  | .contP _ m _ _     => m
  | .contD _ m _ _ _   => m

namespace Ty

/-- `+1` region-index lifting `shift_R : Ty tv d → Ty tv (d + 1)`. -/
def shiftR {tv d : Nat} : Ty tv d → Ty tv (d + 1)
  | .var i              => .var i
  | .unit               => .unit
  | .bot                => .bot
  | .prod a b           => .prod a.shiftR b.shiftR
  | .sum a b            => .sum a.shiftR b.shiftR
  | .mu body            => .mu body.shiftR
  | .arrow r m a b      => .arrow r.shift m a.shiftR b.shiftR
  | .forallTy k body    => .forallTy k body.shiftR
  | .forallReg r m b a  => .forallReg r.shift m b.shift a.shiftR
  | .forallMod m1 m2 a  => .forallMod m1 m2 a.shiftR
  | .forallSig s a      => .forallSig s a.shiftR
  | .algPass r m s aid  => .algPass r.shift m s aid
  | .algAct r m g b aid => .algAct r.shift m g b.shiftR aid
  | .dyn s b            => .dyn s b.shiftR
  | .ref r m a          => .ref r.shift m a.shiftR
  | .contP r m g q      => .contP r.shift m g q
  | .contD r m g q b    => .contD r.shift m g q b.shiftR

/-- Lift type variables `Ty tv d → Ty (tv + 1) d` under a binder. -/
def shiftTV {tv d : Nat} : Ty tv d → Ty (tv + 1) d
  | .var i              => .var i.succ
  | .unit               => .unit
  | .bot                => .bot
  | .prod a b           => .prod a.shiftTV b.shiftTV
  | .sum a b            => .sum a.shiftTV b.shiftTV
  | .mu body            => .mu body.shiftTV
  | .arrow r m a b      => .arrow r m a.shiftTV b.shiftTV
  | .forallTy k body    => .forallTy k body.shiftTV
  | .forallReg r m b a  => .forallReg r m b a.shiftTV
  | .forallMod m1 m2 a  => .forallMod m1 m2 a.shiftTV
  | .forallSig s a      => .forallSig s a.shiftTV
  | .algPass r m s aid  => .algPass r m s aid
  | .algAct r m g b aid => .algAct r m g b.shiftTV aid
  | .dyn s b            => .dyn s b.shiftTV
  | .ref r m a          => .ref r m a.shiftTV
  | .contP r m g q      => .contP r m g q
  | .contD r m g q b    => .contD r m g q b.shiftTV

/-- Lift a closed `Ty 0 0` (e.g. protocol payload) into any `(tv, d)`. -/
def liftClosedTV : (tv : Nat) → Ty 0 0 → Ty tv 0
  | 0, a => a
  | tv + 1, a => (liftClosedTV tv a).shiftTV

def liftClosed (tv : Nat) : (d : Nat) → Ty 0 0 → Ty tv d
  | 0, a => liftClosedTV tv a
  | d + 1, a => (liftClosed tv d a).shiftR

/-- Computable type strengthening `strengthen : Ty tv (d + 1) → Option (Ty tv d)`. -/
def strengthen {tv d : Nat} : Ty tv (d + 1) → Option (Ty tv d)
  | .var i => some (.var i)
  | .unit  => some .unit
  | .bot   => some .bot
  | .prod a b => do return .prod (← a.strengthen) (← b.strengthen)
  | .sum a b  => do return .sum (← a.strengthen) (← b.strengthen)
  | .mu body  => do return .mu (← body.strengthen)
  | .forallTy k body => do return .forallTy k (← body.strengthen)
  | .forallMod m1 m2 a => do return .forallMod m1 m2 (← a.strengthen)
  | .forallSig s a => do return .forallSig s (← a.strengthen)
  | .arrow r m a b => do return .arrow (← r.strengthen) m (← a.strengthen) (← b.strengthen)
  | .forallReg r m b a => do return .forallReg (← r.strengthen) m (← b.strengthen) (← a.strengthen)
  | .algPass r m s aid => do return .algPass (← r.strengthen) m s aid
  | .algAct r m g b aid => do return .algAct (← r.strengthen) m g (← b.strengthen) aid
  | .dyn s b => do return .dyn s (← b.strengthen)
  | .ref r m a => do return .ref (← r.strengthen) m (← a.strengthen)
  | .contP r m g q => do return .contP (← r.strengthen) m g q
  | .contD r m g q b => do return .contD (← r.strengthen) m g q (← b.strengthen)

/-- Computable predicate: every local region in `A` strictly exceeds `k` (`WfAt(k + 1, A)`). -/
def survivesCut {tv d : Nat} (k : Fin d) : Ty tv d → Bool
  | .var _              => true
  | .unit               => true
  | .bot                => true
  | .prod a b           => a.survivesCut k && b.survivesCut k
  | .sum a b            => a.survivesCut k && b.survivesCut k
  | .mu body            => body.survivesCut k
  | .forallTy _ body    => body.survivesCut k
  | .forallMod _ _ a    => a.survivesCut k
  | .forallSig _ a      => a.survivesCut k
  | .arrow r _ a b      => r.survivesCut k && a.survivesCut k && b.survivesCut k
  | .forallReg r _ b a  => r.survivesCut k && b.survivesCut k && a.survivesCut k
  | .algPass r _ _ _    => r.survivesCut k
  | .algAct r _ _ b _   => r.survivesCut k && b.survivesCut k
  | .dyn _ b            => b.survivesCut k
  | .ref r _ a          => r.survivesCut k && a.survivesCut k
  | .contP r _ _ _      => r.survivesCut k
  | .contD r _ _ _ b    => r.survivesCut k && b.survivesCut k

/-- Computable `WfAt(bound, A)`: every region in `A` is `≥_F bound`. -/
def wfAt {tv d : Nat} (bound : Reg d) : Ty tv d → Bool
  | .var _              => true
  | .unit               => true
  | .bot                => true
  | .prod a b           => a.wfAt bound && b.wfAt bound
  | .sum a b            => a.wfAt bound && b.wfAt bound
  | .mu body            => body.wfAt bound
  | .forallTy _ body    => body.wfAt bound
  | .forallMod _ _ a    => a.wfAt bound
  | .forallSig _ a      => a.wfAt bound
  | .arrow r _ a b      => r.wfAt bound && a.wfAt bound && b.wfAt bound
  | .forallReg r _ b a  => r.wfAt bound && b.wfAt bound && a.wfAt bound
  | .algPass r _ _ _    => r.wfAt bound
  | .algAct r _ _ b _   => r.wfAt bound && b.wfAt bound
  | .dyn _ b            => b.wfAt bound
  | .ref r _ a          => r.wfAt bound && a.wfAt bound
  | .contP r _ _ _      => r.wfAt bound
  | .contD r _ _ _ b    => r.wfAt bound && b.wfAt bound

end Ty

/-- Representation kinding judgment `Δ ⊢ A :: κ`. -/
inductive Kinding : {tv d : Nat} → TyEnv tv → Ty tv d → Kind → Prop where
  | sub       : Kinding Δ a .type → Kinding Δ a .unsized
  | var       : Kinding Δ (.var i) (Δ.tyKinds i)
  | unit      : Kinding Δ .unit .type
  | bot       : Kinding Δ .bot .type
  | prod      : Kinding Δ a .type → Kinding Δ b .type → Kinding Δ (.prod a b) .type
  | sum       : Kinding Δ a .type → Kinding Δ b .type → Kinding Δ (.sum a b) .type
  | mu        : Kinding (Δ.extendTy .type) a .type → Kinding Δ (.mu a) .type
  | arrow     : Kinding Δ a .type → Kinding Δ b .type → Kinding Δ (.arrow r m a b) .type
  | forallTy  : Kinding (Δ.extendTy k) a .type → Kinding Δ (.forallTy k a) .type
  | forallReg : Kinding Δ a .type → Kinding Δ (.forallReg r m b a) .type
  | forallMod : Kinding Δ a .type → Kinding Δ (.forallMod m1 m2 a) .type
  | forallSig : Kinding Δ a .type → Kinding Δ (.forallSig s a) .type
  | algPass   : Kinding Δ (.algPass r m s aid) .type
  | algAct    : Kinding Δ b .type → Kinding Δ (.algAct r m g b aid) .type
  | dyn       : Kinding Δ b .type → Kinding Δ (.dyn s b) .unsized
  | ref       : Kinding Δ a .unsized → Kinding Δ (.ref r m a) .type
  | contP     : Kinding Δ (.contP r m g q) .type
  | contD     : Kinding Δ b .type → Kinding Δ (.contD r m g q b) .type

end Irinquia
