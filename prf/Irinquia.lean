import Modality
import Region
import Protocol
import ProtocolSpec
import LinearSpec
import BridgeSpec
import WitnessSpec
import Types
import Usage
import Syntax
import Typing
import Semantics
import Runtime
import Proofs.Runtime
import Proofs.Modality
import Proofs.Region
import Proofs.Types
import Proofs.Usage
import Proofs.Protocol
import Proofs.Metatheory
import Proofs.CellsMono
import Proofs.LevelUsage
import Proofs.LinAccounting
import Proofs.RValOblig
import Proofs.ObligFn
import Proofs.StoreLinear
import Proofs.Soundness
import Proofs.ContLinear
import Proofs.MainSoundness
import Proofs.Bridge
import Proofs.Witnesses
import Theorems

/-!
# `irinquia` — entry point

Layer 0 (static core), Layer 1 (dynamic CEK machine and its safety), the single Layer 2 → 1
erasure bridge, the four representative witnesses and the paper-style theorem catalogue.
-/
