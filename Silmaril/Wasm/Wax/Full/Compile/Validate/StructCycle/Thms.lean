module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.StructCycle.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.StructCycle

public section

namespace Silmaril.Wasm.Wax.Full.Validate.StructCycle

open Binary.Decode.NumericGroups

/-- Scope includes earlier groups and all members of this group.
Numeric suffixes cannot extend it. This verdict needs no binary size premise. -/
theorem checkTypes_iff (pre post : List Signature) (edges : List Nat) :
    checkTypes (types pre post edges) = .ok () ↔ ∀ i ∈ edges, i < pre.length + edges.length :=
  Proofs.Wasm.Wax.Full.Compile.Validate.StructCycle.checkTypes_iff pre post edges

/-- The types-only module has the same boundary for either descriptor setting. -/
theorem checkModule_iff (pre post : List Signature) (edges : List Nat) (cd : Bool) :
    checkModule { types := types pre post edges } cd = .ok ↔
      ∀ i ∈ edges, i < pre.length + edges.length :=
  Proofs.Wasm.Wax.Full.Compile.Validate.StructCycle.checkModule_iff pre post edges cd

/-- A reference to the suffix or beyond the table gives the same diagnostic
in the two production checkers. -/
theorem rejects (pre post : List Signature) (edges : List Nat) (cd : Bool)
    {i : Nat} (hi : i ∈ edges) (hout : pre.length + edges.length ≤ i) :
    ∃ msg, checkTypes (types pre post edges) = .error msg ∧
      checkModule { types := types pre post edges } cd = .invalid msg :=
  Proofs.Wasm.Wax.Full.Compile.Validate.StructCycle.rejects pre post edges cd hi hout

/-- Every directed cycle in this family passes both production checkers. -/
theorem cycle_ok (pre post : List Signature) (n : Nat) (hn : 2 ≤ n) (cd : Bool) :
    checkTypes (cycle pre post n hn) = .ok () ∧
      checkModule { types := cycle pre post n hn } cd = .ok :=
  Proofs.Wasm.Wax.Full.Compile.Validate.StructCycle.cycle_ok pre post n hn cd

/-- Two members specialize to the mutually referring pair. -/
theorem cycle_two (pre post : List Signature) :
    cycle pre post 2 (by decide) = StructPair.types pre post (pre.length + 1) pre.length :=
  Proofs.Wasm.Wax.Full.Compile.Validate.StructCycle.cycle_two pre post

/-- One group contributes n absolute type slots in the checker environment. -/
theorem counts (pre post : List Signature) (n : Nat) (hn : 2 ≤ n) :
    (cycle pre post n hn).length = pre.length + 1 + post.length ∧
      (TypeEnv.ofGroups (cycle pre post n hn)).types.size = pre.length + n + post.length :=
  Proofs.Wasm.Wax.Full.Compile.Validate.StructCycle.counts pre post n hn

/-- Both endpoints resolve to their declared structs in the checker environment.
The successor advances one slot or wraps to the base, and is never the source. -/
theorem edge (pre post : List Signature) (n : Nat) (hn : 2 ≤ n) (j : Nat) (hj : j < n) :
    let base := pre.length
    let t := next base n j
    let env := TypeEnv.ofGroups (cycle pre post n hn)
    t = (if j + 1 < n then base + (j + 1) else base) ∧
      base ≤ t ∧ t < base + n ∧ t ≠ base + j ∧
      env.types[base + j]? = some (StructPair.member t) ∧
      env.types[t]? = some (StructPair.member (next base n ((j + 1) % n))) :=
  Proofs.Wasm.Wax.Full.Compile.Validate.StructCycle.edge pre post n hn j hj

/-- The suffix is present at the shifted absolute indices even though edges
from this group to those indices are invalid. -/
theorem suffix (pre post : List Signature) (edges : List Nat) (j : Nat) :
    (TypeEnv.ofGroups (types pre post edges)).types[pre.length + edges.length + j]? =
      (TypeEnv.ofGroups (post.map single)).types[j]? :=
  Proofs.Wasm.Wax.Full.Compile.Validate.StructCycle.suffix pre post edges j

end Silmaril.Wasm.Wax.Full.Validate.StructCycle
