module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs

@[expose] public section

/-! # T5's open proof obligations, stated

These are T5's open obligations, as the repository's `Task` convention asks. Each is a
proposition, not an assumption: nothing on `main` depends on one being true. A theorem
that uses one takes it as a hypothesis.

* `Task.typeDefsWf`: type definitions that pass their checks form a well-formed type
  environment. `checkTypes` enforces `Wf` at run time with `checkWf`, so every theorem
  about accepted modules already holds without it. With it, that run-time check is
  redundant (`checkTypes_eq_of_typeDefsWf`).
* The metadata byte-offset obligation is `Task.metadataReadback`. It is stated in
  `Validate/MetadataJoin`, beside the decoder interface it mentions, so that the
  validator does not import the decoder.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- Type definitions that `checkTypeDefs` accepts form a well-formed environment. This
should follow from how `canonTable` builds its keys (kind and canonical supertype class
are part of the key). -/
def Task.typeDefsWf : Prop :=
  ∀ gs : List BRecType, checkTypeDefs (gs.map eraseRec) = .ok () → (TypeEnv.ofGroups gs).Wf

end Silmaril.Wasm.Wax.Full.Validate
