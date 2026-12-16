module

public import Silmaril.SSA.RuleCorrespondence.HeapRules
import Silmaril.Proofs.SSA.RuleCorrespondence.Refill

/-!
# Overwriting an owned cell in a fixed frame

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions.md`
§4.8. See `NOTICES/KrishnaswamiSSA`. Values may contain names.
The temporary release does not interleave with another thread.
-/

public section

namespace SSA.RuleCorrespondence

open Nom SepAlg Ref SSA.Std
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type} [Nominal 𝔸 X]
  {w : Heap 𝔸} {l : 𝔸} {v : Val 𝔸} {s : Finset 𝔸} {t : (model 𝔸).T X}

/-- The whole heap is updated exactly once under either prefix, even if the
continuation faults or diverges. -/
theorem write_refill (hl : l ∈ w.dom) (ht : Supports (↑s : Set 𝔸) t) :
    (model 𝔸).M.out (Tree.bind ((model 𝔸).act SEOp.write (l, v)) fun _ => t) w =
      (model 𝔸).M.out (Tree.bind ((model 𝔸).exhale .unit (ptAnyF l)) fun _ =>
        Tree.bind ((model 𝔸).inhale .unit (ptF l v)) fun _ => t) w :=
  Proofs.write_refill hl ht

/-- An arbitrary refill immediately before an overwrite has no observable
effect on any supported continuation in the fixed-frame model. -/
theorem havoc_write (hl : l ∈ w.dom) (ht : Supports (↑s : Set 𝔸) t) :
    (model 𝔸).M.out (Tree.bind ((model 𝔸).havocT (ptAnyF l)) fun _ =>
        Tree.bind ((model 𝔸).act SEOp.write (l, v)) fun _ => t) w =
      (model 𝔸).M.out (Tree.bind ((model 𝔸).act SEOp.write (l, v)) fun _ => t) w :=
  Proofs.havoc_write hl ht

end SSA.RuleCorrespondence
