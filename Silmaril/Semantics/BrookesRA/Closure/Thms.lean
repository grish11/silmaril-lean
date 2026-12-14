module

public import Silmaril.Semantics.BrookesRA.Closure.Defs

import Silmaril.Proofs.Semantics.BrookesRA.Closure.Basic

public section

namespace Silmaril.Semantics.BrookesRA

variable {L V : Type} {M N : Model} {P Q : Frame L V → Prop} {t : Frame L V}

/-- Lemma 7.6. Only the larger view needs to avoid the open interval. -/
theorem pull_le {a b : View L} {e : Message L V} (he : e.valid) (hab : a ≤ b)
    (avoid : b e.loc ≤ e.start ∨ e.time ≤ b e.loc) : pull e a ≤ pull e b :=
  Proofs.pull_le he hab avoid

theorem close_valid (h : Close M P t) : Valid t :=
  Proofs.close_valid h

theorem close_least (seed : ∀ s, Valid s → P s → Q s)
    (stable : ∀ s u, Q s → rewrite M s u → Valid u → Q u)
    (h : Close M P t) : Q t :=
  Proofs.close_least seed stable h

theorem close_mono (rules : ∀ s u : Frame L V, rewrite M s u → rewrite N s u)
    (seeds : ∀ s, P s → Q s) (h : Close M P t) : Close N Q t :=
  Proofs.close_mono rules seeds h

theorem close_idem : Close M (Close M P) t ↔ Close M P t :=
  Proofs.close_idem

theorem close_null : Close .null P t ↔ Valid t ∧ P t :=
  Proofs.close_null

theorem concrete_into_abstract (h : Close .concrete P t) : Close .abstract P t :=
  Proofs.concrete_into_abstract h

end Silmaril.Semantics.BrookesRA
