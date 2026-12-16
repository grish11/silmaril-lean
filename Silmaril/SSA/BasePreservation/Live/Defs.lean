module

public import Silmaril.SSA.BasePreservation.Escape.Thms

/-!
# Live names in one-name replacement

New results on Neel Krishnaswami's *ssa-v2*, base S2 and the rule of §4.10.
See `NOTICES/KrishnaswamiSSA` and the public comparison `base-live-names.md`.
-/

@[expose] public section

namespace SSA.BasePreservation.Live

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Δ : Ctx sig} (s : Site N)

/-- There is a successful unframed outcome with no surviving bound name.
The run itself may generate and discard names. -/
def Unbound (γ : (model N).env s.Γ) (p : Heap N) : Prop :=
  ∃ x : (model N).ty s.A, ∃ q : Heap N, (model N).M.ExitsTo (s.c.den γ) p (Res.mk ∅ (x, q))

/-- At least one such outcome at each admissible input. -/
def ReturnsUnbound : Prop := ∀ γ p, p ∈ s.P.sat γ → Unbound s γ p

/-- The target context knows a new name at an admitted input where the
producer has no unbound outcome. -/
def Exposes (σ : Subst s.Γ Δ) : Prop :=
  ∃ (δ : (model N).env Δ) (p : Heap N) (a : N),
    let γ := (model N).substEnv σ δ
    p ∈ s.P.sat γ ∧ a ∈ supp δ ∧ a ∉ supp γ ∧ ¬ Unbound s γ p

end SSA.BasePreservation.Live
