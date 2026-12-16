module

public import Silmaril.SSA.MorphismCompleteness.Entailments

/-!
# Typicality reflects every expressible entailment

New proof for Neel Krishnaswami's C1. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness.Entailments.Proofs

open _root_.SSA Ref
open AssertionCompleteness (Language Interpretation realize jumps_iff)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S}

/-- Both real endpoints have independent total typings, even for models
in which the entailment fails. -/
theorem typed (sg : Specs I) (e : EffAlg I) (P Q : Assn I Γ) (b : Bool) :
    Der sg e (.reg .tot (.arr (Tag S) .top .one) (realize I (jump S Γ b)) (probe P Q) e.one) := by
  exact (Der.stoup.app _ (Fx.one_le _)).conseq (fun _ _ _ => trivial)

/-- A single pair of pure jumps detects failure of an arbitrary entailment. -/
theorem probe_iff (P Q : Assn I Γ) :
    EqReg (.arr (Tag S) .top .one) (realize I (jump S Γ true)) (realize I (jump S Γ false))
      (probe P Q) ↔ P.Entails Q := by
  change EqReg _ (.app .stoup (.var .z)) (.app .stoup (.inl .unit)) _ ↔ _
  rw [jumps_iff]
  constructor
  · intro h γ w hw
    by_contra hn
    have bad := h.2 (γ, Sum.inr ()) ⟨w, .inr ⟨hw, hn⟩⟩
    simp only [Model.val, Model.var, reduceCtorEq] at bad
  · intro h
    refine ⟨fun _ _ _ => trivial, ?_⟩
    rintro ⟨γ, x⟩ ⟨w, ok | ⟨a, b⟩⟩
    · exact ok
    · exact (b (h γ a)).elim

/-- A class with a typical standard model must preserve its entailments
whenever the common language expresses the probe and the free exit. -/
theorem preserves {K : Type*} {V : K → Interpretation S} {A : Language V} {std : K}
    (typ : A.Typical std) (P Q : ∀ i, Assn (V i).model Γ)
    (p : A.Pre (Tag S :: Γ)) (l : A.Post (Tag S :: Γ) (.arr (Tag S)))
    (hp : ∀ i, A.pre i p = probe (P i) (Q i)) (hl : ∀ i, A.post i l = .arr _ .top .one)
    (h : (P std).Entails (Q std)) (i : K) : (P i).Entails (Q i) := by
  have eq (j : K) : A.Valid j l (jump S Γ true) (jump S Γ false) p ↔ (P j).Entails (Q j) := by
    rw [Language.Valid, hp, hl, probe_iff]
  exact (eq i).mp (typ l _ _ p ((eq std).mpr h) i)

end Silmaril.SSA.MorphismCompleteness.Entailments.Proofs
