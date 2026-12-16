module

public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

/-!
# Uniform effects for the base calculus

New derivations of the earlier rules in Neel Krishnaswami's *ssa-v2*,
`notes/lab-assertions.md` §3.9. See `NOTICES/KrishnaswamiSSA`.
A uniform grade is attached to every arrow in a possibly nested label.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Ref Nom
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {m : Mode}
  {l k j : S.LTy} {L : LTyR I Γ l} {K : LTyR I Γ k} {M : LTyR I Γ j}
  {a b : E.E Γ}

private theorem set_mono (K : LTyR I Γ k) {φ ψ : Fx} (h : φ.le ψ) :
    SubD (K.set φ) (K.set ψ) := by
  induction K with
  | top => exact .top
  | arr => exact .arr (fun _ _ h => h) h
  | prod _ _ i j => exact .prod i j

private theorem set_then (K : LTyR I Γ k) (φ ψ : Fx) :
    (K.set φ).seq ψ = K.set (φ.both ψ) := by
  induction K with
  | top | arr => rfl
  | prod _ _ i j => exact congrArg₂ LTyR.prod i j

private theorem unit_then (K : LTyR I Γ k) (φ : Fx) :
    (K.set Fx.one).seq φ = K.set φ := by
  rw [set_then]
  simp [Fx.one, Fx.both]

/-- One grade for either projection. No completeness of the effect order is needed. -/
theorem uniform_pair {t : RTm I Γ l (.lab k)} {s : RTm I Γ l (.lab j)}
    (ht : Der Sg E (.lab m L t (K.set (E.fx a))))
    (hs : Der Sg E (.lab m L s (M.set (E.fx b)))) :
    Der Sg E (.lab m L (.pair t s) ((K.prod M).set (E.fx (E.join a b)))) := by
  exact .pair
    (.subLab ht (set_mono K ((Fx.both_le_left _ _).trans (E.fx_join a b))))
    (.subLab hs (set_mono M ((Fx.both_le_right _ _).trans (E.fx_join a b))))

/-- The region runs first. Its unit-graded exits are replaced by the block's grade. -/
theorem uniform_region {t : RTm I Γ l (.lab k)} {r : RTm I Γ k .reg} {P : Assn I Γ}
    (ht : Der Sg E (.lab m L t (K.set (E.fx b))))
    (hr : Der Sg E (.reg m (K.set Fx.one) r P a)) :
    Der Sg E (.reg m L (.slet t r) P (E.seq a b)) := by
  have h := hr.thenReg b
  rw [unit_then] at h
  exact .sletReg ht h

/-- Sequencing in the label judgement, at every entry of the block. -/
theorem uniform_label {t : RTm I Γ l (.lab k)} {s : RTm I Γ k (.lab j)}
    (ht : Der Sg E (.lab m L t (K.set (E.fx b))))
    (hs : Der Sg E (.lab m (K.set Fx.one) s (M.set (E.fx a)))) :
    Der Sg E (.lab m L (.slet t s) (M.set (E.fx (E.seq a b)))) := by
  have h := hs.thenLab (E.fx b)
  rw [unit_then, set_then] at h
  exact .sletLab ht (.subLab h (set_mono M (E.fx_seq a b)))

private theorem loop_bound (a b : E.E Γ) :
    ((E.fx a).both (E.fx (E.seq (E.star a) b))).le (E.fx (E.seq (E.star a) b)) := by
  apply Fx.le_iff.mpr
  intro π hπ
  apply Fx.has_both.mpr
  refine ⟨?_, hπ⟩
  cases π <;> exact E.pred_star _ a (E.pred_seq _ _ _ hπ).1

/-- The old iteration bound for arbitrary records of entries and exits.
Only the predicate projections of sequence and star are used. -/
theorem uniform_fix {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k j) (.lab j)}
    (hs : Der Sg E (.lab .part L s (K.set (E.fx b))))
    (ht : Der Sg E (.lab .part ((K.prod M).set Fx.one) t (M.set (E.fx a)))) :
    Der Sg E (.lab .part L (.fix s t) (M.set (E.fx (E.seq (E.star a) b)))) := by
  have h := ht.thenLab (E.fx (E.seq (E.star a) b))
  rw [unit_then, set_then] at h
  exact .fix (.subLab hs (set_mono K ((Fx.both_le_right _ _).trans (E.fx_seq _ _))))
    (.subLab h (set_mono M (loop_bound a b)))

variable {O : S.Ty} {N : LTyR I (O :: Γ) j} {ρ : I.ty O → I.ty O → Prop}
  {hρ : ∀ (π : FinPerm 𝔸) x y, ρ x y → ρ (π • x) (π • y)}

private theorem set_wk (K : LTyR I Γ k) (φ : Fx) :
    (K.set φ).wk (A := O) = K.wk.set φ := by
  induction K with
  | top | arr => rfl
  | prod _ _ i j => exact congrArg₂ LTyR.prod i j

private theorem set_lower (N : LTyR I (O :: Γ) j) (φ : Fx) :
    (N.set φ).lower ρ hρ = (N.lower ρ hρ).set φ := by
  induction N with
  | top | arr => rfl
  | prod _ _ i j => exact congrArg₂ LTyR.prod i j

private theorem set_ex (N : LTyR I (O :: Γ) j) (φ : Fx) :
    (N.set φ).ex = N.ex.set φ := by
  induction N with
  | top | arr => rfl
  | prod _ _ i j => exact congrArg₂ LTyR.prod i j

/-- The variant rule with a uniform bound independent of the variant parameter. -/
theorem uniform_fix_total {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k j) (.lab j)}
    (wf : WellFounded ρ)
    (hs : Der Sg E (.lab .tot L s (K.set (E.fx b))))
    (ht : Der Sg E (.lab .tot ((K.wk.prod (N.lower ρ hρ)).set Fx.one) t.wk (N.set (E.fx a)))) :
    Der Sg E (.lab .tot L (.fix s t) (N.ex.set (E.fx (E.seq (E.star a) b)))) := by
  let φ := E.fx (E.seq (E.star a) b)
  have h := ht.thenLab φ
  rw [unit_then, set_then] at h
  rw [← set_ex]
  refine .fixTotal ρ hρ wf
    (.subLab hs (set_mono K ((Fx.both_le_right _ _).trans (E.fx_seq (E.star a) b)))) ?_
  rw [set_wk, set_lower]
  exact .subLab h (set_mono N (loop_bound a b))

end SSA.RuleCorrespondence.Proofs
