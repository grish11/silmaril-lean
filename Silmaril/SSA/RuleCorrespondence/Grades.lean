module

public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
import Silmaril.Proofs.SSA.RuleCorrespondence.Grades

/-!
# Uniform effects for the base calculus

New derivations of the earlier rules in Neel Krishnaswami's *ssa-v2*,
`notes/lab-assertions.md` §3.9. See `NOTICES/KrishnaswamiSSA`.
A uniform grade is attached to every arrow in a possibly nested label.
-/

public section

namespace SSA.RuleCorrespondence

open Ref Nom
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {m : Mode}
  {l k j : S.LTy} {L : LTyR I Γ l} {K : LTyR I Γ k} {M : LTyR I Γ j}
  {a b : E.E Γ}

/-- One grade for either projection. No completeness of the effect order is needed. -/
theorem uniform_pair {t : RTm I Γ l (.lab k)} {s : RTm I Γ l (.lab j)}
    (ht : Der Sg E (.lab m L t (K.set (E.fx a))))
    (hs : Der Sg E (.lab m L s (M.set (E.fx b)))) :
    Der Sg E (.lab m L (.pair t s) ((K.prod M).set (E.fx (E.join a b)))) :=
  Proofs.uniform_pair ht hs

/-- The region runs first. Its unit-graded exits are replaced by the block's grade. -/
theorem uniform_region {t : RTm I Γ l (.lab k)} {r : RTm I Γ k .reg} {P : Assn I Γ}
    (ht : Der Sg E (.lab m L t (K.set (E.fx b))))
    (hr : Der Sg E (.reg m (K.set Fx.one) r P a)) :
    Der Sg E (.reg m L (.slet t r) P (E.seq a b)) :=
  Proofs.uniform_region ht hr

/-- Sequencing in the label judgement, at every entry of the block. -/
theorem uniform_label {t : RTm I Γ l (.lab k)} {s : RTm I Γ k (.lab j)}
    (ht : Der Sg E (.lab m L t (K.set (E.fx b))))
    (hs : Der Sg E (.lab m (K.set Fx.one) s (M.set (E.fx a)))) :
    Der Sg E (.lab m L (.slet t s) (M.set (E.fx (E.seq a b)))) :=
  Proofs.uniform_label ht hs

/-- The old iteration bound for arbitrary records of entries and exits.
Only the predicate projections of sequence and star are used. -/
theorem uniform_fix {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k j) (.lab j)}
    (hs : Der Sg E (.lab .part L s (K.set (E.fx b))))
    (ht : Der Sg E (.lab .part ((K.prod M).set Fx.one) t (M.set (E.fx a)))) :
    Der Sg E (.lab .part L (.fix s t) (M.set (E.fx (E.seq (E.star a) b)))) :=
  Proofs.uniform_fix hs ht

variable {O : S.Ty} {N : LTyR I (O :: Γ) j} {ρ : I.ty O → I.ty O → Prop}
  {hρ : ∀ (π : FinPerm 𝔸) x y, ρ x y → ρ (π • x) (π • y)}

/-- The variant rule with a uniform bound independent of the variant parameter. -/
theorem uniform_fix_total {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k j) (.lab j)}
    (wf : WellFounded ρ)
    (hs : Der Sg E (.lab .tot L s (K.set (E.fx b))))
    (ht : Der Sg E (.lab .tot ((K.wk.prod (N.lower ρ hρ)).set Fx.one) t.wk (N.set (E.fx a)))) :
    Der Sg E (.lab .tot L (.fix s t) (N.ex.set (E.fx (E.seq (E.star a) b)))) :=
  Proofs.uniform_fix_total wf hs ht

end SSA.RuleCorrespondence
