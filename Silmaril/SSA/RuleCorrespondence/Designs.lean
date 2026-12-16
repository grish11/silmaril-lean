module

public import Silmaril.SSA.RuleCorrespondence.Defs
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Std.Specs.Thms
import Silmaril.Proofs.SSA.RuleCorrespondence.Designs

/-!
# Alternative loop syntax and name availability

New comparisons for Neel Krishnaswami's *ssa-v2*,
`notes/lab-assertions-issues.md` §§3–4. See `NOTICES/KrishnaswamiSSA`.
Unary fix is expressible in the pinned rules. Inhale that sees the
whole state changes the step relation.
-/

public section

namespace SSA.RuleCorrespondence

open Ref Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k j : S.LTy} {Sg : Specs I} {E : EffAlg I}
  {L : LTyR I Γ l} {K : LTyR I Γ k} {M : LTyR I Γ j}
  {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k j) (.lab j)}

/-- Equality of trees, before comparing outcomes. -/
theorem unary_den (γ : I.env Γ) :
    (RTm.fix s t).den γ = (RTm.slet s (.fix .stoup t)).den γ :=
  RTm.den_ssubst (.fix .stoup t) s γ

/-- Both partial typings use the very same entry and exit grades. -/
theorem unary_fix (hs : Der Sg E (.lab .part L s K)) (ht : Der Sg E (.lab .part (.prod K M) t M)) :
    Der Sg E (.eqLab L (.slet s (.fix .stoup t)) (.fix s t) M) :=
  .stoupBetaLab (.sletLab hs (.fix .stoup ht)) (.fix hs ht)

/-- In total mode the same variant types both forms. -/
theorem unary_total {O : S.Ty} {N : LTyR I (O :: Γ) j}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) x y, ρ x y → ρ (π • x) (π • y))
    (wf : WellFounded ρ) (hs : Der Sg E (.lab .tot L s K))
    (ht : Der Sg E (.lab .tot (.prod K.wk (N.lower ρ hρ)) t.wk N)) :
    Der Sg E (.lab .tot L (.slet s (.fix .stoup t)) N.ex) ∧
    Der Sg E (.lab .tot L (.fix s t) N.ex) :=
  ⟨.sletLab hs (.fixTotal ρ hρ wf .stoup ht), .fixTotal ρ hρ wf hs ht⟩

variable {X : Type} [Nominal 𝔸 X] (P : Fam 𝔸 X W) (w : W)

/-- Every adopted result is admitted by the proposed name policy. -/
theorem inhale_subset_state : inhaleSet P w ⊆ stateInhale P w :=
  Proofs.inhale_subset_state P w

/-- With the proposed policy, existence of a compatible witness suffices
without (W2). -/
theorem stateInhale_iff : (stateInhale P w).Nonempty ↔ ∃ x p u, p ∈ P.sat x ∧ Join w p u :=
  Proofs.stateInhale_iff P w

/-- Empty ownership, arbitrary external cell at `a` and a location
witness for emp. The alternative can return the frame address *free*.
Neither ordinary inhale nor fresh name generation admits this result. -/
theorem frame_name (a : 𝔸) :
    let P : Fam 𝔸 𝔸 (Heap 𝔸) := (Assn.emp : Assn (Std.model 𝔸) [.base .loc]).fam .unit
    let g := Heap.single a (.num 0)
    let o := Res.mk (∅ : Finset 𝔸) (a, g)
    o ∈ stateInhale P g ∧ o ∉ inhaleSet P g ∧ o ∉ newSet g :=
  Proofs.frame_name a

end SSA.RuleCorrespondence
