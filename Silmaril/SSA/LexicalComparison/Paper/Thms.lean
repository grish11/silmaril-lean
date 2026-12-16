module

public import Silmaril.SSA.LexicalComparison.Targets.Thms
public import Silmaril.SSA.LexEquations.Closure.Thms
import Silmaril.Proofs.SSA.LexicalComparison.Paper

/-!
# Distribution and dead blocks in the independent lexical theory

New proofs of (Dist) and (DW) of Neel Krishnaswami's *ssa-v2*,
`notes/ssa.md` §2.6, in the lexical presentation of Ghalayini
and Krishnaswami's region rules. CFG η exposes a label substitution.
For (DW), every used component reduces by external CFG β.
-/

public section

namespace SSA.LexicalComparison

open LexEquations

variable {S : Sig} {Γ K L N : Ctx S} {ε : Eff} {A B : S.Ty}

/-- Move a let out of a where at either effect, for any group size. -/
theorem paper_wh_let (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) (N ++ L))
    (W : Blocks S Γ L N) (h : IsPaper (.wh N (.let_ a r) W)) :
    RegionEq (.wh N (.let_ a r) W) (.let_ a (.wh N r fun _ x => (W x).ren Ren.wk.lift)) :=
  Proofs.paper_wh_let a r W h

/-- Move a destructuring let, weakening the blocks beneath both binders. -/
theorem paper_wh_letpair (a : Tm S ε Γ (.prod A B)) (r : Rgn S (B :: A :: Γ) (N ++ L))
    (W : Blocks S Γ L N) (h : IsPaper (.wh N (.letpair a r) W)) :
    RegionEq (.wh N (.letpair a r) W)
      (.letpair a (.wh N r fun _ x => (W x).ren (Ren.wk.comp Ren.wk).lift)) :=
  Proofs.paper_wh_letpair a r W h

/-- Distribute a group to both arms, preserving their parameter scopes. -/
theorem paper_wh_case (a : Tm S ε Γ (.sum A B)) (r : Rgn S (A :: Γ) (N ++ L))
    (s : Rgn S (B :: Γ) (N ++ L)) (W : Blocks S Γ L N) (h : IsPaper (.wh N (.case a r s) W)) :
    RegionEq (.wh N (.case a r s) W)
      (.case a (.wh N r fun _ x => (W x).ren Ren.wk.lift)
        (.wh N s fun _ x => (W x).ren Ren.wk.lift)) :=
  Proofs.paper_wh_case a r s W h

/-- Remove an empty group. -/
theorem paper_wh_nil (r : Rgn S Γ L) (W : Blocks S Γ L []) (hr : IsPaper r) :
    RegionEq (.wh [] r W) r :=
  Proofs.paper_wh_nil r W hr

/-- Remove a group avoided by the entry. The dropped blocks can jump anywhere. -/
theorem paper_wh_dead (r : Rgn S Γ L) (W : Blocks S Γ L N) (hr : IsPaper r)
    (hW : ∀ ⦃A : S.Ty⦄ (x : Var N A), IsPaper (W x)) :
    RegionEq (.wh N (r.lren (Ren.appR N)) W) r :=
  Proofs.paper_wh_dead r W hr hW

/-- Retyping the exits preserves the restriction on expressions. -/
theorem restrict_paper (r : Rgn S Γ L) (ρ : Ren K L) (h : Targets r ρ) (hr : IsPaper r) :
    IsPaper (restrict r ρ h) :=
  Proofs.restrict_paper r ρ h hr

/-- (DW) in the independent relation, using the branch test. -/
theorem paper_wh_dead_restrict (r : Rgn S Γ (N ++ L)) (W : Blocks S Γ L N)
    (h : Targets r (Ren.appR N)) (hp : IsPaper (.wh N r W)) :
    RegionEq (.wh N r W) (restrict r (Ren.appR N) h) := by
  simpa only [lren_restrict] using
    paper_wh_dead (restrict r (Ren.appR N) h) W (restrict_paper _ _ _ hp.1) hp.2

end SSA.LexicalComparison
