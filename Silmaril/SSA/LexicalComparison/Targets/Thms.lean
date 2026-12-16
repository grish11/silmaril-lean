module

public import Silmaril.SSA.LexicalComparison.Targets.Defs
import Silmaril.Proofs.SSA.LexicalComparison.Targets

/-! Syntactic non-jump premises for Neel Krishnaswami's lexical where laws. -/

public section

namespace SSA.LexicalComparison

variable {S : Sig} {Γ K L N : Ctx S}

/-- Renaming never targets an exit outside the image. -/
theorem targets_lren (r : Rgn S Γ K) (ρ : Ren K L) : Targets (r.lren ρ) ρ :=
  Proofs.targets_lren r ρ

/-- The restricted syntax embeds back exactly, including all block bodies. -/
theorem lren_restrict (r : Rgn S Γ L) (ρ : Ren K L) (h : Targets r ρ) :
    (restrict r ρ h).lren ρ = r :=
  Proofs.lren_restrict r ρ h

/-- At a branch, avoiding a label group means missing every member. -/
theorem targets_br_iff {A : S.Ty} (x : Var (N ++ L) A) (a : Tm S .pure Γ A) :
    Targets (.br x a) (Ren.appR N) ↔ ∀ y : Var N A, x ≠ y.appL :=
  Proofs.targets_br_iff x a

/-- (NR) The blocks may contain nested loops, but never target this group. -/
theorem whFix_restrict (W : Blocks S Γ L N)
    (h : ∀ ⦃A : S.Ty⦄ (x : Var N A), Targets (W x) (Ren.appR N)) :
    LEqv (LTm.whFix N fun _ x => (W x).tr)
      (LTm.rcd N fun _ x => .lam (restrict (W x) (Ren.appR N) (h x)).tr) :=
  Proofs.whFix_restrict W h

/-- (DC1) Delete a group avoided by the entry and the retained blocks.
The deleted blocks are unrestricted. -/
theorem wh_dc1_restrict (r : Rgn S Γ (N ++ (K ++ L)))
    (W : ∀ ⦃A : S.Ty⦄, Var K A → Rgn S (A :: Γ) (N ++ (K ++ L)))
    (V : Blocks S Γ (K ++ L) N)
    (hr : Targets r (Ren.appR N))
    (hW : ∀ ⦃A : S.Ty⦄ (x : Var K A), Targets (W x) (Ren.appR N)) :
    Rgn.Eqv (.wh (N ++ K) (r.lren (Ren.assocInv N)) (Rgn.catBlocks W V))
      (.wh K (restrict r (Ren.appR N) hr) fun _ x => restrict (W x) (Ren.appR N) (hW x)) :=
  Proofs.wh_dc1_restrict r W V hr hW

/-- The smaller-context premise of the where laws is exactly a branch
test, even under nested binders. No injectivity assumption is needed. -/
theorem targets_iff (r : Rgn S Γ L) (ρ : Ren K L) :
    Targets r ρ ↔ ∃ s : Rgn S Γ K, s.lren ρ = r :=
  ⟨fun h => ⟨restrict r ρ h, lren_restrict r ρ h⟩,
    fun ⟨s, e⟩ => e ▸ targets_lren s ρ⟩

/-- (DW) The entry avoids the group. Its blocks may still be recursive. -/
theorem wh_dead_restrict (r : Rgn S Γ (N ++ L)) (W : Blocks S Γ L N)
    (h : Targets r (Ren.appR N)) :
    Rgn.Eqv (.wh N r W) (restrict r (Ren.appR N) h) := by
  simpa only [lren_restrict] using Rgn.wh_dead (restrict r (Ren.appR N) h) W

/-- (Fuse a) Only the outer blocks must avoid the inner labels. -/
theorem wh_fuse_a_restrict (r : Rgn S Γ (N ++ (K ++ L)))
    (W : ∀ ⦃A : S.Ty⦄, Var K A → Rgn S (A :: Γ) (N ++ (K ++ L)))
    (V : Blocks S Γ (K ++ L) N)
    (hW : ∀ ⦃A : S.Ty⦄ (x : Var K A), Targets (W x) (Ren.appR N)) :
    Rgn.Eqv (.wh K (.wh N r V) fun _ x => restrict (W x) (Ren.appR N) (hW x))
      (.wh (N ++ K) (r.lren (Ren.assocInv N)) (Rgn.catBlocks W V)) := by
  simpa only [lren_restrict] using
    Rgn.wh_fuse_a r (fun _ x => restrict (W x) (Ren.appR N) (hW x)) V

/-- (Fuse b) Only the entry must avoid the inner labels. The copies
of the inner group ignore the corresponding outer block parameter. -/
theorem wh_fuse_b_restrict (r : Rgn S Γ (N ++ (K ++ L)))
    (W : ∀ ⦃A : S.Ty⦄, Var K A → Rgn S (A :: Γ) (N ++ (K ++ L)))
    (V : Blocks S Γ (K ++ L) N) (hr : Targets r (Ren.appR N)) :
    Rgn.Eqv (.wh K (restrict r (Ren.appR N) hr)
        fun _ x => .wh N (W x) fun _ y => (V y).ren Ren.wk.lift)
      (.wh (N ++ K) (r.lren (Ren.assocInv N)) (Rgn.catBlocks W V)) := by
  simpa only [lren_restrict] using Rgn.wh_fuse_b (restrict r (Ren.appR N) hr) W V

end SSA.LexicalComparison
