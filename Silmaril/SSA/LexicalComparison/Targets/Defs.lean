module

public import Silmaril.SSA.Krishnaswami.Lex.WhereLaws.Thms

/-!
# Which free labels does a lexical region use?

New syntax operations for Neel Krishnaswami's *ssa-v2*, `notes/ssa.md`
§§2.3–2.6. See `NOTICES/KrishnaswamiSSA` for the pinned sources.
-/

@[expose] public section

namespace SSA.LexicalComparison

variable {S : Sig}

/-- Every branch target comes from `ρ`. Under a where, the new local
labels are available in the entry and in **every** block, even dead ones.
For `Ren.appR N` this tests avoidance of the prefixed group `N`. -/
def Targets : {Γ K L : Ctx S} → Rgn S Γ L → Ren K L → Prop
  | _, _, _, .br x _, ρ => ∃ y, ρ y = x
  | _, _, _, .let_ _ r, ρ => Targets r ρ
  | _, _, _, .letpair _ r, ρ => Targets r ρ
  | _, _, _, .case _ r s, ρ => Targets r ρ ∧ Targets s ρ
  | _, _, _, .wh N r W, ρ =>
      Targets r (Ren.appLift N ρ) ∧ ∀ ⦃A : S.Ty⦄ (x : Var N A), Targets (W x) (Ren.appLift N ρ)

/-- Retype a region over the source labels. For a general renaming there
may be several preimages of a branch target. No value variables are changed. -/
noncomputable def restrict : {Γ K L : Ctx S} → (r : Rgn S Γ L) → (ρ : Ren K L) →
    Targets r ρ → Rgn S Γ K
  | _, _, _, .br _ a, _, h => .br (Classical.choose h) a
  | _, _, _, .let_ a r, ρ, h => .let_ a (restrict r ρ h)
  | _, _, _, .letpair a r, ρ, h => .letpair a (restrict r ρ h)
  | _, _, _, .case a r s, ρ, h => .case a (restrict r ρ h.1) (restrict s ρ h.2)
  | _, _, _, .wh N r W, ρ, h =>
      .wh N (restrict r (Ren.appLift N ρ) h.1) fun _ x => restrict (W x) (Ren.appLift N ρ) (h.2 x)

end SSA.LexicalComparison
