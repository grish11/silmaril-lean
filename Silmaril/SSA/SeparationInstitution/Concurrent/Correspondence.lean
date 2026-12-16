module

public import Silmaril.SSA.SeparationInstitution.Concurrent.Defs

/-! # Interpreting regions, labels and their effects at all inputs -/

public section

namespace Silmaril.SSA.SeparationInstitution.Concurrent

open _root_.SSA _root_.SSA.Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ}
  {t : CTm T Γ l (.lab k)} {K : LTyR T.parts Γ k} {Es : EffSem I} {ε : Fx}

theorem region_part : Region .part L r P ↔ CValidReg L r P :=
  Native.contract_iff _ _ _ _

theorem region_tot : Region .tot L r P ↔ CValidRegT L r P :=
  Native.contract_iff _ _ _ _

theorem label_part : Label .part L t K ↔ CValidLab L t K :=
  (Native.contract_iff _ _ _ _).trans ⟨fun h γ e => h (γ, e), fun h g => h g.1 g.2⟩

theorem label_tot : Label .tot L t K ↔ CValidLabT L t K :=
  (Native.contract_iff _ _ _ _).trans ⟨fun h γ e => h (γ, e), fun h g => h g.1 g.2⟩

theorem region_effects : RegionEffects Es L r P ε ↔ CEffReg Es L r P ε :=
  (Native.contract_iff _ _ _ _).trans
    ⟨fun h π he γ => h γ π he, fun h γ π he => h π he γ⟩

theorem label_effects : LabelEffects Es L t K ↔ CEffLab Es L t K :=
  (Native.contract_iff _ _ _ _).trans
    ⟨fun h π γ e => h (γ, e) π, fun h g π => h π g.1 g.2⟩

theorem Region.frame {m : Mode} (h : Region m L r P) (hw : NomSepAlg.W1 𝔸 W)
    (F : CAssn T Γ) : Region m (L.star F) r (P.star F) := by
  cases m
  · exact region_part.mpr ((region_part.mp h).frame hw F)
  · exact region_tot.mpr ((region_tot.mp h).frame hw F)

theorem Label.frame {m : Mode} (h : Label m L t K) (hw : NomSepAlg.W1 𝔸 W)
    (F : CAssn T Γ) : Label m (L.star F) t (K.star F) := by
  cases m
  · exact label_part.mpr ((label_part.mp h).frame hw F)
  · exact label_tot.mpr ((label_tot.mp h).frame hw F)

end Silmaril.SSA.SeparationInstitution.Concurrent
