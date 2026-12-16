module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Partial.Valid
public import Silmaril.Proofs.SSA.AssertionFlowcharts.Partial.Silent
public import Silmaril.Proofs.SSA.AssertionFlowcharts.Partial.Cut
import Silmaril.Proofs.SSA.AssertionFlowcharts.RulesFix
import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Typing

public section

namespace Silmaril.SSA.AssertionFlowcharts.Partial.Proofs

open _root_.SSA Ref Nom AssertionCompleteness PureLoop
open PureLoop.Proofs (chain rev)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S} {l : S.LTy} {sg : Specs I} {e : EffAlg I}
    {L : LTyR I Γ l} {P : Assn I Γ} {r s : Reg S Γ l}

theorem erase_control (ht : TypReg L (realize I r) P)
    (h : ∀ γ, (P.sat γ).Nonempty → Leaf ((realize I r).den γ)) :
    Control sg e L (realize I r) (realize I (cut r)) P := by
  refine control_cut (fun γ w hw => ?_)
  rcases h γ ⟨w, hw⟩ with b | ⟨x, q⟩
  · exact Or.inl b
  · exact Or.inr ⟨x, q, AssertionFlowcharts.Proofs.ret_post (ht γ) hw q⟩

theorem reduce_control (h : EqReg L (realize I r) (realize I s) P)
    (hr : ∀ γ, (P.sat γ).Nonempty → Leaf ((realize I r).den γ))
    (hs : ∀ γ, (P.sat γ).Nonempty → Leaf ((realize I s).den γ)) :
    Control sg e L (realize I r) (realize I s) P ↔
    Control sg e L (realize I (cut r)) (realize I (cut s)) P := by
  have a := erase_control (sg := sg) (e := e) h.1.typ hr
  have b := erase_control (sg := sg) (e := e) h.2.1.typ hs
  exact ⟨fun q => chain (rev a) (chain q b), fun q => chain a (chain q (rev b))⟩

theorem universal_cut (hr : unitActions r) (hs : unitActions s)
    (h : ∀ i, (language S).Valid i () r s ()) :
    ∀ i, (language S).Valid i () (cut r) (cut s) () := by
  apply (valid_iff (pure_units _ (cut_pure r)) (pure_units _ (cut_pure s))).mpr
  intro i γ
  obtain ⟨ht, he⟩ := (valid_iff hr hs).mp h i γ
  rw [cut_eq i.model ht, cut_eq i.model (he ▸ ht)]
  exact ⟨ht, he⟩

theorem c3_iff (i : Interpretation S) (sg : Specs i.model) (e : EffAlg i.model) :
    (language S).C3At Γ l i sg e ↔ PureC3At Γ l i sg e := by
  constructor
  · intro h r s hr hs hv
    exact h () r s () (pure_units r hr) (pure_units s hs) hv
  · rintro h ⟨⟩ r s ⟨⟩ hr hs hv
    have q := h (cut r) (cut s) (cut_pure r) (cut_pure s) (universal_cut hr hs hv)
    have same := (valid_iff hr hs).mp hv i
    exact (reduce_control (hv i) (fun γ _ => (same γ).1)
      (fun γ _ => (same γ).2 ▸ (same γ).1)).mpr q

end Silmaril.SSA.AssertionFlowcharts.Partial.Proofs
