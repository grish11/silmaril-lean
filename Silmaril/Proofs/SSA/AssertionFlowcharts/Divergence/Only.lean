module

public import Silmaril.SSA.AssertionFlowcharts.Divergence.Defs

public section

namespace Silmaril.SSA.AssertionFlowcharts.Divergence.Proofs

open _root_.SSA Ref Nom SepAlg

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S} {l : S.LTy} {r s : RTm I Γ l .reg}
    {P : Assn I Γ} {L : LTyR I Γ l} {φ : Fx}

theorem only (ht : ValidReg .part L r P φ) (nb : φ.nb) (deny : ∀ γ y, L.at γ y = ∅) : Only r P := by
  intro γ h hh g w hj
  obtain ⟨hf, progress, _⟩ := ((ht γ).2 .nb nb).1 h hh g w hj
  have no : ∀ o, ¬ I.M.ExitsTo (r.den γ) w o := by
    rintro o ⟨_, _, _, hex, _⟩
    obtain ⟨_, x, u, _, _, _, _, _, hr⟩ := ((ht γ).1 h hh g w hj).2 _ _ _ hex
    change u ∈ L.at γ x at hr
    rw [deny] at hr
    exact hr
  exact ⟨hf, progress.resolve_right (fun ⟨o, ho⟩ => no o ho), no⟩

/-- Outcome predicates concern the whole region. In particular
read-only constrains the state only on return. -/
theorem typed (hd : Only r P) (L : LTyR I Γ l) (φ : Fx) : ValidReg .part L r P φ := by
  intro γ
  have triple (Q : Set (I.lab l × W)) : I.M.Triple (r.den γ) (P.sat γ) Q := by
    intro h hh g w hj
    obtain ⟨hf, _, hn⟩ := hd γ h hh g w hj
    exact ⟨hf, fun B x u he => (hn _ ⟨B, x, u, he, rfl⟩).elim⟩
  refine ⟨triple _, fun π _ => ⟨?_, triple _⟩⟩
  cases π <;> intro h hh g w hj <;> obtain ⟨hf, hv, hn⟩ := hd γ h hh g w hj
  · exact ⟨hf, .inl ⟨hv, hn⟩⟩
  · exact ⟨hf, .inl ⟨hv, hn⟩⟩
  · exact ⟨hf, .inl hv, fun B x u he => (hn _ ⟨B, x, u, he, rfl⟩).elim⟩

theorem equal (hr : Only r P) (hs : Only s P) (L : LTyR I Γ l) : EqReg L r s P :=
  ⟨typed hr L _, typed hs L _, fun γ h hh g w hj => (hr γ h hh g w hj).out_eq (hs γ h hh g w hj)⟩

theorem reflects (hr : Only r P) (eq : EqReg L r s P) : Only s P :=
  fun γ h hh g w hj => (hr γ h hh g w hj).of_out_eq (eq.2.2 γ h hh g w hj).symm

end Silmaril.SSA.AssertionFlowcharts.Divergence.Proofs
