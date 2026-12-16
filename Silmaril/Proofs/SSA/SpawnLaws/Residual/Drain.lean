module

public import Silmaril.SSA.SpawnLaws.Residual.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg Pointwise

attribute [local instance] Machine.instNominalPUnit

variable {t : I.Th} {v : W}

omit [Infinite 𝔸] in
theorem empty_support : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (thPost 𝔸 W ∅) := by
  apply supports_set
  rintro π _ ⟨x, h⟩ rfl
  exact NomSepAlg.smul_emp π

theorem drains_iff : Drains I t v ↔ I.M.Triple t.1 {v} (thPost 𝔸 W ∅) := by
  constructor
  · rintro h _ rfl f w j
    obtain ⟨nf, endAt⟩ := h f w j
    exact ⟨nf, fun B x z e =>
      ⟨∅, PUnit.unit, emp, f, endAt _ ⟨B, x, z, e, rfl⟩, Finset.disjoint_empty_left _,
        ⟨∅, empty_support, Finset.disjoint_empty_left _⟩, join_comm (join_emp f), rfl⟩⟩
  · intro h f w j
    obtain ⟨nf, post⟩ := h v rfl f w j
    refine ⟨nf, ?_⟩
    rintro _ ⟨B, x, z, e, rfl⟩
    obtain ⟨C, y, h', w', eq, dis, _, j', rfl⟩ := post _ _ _ e
    cases join_func j' (join_comm (join_emp f))
    cases y
    refine eq.trans (Res.mk_congr ?_)
    intro a ha
    have hu : supp (𝔸 := 𝔸) PUnit.unit ⊆ supp (𝔸 := 𝔸) f := supp_subset fun _ _ => rfl
    rw [supp_prod, Finset.union_eq_right.mpr hu] at ha
    simp [Finset.disjoint_right.mp dis ha]

theorem drains_smul (hE : I.mach.Equivariant) (ht : Drains I t v) (π : FinPerm 𝔸) :
    Drains I (π • t) (π • v) := by
  have eqv := Machine.withGhost_equivariant (El := TyDen I.base) hE
  intro f w j
  have j' := NomSepAlg.join_smul π⁻¹ j
  rw [inv_smul_smul] at j'
  obtain ⟨nf, exits⟩ := ht _ _ j'
  change ¬ I.M.Faults (π • t.1) w ∧ ∀ o, I.M.ExitsTo (π • t.1) w o → _
  refine ⟨fun h => nf ?_, fun o h => ?_⟩
  · simpa only [inv_smul_smul] using h.smul eqv π⁻¹
  · have ex := h.smul' eqv π⁻¹
    rw [inv_smul_smul] at ex
    have eq := congrArg (π • ·) (exits _ ex)
    simpa only [Res.smul_mk, Finset.map_empty, Prod.smul_mk, smul_inv_smul] using eq

theorem residual_support (hE : I.mach.Equivariant) {X : Type} [Nominal 𝔸 X] {Q : Set (X × W)}
    {D : Finset 𝔸} (hs : Supports (↑D : Set 𝔸) Q) : Supports (↑D : Set 𝔸) (residualPost I Q) := by
  apply supports_set
  rintro π hp ⟨⟨x, r⟩, w⟩ ⟨k, v, j, q, d, loc⟩
  refine ⟨π • k, π • v, NomSepAlg.join_smul π j, hs.smul_mem hp q, drains_smul hE d π, ?_⟩
  intro σ
  change Acts (LocalChoice I) (σ • π • r.1)
  rw [← mul_smul]
  exact loc _

end Silmaril.SSA.SpawnLaws.Proofs
