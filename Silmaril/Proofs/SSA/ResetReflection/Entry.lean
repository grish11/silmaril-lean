module

public import Silmaril.SSA.FixIgnores.Thms

/-! The domain and inverse frame property of Neel Krishnaswami's precise reset. -/

public section

namespace SSA.ResetReflection.Proofs

open Nom SepAlg Ref Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {A : S.Ty} {P Q : Assn I (A :: Γ)}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (h1 : NomSepAlg.W1 𝔸 W) (h2 : NomSepAlg.W2 𝔸 W) (hq : Precise Q)
  {γ : I.env Γ} {x z : I.ty A} {w v g : W} {B : Finset 𝔸}

include hq h1 in
theorem frame_iff (ex : I.M.Exits ((entry Q).den γ x) w B z v) :
    I.M.SimGood ((inv P Q).post γ) g x w ↔ I.M.SimGood ((inv P Q).post γ) g z v := by
  obtain ⟨rfl, u, a, b, ja, jb, ha, hb, _⟩ := entry_remainder h1 hq ex
  have transport {w v a b : W} (ja : Join u a w) (jb : Join u b v)
      (ha : a ∈ Q.sat (γ, z)) (hb : b ∈ Q.sat (γ, z)) :
      I.M.SimGood ((inv P Q).post γ) g z w → I.M.SimGood ((inv P Q).post γ) g z v := by
    rintro ⟨h, j, p, q, hp, hq', j'⟩
    obtain ⟨u', k, k'⟩ := join_assoc (join_comm j') j
    have e := (hq (γ, z) (a₁ := .unit) (a₂ := .unit) (join_comm k') ja hq' ha).2
    subst u'
    obtain ⟨r, m, n⟩ := join_assoc (join_comm k) jb
    exact ⟨r, join_comm n, p, b, hp, hb, m⟩
  exact ⟨transport ja jb ha hb, transport jb ja hb ha⟩

include he in
theorem owns_of_safe (nf : ¬ I.M.Faults ((entry Q).den γ x) w) :
    w ∈ (inv .top Q).at γ x := by
  let F := (Q.wk (A := .unit)).fam (γ, x)
  have e := Machine.withGhost_equivariant (El := TyDen I.base) he
  have hx : FunSupports (↑(supp (𝔸 := 𝔸) x) : Set 𝔸) (fun _ : I.ty .unit => (Tree.ret x : I.T _)) :=
    fun π hπ _ => by rw [Tree.smul_ret, smul_eq_of_fixes_supp hπ]
  have hf := supports_inhale (Q.wk (A := .unit)) (γ, x)
  change ¬ I.M.Faults ((RTm.havoc Q (.app .stoup (.var .z))).den (γ, x)) w at nf
  rw [RTm.den_havoc] at nf
  simp only [RTm.den, Model.val, Model.var] at nf
  have h := Machine.not_faults_of_bind e hx nf
  have hn := Machine.not_faults_of_bind e (d := fun _ : I.ty .unit => I.inhale .unit F)
    (fun π hp _ => hf π hp) h
  have ne : orFault (exhaleSet F w) ≠ none := fun eq => hn (Machine.faults_op_iff.mpr eq)
  unfold orFault at ne
  split at ne
  · exact (ne rfl).elim
  rename_i nonempty
  obtain ⟨_, y, u, p, j, hp, _⟩ := Set.nonempty_iff_ne_empty.mpr nonempty
  exact ⟨u, p, trivial, hp, j⟩

include he hi h1 h2 hq

theorem safe_iff : ¬ I.M.Faults ((entry Q).den γ x) w ↔ w ∈ (inv .top Q).at γ x :=
  ⟨owns_of_safe he, fun hw => ((entry_total he hi h1 h2 hq γ x).1 w hw _ w (join_emp w)).1⟩

theorem exit_of_safe (nf : ¬ I.M.Faults ((entry Q).den γ x) w) (D : Finset 𝔸) :
    ∃ B v, Disjoint B D ∧ I.M.Exits ((entry Q).den γ x) w B x v := by
  have h := (entry_total he hi h1 h2 hq γ x).2 w (owns_of_safe he nf) _ w (join_emp w)
  have n := Machine.withGhost_noInvent (El := TyDen I.base) hi h1
  obtain ⟨_, _, _, e⟩ := Machine.exists_exit n (((entry Q).funSupports_den γ).apply x) nf h.2 h.1
  obtain ⟨B, z, v, ex, _, fresh⟩ := e.exists_rep_disjoint (Machine.withGhost_equivariant he) D
  rw [(entry_remainder h1 hq ex).1] at ex
  exact ⟨B, v, fresh, ex⟩

end SSA.ResetReflection.Proofs
