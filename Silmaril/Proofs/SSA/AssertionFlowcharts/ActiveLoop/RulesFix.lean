module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Select
public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Simulation

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

open Ref Nom SepAlg AssertionCompleteness

local notation "I" => ActiveLoop.model
local notation "p" => select ActiveLoop.model.M
variable {Γ : Ctx sig} {l k j j' : sig.LTy}

@[expose] def RegionSame (r s : RTm I Γ l .reg) (P : Assn I Γ) : Prop :=
  ∀ γ w, w ∈ P.sat γ → ∀ i, Same p (r.den γ) (s.den γ) i

@[expose] def LabelSame (r s : RTm I Γ l (.lab k)) (M : LTyR I Γ k) : Prop :=
  ∀ γ a w, w ∈ M.at γ a → ∀ i, Same p (r.den γ a) (s.den γ a) i

theorem reg_supp (r : RTm I Γ l .reg) (γ : model.env Γ) (n : ℕ) :
    Supports (↑(Finset.range n) : Set ℕ) (r.den γ) := by
  intro π _
  exact r.supports_den γ π (by rw [supp_env]; simp)

theorem lab_supp (t : RTm I Γ l (.lab k)) (γ : model.env Γ) (x : model.lab k) (n : ℕ) :
    Supports (↑(Finset.range n) : Set ℕ) (t.den γ x) := by
  intro π _
  have h := t.funSupports_den γ π (by rw [supp_env]; simp) x
  exact h.trans (congrArg _ (fixed π k.erase x))

/-- Any owned bit can be framed to the selected physical bit. The
postcondition has empty support, so all selected exits satisfy it on
some owned bit. This is why the clock need not carry ownership. -/
theorem post {γ : model.env Γ} {L : LTyR I Γ l} {P : Set Cell} {w : Cell} {x : model.lab l}
    {c : model.T (model.lab l)} {i n}
    (hs : Supports (↑(Finset.range i) : Set ℕ) c) (hc : model.M.Triple c P (L.post γ))
    (hw : w ∈ P) (q : Path p c i (some x) n) : (L.at γ x).Nonempty := by
  obtain ⟨g, hg⟩ := frame w (cell i)
  obtain ⟨B, h⟩ := exits hs q
  obtain ⟨u, _, hu⟩ := hc.exits (LTyR.supports_post _ γ) hw hg h (by rw [supp_env γ, supp_cell]; simp)
  exact ⟨u, hu⟩

variable {K : LTyR I Γ k} {M : LTyR I Γ j}
    {s s' : RTm I Γ l (.lab k)} {t t' : RTm I Γ (.prod k j) (.lab j)}

theorem cong_fix (ht : TypLab (.prod K M) t M)
    (hs : LabelSame s s' K) (h : LabelSame t t' M) :
    LabelSame (.fix s t) (.fix s' t') M := by
  intro γ x w hw i
  let P a := (M.at γ a).Nonempty
  have hi a u b v (ha : P a) (q : Path p (t.den γ a) u (some (.inr b)) v) : P b :=
    post (L := .prod K M) (x := .inr b) (lab_supp t γ a u) (ht γ a) ha.choose_spec q
  have ho a u b v (ha : P a) (q : Path p (t.den γ a) u (some (.inl b)) v) : (K.at γ b).Nonempty :=
    post (L := .prod K M) (x := .inl b) (lab_supp t γ a u) (ht γ a) ha.choose_spec q
  apply bind (loop_congr hi (fun a u ha => h γ a _ ha.choose_spec u) ⟨w, hw⟩)
  intro y n q
  exact hs γ y _ (loop_post hi ho ⟨w, hw⟩ q).choose_spec n

theorem unique {O : sig.Ty} {M : LTyR I (O :: Γ) j} {u : RTm I Γ l (.lab j)}
    (ρ : model.ty O → model.ty O → Prop)
    (hρ : ∀ (π : FinPerm ℕ) m n, ρ m n → ρ (π • m) (π • n))
    (wf : WellFounded ρ) (ht : TypLab (.prod K.wk (M.lower ρ hρ)) t.wk M)
    (hu : LabelSame u (t.ssubst (.pair s u)) M.ex) :
    LabelSame u (.fix s t) M.ex := by
  intro γ x w hw i
  rw [LTyR.at_ex] at hw
  obtain ⟨n, hn⟩ := hw
  induction n using wf.induction generalizing x w i with
  | h n ih =>
    have hm : w ∈ M.ex.at γ x := by rw [LTyR.at_ex]; exact ⟨n, hn⟩
    refine trans (hu γ x w hm i) ?_
    rw [RTm.den_fix_beta, RTm.den_ssubst, RTm.den_ssubst]
    apply bind refl
    rintro (z | a) b q
    · exact refl
    · have he := ht (γ, n) x
      rw [RTm.den_wk] at he
      obtain ⟨v, hv⟩ := post (L := .prod K.wk (M.lower ρ hρ)) (x := .inr a)
        (lab_supp t γ x i) he hn q
      change v ∈ (M.lower ρ hρ).at (γ, n) a at hv
      rw [LTyR.at_lower] at hv
      obtain ⟨m, hmn, hma⟩ := hv
      exact ih m hmn a v b hma

theorem sim {M' : LTyR I Γ j'} {t' : RTm I Γ (.prod k j') (.lab j')}
    {h : RTm I Γ j' (.lab j)} {φh : Fx}
    (ht : TypLab (.prod K M) t M) (hh : ValidLab .tot (M'.set .one) h (M.set φh))
    (he : LabelSame (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    LabelSame (.fix s t) (h.ssubst (.fix s t')) M := by
  intro γ x w hw i
  let P a := (M.at γ a).Nonempty
  have hi a u b v (ha : P a) (q : Path p (t.den γ a) u (some (.inr b)) v) : P b :=
    post (L := .prod K M) (x := .inr b) (lab_supp t γ a u) (ht γ a) ha.choose_spec q
  have ht' a u (ha : P a) : ∃ z b, Path p (h.den γ a) u (some z) b := by
    obtain ⟨v, hv⟩ := ha
    obtain ⟨g, hg⟩ := frame v (cell u)
    have tr := (hh γ a).1
    rw [LTyR.at_set] at tr
    obtain ⟨nd, nb⟩ := tr.2 v hv g _ hg
    exact total (lab_supp h γ a u) (tr.1 v hv g _ hg).1 nd nb
  have eq a u (ha : P a) :
      Same p ((t.den γ a).bind (Machine.hat (h.den γ))) ((h.den γ a).bind (t'.den γ)) u := by
    have hr := he γ a _ ha.choose_spec u
    rw [RTm.den_sim_left, RTm.den_ssubst] at hr
    exact hr
  have : Finite (model.lab j) := finite_ty j.erase
  have H := loop_sim hi ht' eq (x := x) (i := i) ⟨w, hw⟩
  simp only [RTm.den_ssubst, RTm.den]
  rw [← Tree.bind_assoc]
  exact bind H (fun _ _ _ => refl)

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
