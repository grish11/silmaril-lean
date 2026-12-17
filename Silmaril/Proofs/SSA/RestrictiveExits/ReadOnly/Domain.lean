module

public import Silmaril.Proofs.SSA.RestrictiveExits.ReadOnly.Transform
public import Silmaril.Proofs.SSA.RestrictiveExits.ReadOnly.Commute

/-! At each read-only input the first segment either has no exit or
cannot diverge. Transfer that alternative to the two calculations. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
local notation "T" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)
open RestrictiveExits.Proofs.Allocation
local notation "M" => Model.Mt (model N)

variable {r : Reg sig Γ l} {L : LTyR (thr N).parts Γ l} {P : CAssn (thr N) Γ}
  {B : sig.Ty} {γ : (model N).env Γ} {g : Owned (thr N)} {ε : Fx}
  {Q : Family (thr N) ((model N).lab l)}

private theorem begin_run (γ : (model N).env Γ) (g : Owned T) :
    ∃ w : World N, w.env Γ γ γ ∧ w.Cells g.1.1 g.1.1 := by
  obtain ⟨A, e⟩ := World.env_self Γ γ
  exact ⟨World.initial (A ∪ supp (𝔸 := N) g.1.1),
    World.env_mono (World.initial_le Finset.subset_union_left) e,
    (World.Cells.self _).mono (World.initial_le Finset.subset_union_right)⟩

private theorem cut_real (r : Reg sig Γ l) (γ : (I).env Γ) :
    Tree.cut ((r.emb T).den γ) = Tree.bind (real r γ ()) (fun x => Tree.ret (.inl x)) := by
  change Tree.cut (Proofs.tree (r.emb T) γ ()) = _
  rw [threaded, Tree.cut_thrF]

theorem inductive_of_no_divergence
    (hf : ¬ (M).Faults (Tree.cut ((r.emb T).den γ)) g.1.1)
    (hn : ¬ (M).Diverges (Tree.cut ((r.emb T).den γ)) g.1.1)
    (hp : g ∈ wp (specs N) B (r.emb T) γ Q ()) :
    g ∈ Terminating.twp (specs N) B (r.emb T) γ Q () := by
  obtain ⟨w, env, cells⟩ := begin_run γ g
  have h : Ready true (Tree.cut ((r.emb T).den γ)) g.1.1 := ⟨hf, fun _ => hn⟩
  rw [cut_real] at h
  exact pull (b := true) (B := B) r env (x := ()) (y := ()) trivial cells
    (h.left (A := ∅) (Tree.funSupports_ret_inl _)) ∅ Q Q (fun _ _ k => k.1) hp

theorem empty_of_no_exits
    (hf : ¬ (M).Faults (Tree.cut ((r.emb T).den γ)) g.1.1)
    (hn : ∀ C x h, ¬ (M).Exits (Tree.cut ((r.emb T).den γ)) g.1.1 C (.inl x) h)
    (hp : g ∈ wp (specs N) B (r.emb T) γ Q ()) :
    g ∈ wp (specs N) B (r.emb T) γ (fun _ => ∅) () := by
  obtain ⟨w, env, cells⟩ := begin_run γ g
  have h : Ready false (Tree.cut ((r.emb T).den γ)) g.1.1 := ⟨hf, Bool.noConfusion⟩
  rw [cut_real] at h hn
  refine pull (b := false) (B := B) r env (x := ()) (y := ()) trivial cells
    (h.left (A := ∅) (Tree.funSupports_ret_inl _)) ∅ Q _ ?_ hp
  rintro y v ⟨_, u, C, x, t, _, _, _, exit, dis⟩
  exact (hn _ x t (exit.bind (Tree.funSupports_ret_inl _) dis (.ret _ _))).elim

theorem split (d : D (.reg .part L (r.emb T) P ε)) (ro : ε.ro) (hg : g ∈ P.sat γ)
    (hp : g ∈ wp (specs N) B (r.emb T) γ Q ()) :
    g ∈ Terminating.twp (specs N) B (r.emb T) γ Q () ∨
    g ∈ wp (specs N) B (r.emb T) γ (fun _ => ∅) () := by
  have valid := CDer.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid
    (teqEq N) sat_teqEq_inner keepsEff_teqEq d
  let A := supp (𝔸 := N) γ ∪ supp g.1
  have e := valid.2 .ro ro γ g hg A Finset.subset_union_left Finset.subset_union_right
  obtain ⟨hf, none | ⟨x, one⟩⟩ := (e.roSeg Finset.subset_union_right).psi _ _ (join_emp _)
  · exact .inr (empty_of_no_exits hf (fun _ _ _ => none.not_exits (Model.mt_equivariant equivariant)) hp)
  · have k : Supports (↑(A ∪ supp g.1.1) : Set N) (Tree.cut ((r.emb T).den γ)) :=
      Tree.supports_cut (fun π h => (r.emb T).supports_den γ π
        (fun y i => h y (Finset.mem_union_left _ (Finset.mem_union_left _ i))))
    exact .inl (inductive_of_no_divergence hf (fun j => (M).not_diverges_ret
      (one.diverges (Model.mt_equivariant equivariant) (Model.mt_noInvent noInvent Heap.w1) k j)) hp)

end Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments
