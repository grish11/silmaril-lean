module

public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Holding
public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Prefix

/-! An active thread with an obligation can borrow and restore a lock invariant. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Locks
open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "I" => model 𝔸
local notation "T" => thr 𝔸
local notation "W" => Heap 𝔸
local notation "K" => Tok 𝔸 (ThrModel.Fml (thr 𝔸))
local notation "V" => Owned 𝔸
local notation "Rsrc" => Part 𝔸 W (ThrModel.Fml (thr 𝔸))

local infixl:70 " ⋆ " => SepAlg.star
variable {Γ : Ctx sig} {γ : (model 𝔸).env Γ} {f : Owned 𝔸} {s : State 𝔸}
  {m : WithTop ℕ} {O : Finset ℕ} {v : Tm sig .pure Γ (.base .lck)} {R : FmlIn (thr 𝔸) Γ}
  {q : ℚ} {hp : 0 < q} {hl : q ≤ 1} {F : CAssn (thr 𝔸) Γ}

private theorem plusObs (b : Bool) :
    ((Ref.obsA T Γ m O).star (cellA q hp hl b v R)).sat γ =
      {share ((I).val v γ) ⟨q, b, R.at γ, hp, hl⟩ (.obs m O)} := by
  ext w
  constructor
  · rintro ⟨x, y, ⟨i, j⟩, ⟨g, l⟩, k⟩
    exact Prod.ext ((join_func k.1 (i.symm ▸ join_comm (join_emp _))).trans g)
      ((join_func k.2 (l.symm ▸ join_emp _)).trans j)
  · rintro rfl
    exact ⟨(emp, _), (_, .none), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, join_comm (join_emp _), join_emp _⟩

private theorem ready :
    (((Ref.obsA T Γ m O).star (lockA q hp hl v R)).star F).sat γ ⋆ {f} =
      {share ((I).val v γ) ⟨q, false, R.at γ, hp, hl⟩ (.obs m O)} ⋆
        (due (.lock true) (R.at γ) ⋆ (F.sat γ ⋆ {f})) := by
  change ((Ref.obsA T Γ m O).star (cellA q hp hl false v R)).sat γ ⋆ _ ⋆ _ = _
  rw [plusObs, due, show {emp} ⋆ (F.sat γ ⋆ {f}) = (F.sat γ ⋆ {f}) ⋆ {emp} by ac_rfl, zero]
  ac_rfl

private theorem busy :
    ((((Ref.obsA T Γ m O).star R.assn).star (heldA q hp hl v R)).star F).sat γ ⋆ {f} =
      {share ((I).val v γ) ⟨q, true, R.at γ, hp, hl⟩ (.obs m O)} ⋆
        (due (.lock false) (R.at γ) ⋆ (F.sat γ ⋆ {f})) := by
  rw [Std.star_right_comm (Ref.obsA ..)]
  change ((Ref.obsA T Γ m O).star (cellA q hp hl true v R)).sat γ ⋆ due (.lock false) (R.at γ) ⋆ _ ⋆ _ = _
  rw [plusObs]
  ac_rfl

private theorem changes {P : CAssn (thr 𝔸) Γ} {a : 𝔸} {b : Bool}
    (h : s.2.val a = some (flag (!b)) → At γ f (P.sat γ) (s.1, s.2.set a (flag b))) :
    Change P γ f s (toggle a b) := by
  unfold Change
  by_cases i : s.2.val a = some (flag (!b))
  · obtain ⟨E, j⟩ := s.1.next
    refine ⟨?_, ?_, False.elim⟩
    · unfold Safe
      rw [toggle, ite_eq_left i]
      rintro _ _ ⟨D, _⟩ ⟨_, d, _, _, _, _, rfl⟩
      exact (h i).up ⟨d.1, rfl⟩
    · unfold Has
      rw [toggle, ite_eq_left i]
      exact fun _ => .inr ⟨false, ((), E, _), rfl, j, ∅, World.empty, rfl, Heap.mem_dom_of_eq_some i, rfl⟩
  · refine ⟨?_, ?_, False.elim⟩
    · unfold Safe
      rw [toggle, ite_eq_right i]
      exact fun _ _ _ => False.elim
    · unfold Has
      rw [toggle, ite_eq_right i]
      exact fun _ => .inl trivial

theorem acquire (h : At γ f (((Ref.obsA T Γ m O).star (lockA q hp hl v R)).star F |>.sat γ) s) :
    Change ((((Ref.obsA T Γ m (insert R.lv O)).star R.assn).star (heldA q hp hl v R)).star F)
      γ f s (toggle ((I).val v γ) true) := by
  apply changes
  intro i
  obtain ⟨g, w, e, a⟩ := at_iff.mp h
  rw [ready] at a
  obtain ⟨y, j, k⟩ := a.flip (e.symm ▸ i) (by intro e; cases e) (.obs m (insert R.lv O))
  refine at_iff.mpr ⟨g, y, e ▸ j, ?_⟩
  rw [busy]
  exact k

theorem release (h : At γ f ((((Ref.obsA T Γ m O).star R.assn).star (heldA q hp hl v R)).star F |>.sat γ) s) :
    Change (((Ref.obsA T Γ m (O.erase R.lv)).star (lockA q hp hl v R)).star F)
      γ f s (toggle ((I).val v γ) false) := by
  apply changes
  intro i
  obtain ⟨g, w, e, a⟩ := at_iff.mp h
  rw [busy] at a
  obtain ⟨y, j, k⟩ := a.flip (e.symm ▸ i) (by intro e; cases e) (.obs m (O.erase R.lv))
  refine at_iff.mpr ⟨g, y, e ▸ j, ?_⟩
  rw [ready]
  exact k

theorem whole (h : At γ f (((Ref.obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v R)).star F |>.sat γ) s) :
    s.2.val ((I).val v γ) = some (flag false) := by
  rw [Std.star_comm (Ref.obsA ..), Std.star_assoc] at h
  change At γ f (star _ _) s at h
  rw [lock_set] at h
  exact h.redeem.2 false rfl

end SSA.HeapTest.Locks
