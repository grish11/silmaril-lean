module

public import Silmaril.Prelude.LayoutTree.Traversal.Defs
import Silmaril.Prelude.CLayout.Thms
import Silmaril.Proofs.Prelude.LayoutTree.Normal

public section
namespace Silmaril.Proofs.Prelude.LayoutTree
open Silmaril.LayoutTree
variable {ι α : Type}

theorem lookup {g : General α} (c : Choice g) (x : α) (h : x ∈ c.term.flatten) :
    ∃ path, g.leafAt? path = some x := by
  induction c with
  | leaf => exact ⟨[], by simpa [Choice.term, Conj.flatten, General.leafAt?, eq_comm] using h⟩
  | all cs ih =>
    simp only [Choice.term, Conj.flatten, List.mem_flatten, List.mem_ofFn] at h
    obtain ⟨_, ⟨i, rfl⟩, hx⟩ := h
    obtain ⟨path, hp⟩ := ih i hx
    exact ⟨i.val :: path, by simpa [General.leafAt?, i.isLt] using hp⟩
  | any i _ ih =>
    obtain ⟨path, hp⟩ := ih h
    exact ⟨i.val :: path, by simpa [General.leafAt?, i.isLt] using hp⟩

private theorem indices_down (p : Position) (s : Step) (d : Nat) :
    (p.down s d).indices = p.indices ++ s.index?.toList := by
  cases s <;> simp [Position.indices, Position.down, Step.index?]

theorem walk_bound (t : Tree ι) (pos : Position) (path : List Nat) (x : Placed ι)
    (h : (t.walk pos).leafAt? path = some x) :
    x.toPosition.indices = pos.indices ++ path ∧ pos.offset ≤ x.offset ∧
      x.offset + x.storage.size ≤ pos.offset + t.layout.size := by
  induction t generalizing pos path with
  | leaf id f =>
    cases path <;> simp [Tree.walk, General.leafAt?] at h
    subst x
    simp [Tree.layout]
  | named s t ih =>
    obtain ⟨eq, lo, hi⟩ := ih (pos.down (.name s) 0) path h
    exact ⟨by simpa [indices_down, Step.index?] using eq, lo, hi⟩
  | array t count ih =>
    cases path with
    | nil => simp [Tree.walk, General.leafAt?] at h
    | cons i rest =>
      simp only [Tree.walk, General.leafAt?] at h
      split at h
      next lt =>
        obtain ⟨eq, lo, hi⟩ := ih _ rest h
        have bound := Nat.mul_le_mul_left t.layout.size (show i + 1 ≤ count from lt)
        rw [Nat.mul_succ] at bound
        refine ⟨by simpa [indices_down, Step.index?] using eq, ?_, ?_⟩ <;>
          simp only [Position.down, Tree.layout] at * <;> omega
      next => contradiction
  | record k p n ms ih =>
    let l := CLayout.aggregate k p fun i => (ms i).layout
    cases path with
    | nil => cases k <;> simp [Tree.walk, General.leafAt?] at h
    | cons i rest =>
      have step : (if lt : i < n then
          ((ms ⟨i, lt⟩).walk (pos.down (.member k p i) (l.offset ⟨i, lt⟩))).leafAt? rest
          else none) = some x := by cases k <;> exact h
      split at step
      next lt =>
        let j : Fin n := ⟨i, lt⟩
        obtain ⟨eq, lo, hi⟩ := ih j _ rest step
        have same : (l.member j).size = (ms j).layout.size := by
          simp [l, CLayout.effective]; split <;> rfl
        have bound := l.bound j
        rw [same] at bound
        refine ⟨by simpa [indices_down, Step.index?] using eq, ?_, ?_⟩
        · exact Nat.le_trans (Nat.le_add_right _ _) lo
        · change x.offset + x.storage.size ≤ pos.offset + l.size
          change x.offset + x.storage.size ≤ pos.offset + l.offset j + (ms j).layout.size at hi
          omega
      next => contradiction

theorem singleton_select (s : FlatStruct ι) : s.singleton.select () = s := by
  obtain ⟨l, xs⟩ := s
  simp [FlatStruct.singleton, TopUnion.select, DNF.flatten, DNF.singleton, Conj.ofList, Conj.flatten]
  induction xs <;> simp_all [List.ofFn_succ]

private theorem part_bound (t : Tree ι) (pos : Position) (xs : List (Placed ι))
    (h : (t.walk pos).Derives xs) (x : Placed ι) (hx : x ∈ xs) :
    ∃ path, x.toPosition.indices = pos.indices ++ path ∧ pos.offset ≤ x.offset ∧
      x.offset + x.storage.size ≤ pos.offset + t.layout.size := by
  obtain ⟨c, rfl⟩ := complete _ _ h
  obtain ⟨path, hp⟩ := lookup c x hx
  exact ⟨path, walk_bound t pos path x hp⟩

private theorem product_ordered {n : Nat} (ms : Fin n → Tree ι)
    (pos : Position) (step : Fin n → Step) (delta : Fin n → Nat)
    (idx : ∀ i, (step i).index? = some i.val)
    (bounds : ∀ i j, i < j → delta i + (ms i).layout.size ≤ delta j)
    (parts : Fin n → List (Placed ι))
    (hp : ∀ i, ((ms i).walk (pos.down (step i) (delta i))).Derives (parts i))
    (ih : ∀ i, (parts i).Pairwise Placed.Before) :
    (List.ofFn parts).flatten.Pairwise Placed.Before := by
  apply List.pairwise_flatten.mpr
  constructor
  · intro xs hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact ih i
  · apply List.pairwise_iff_getElem.mpr
    intro a b ha hb hab x hx y hy
    let i : Fin n := ⟨a, by simpa using ha⟩
    let j : Fin n := ⟨b, by simpa using hb⟩
    simp only [List.getElem_ofFn] at hx hy
    obtain ⟨px, ex, _, hi⟩ := part_bound _ _ _ (hp i) x hx
    obtain ⟨py, ey, lo, _⟩ := part_bound _ _ _ (hp j) y hy
    have order := bounds i j hab
    constructor
    · simp only [Position.down] at hi lo
      omega
    · rw [ex, ey, indices_down, indices_down, idx, idx]
      simp [i, j, Nat.ne_of_lt hab]

theorem walk_ordered (t : Tree ι) (pos : Position) (xs : List (Placed ι))
    (h : (t.walk pos).Derives xs) : xs.Pairwise Placed.Before := by
  induction t generalizing pos xs with
  | leaf id f => subst xs; simp
  | named s t ih => exact ih _ _ h
  | array t n ih =>
    obtain ⟨parts, hp, rfl⟩ := h
    apply product_ordered (fun _ => t) pos (fun i => .element i) (fun i => t.layout.size * i)
      (fun _ => rfl) _ parts hp (fun i => ih _ _ (hp i))
    intro i j lt
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left t.layout.size (show i.val + 1 ≤ j.val from lt)
  | record k p n ms ih =>
    cases k with
    | union =>
      obtain ⟨i, hi⟩ := h
      exact ih i _ _ hi
    | struct =>
      let l := CLayout.aggregate .struct p fun i => (ms i).layout
      obtain ⟨parts, hp, rfl⟩ := h
      apply product_ordered ms pos (fun i => .member .struct p i) l.offset
        (fun _ => rfl) _ parts hp (fun i => ih i _ _ (hp i))
      intro i j lt
      have same : (l.member i).size = (ms i).layout.size := by
        simp [l, CLayout.effective]; split <;> rfl
      rw [← same]
      exact l.ordered i rfl j lt

end Silmaril.Proofs.Prelude.LayoutTree
