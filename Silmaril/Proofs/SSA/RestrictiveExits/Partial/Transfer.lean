module

public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Bank

/-! Install new tokens and redeem whole ones, preserving the caller’s frame. -/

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

variable {Γ : Ctx sig} {γ : (model 𝔸).env Γ} {f v w : Owned 𝔸} {s : State 𝔸}
  {U : Set (Owned 𝔸)} {k : Kind} {a : 𝔸} {R : (thr 𝔸).Fml} {D E : World 𝔸}

def put (k : Kind) (a : 𝔸) (w : W) : W :=
  match k with
  | .handle => w
  | .lock b => w.set a (flag b)

def take (k : Kind) (a : 𝔸) (w : W) : W :=
  match k with
  | .handle => w
  | .lock _ => w.erase a

theorem At.redeem (h : At γ f ({ticket k a R} ⋆ U) s) :
    At γ f (due k R ⋆ U) (s.1, take k a s.2) ∧
    (∀ b, k = .lock b → s.2.val a = some (flag b)) := by
  obtain ⟨g, w, e, i⟩ := at_iff.mp h
  rw [show {ticket k a R} ⋆ U ⋆ {f} = {ticket k a R} ⋆ (U ⋆ {f}) by ac_rfl] at i
  obtain ⟨x, j, p⟩ := i.cash
  rw [show due k R ⋆ (U ⋆ {f}) = due k R ⋆ U ⋆ {f} by ac_rfl] at p
  refine ⟨at_iff.mpr ⟨g, x, ?_, p⟩, fun b eq => ?_⟩
  · rw [← e]
    cases k with
    | handle => exact (join_func (join_emp _) j.1.1)
    | lock b => exact (of_join_single j.1.1).2.2.2
  · subst k
    exact e ▸ (of_join_single j.1.1).1

theorem known_union (j : Join f v w) (h : D.Knows f) (i : D.Knows v) : D.Knows w := by
  rw [World.Knows, lpart_W1 Heap.w1 _ _ _ j]
  exact fun _ p => (Finset.mem_union.mp p).elim (h ·) (i ·)

theorem known_asset (b : a ∈ E.names) (d : E.Knows R) (k : Kind) : E.Knows (asset k a R) := by
  have tok : E.Knows (ticket k a R) := by
    cases k <;> rw [World.Knows, ticket, supp_prod, Obs.supp_eq, Finset.union_empty]
    · rw [supp_cell]
      exact fun _ p => (Finset.mem_insert.mp p).elim (fun e => e.symm ▸ b) (d ·)
    · rw [supp_hdl]
      exact fun _ p => (Finset.mem_insert.mp p).elim (fun e => e.symm ▸ b) (d ·)
  apply known_union (combines k a R) _ tok
  cases k with
  | handle => simp [cost, World.Knows, supp_emp]
  | lock y =>
    simp [cost, World.Knows, stPart, supp_prod, Heap.supp_single, flag, supp_emp, Val.supp_num, b]

private theorem fresh_asset (h : D.Knows w) (n : a ∉ D.names) (k : Kind) (R : (T).Fml) :
    ∃ x, Join w (asset k a R) x ∧ x.1.1 = put k a w.1.1 := by
  obtain ⟨⟨hw, ht⟩, _⟩ := (knows_pair ..).mp h |>.imp_left ((knows_pair ..).mp)
  obtain ⟨hh, hl⟩ := (knows_pair ..).mp ht
  cases k with
  | handle =>
    have j := join_hdl_of_not_mem (z := w.1) R (fun i => n (hh (FMap.dom_subset_supp _ i)))
    exact ⟨(_, w.2), ⟨j, join_emp _⟩, rfl⟩
  | lock b =>
    have j := join_cell_of_not_mem (z := w.1) (LCell.full b R)
      (fun i => n (((knows_pair ..).mp hl).1 (FMap.dom_subset_supp _ i)))
    exact ⟨((_, _), w.2), ⟨⟨Heap.join_single (fun i => n (known_dom hw i)) (flag b), j.2⟩, join_emp _⟩, rfl⟩

theorem At.deposit (h : At γ f (due k R ⋆ U) s) (d : s.1.Knows R)
    (g : s.1.Grows E) (n : s.1.Binds E {a}) :
    At γ f ({ticket k a R} ⋆ U) (E, put k a s.2) := by
  obtain ⟨i, w, e, m, p⟩ := at_iff.mp h
  have y := n (Finset.mem_singleton_self a)
  obtain ⟨x, j, t⟩ := fresh_asset m y.2 k R
  have l : Books E w (due k R ⋆ (U ⋆ {f})) := by
    rw [show due k R ⋆ (U ⋆ {f}) = due k R ⋆ U ⋆ {f} by ac_rfl]
    exact ⟨m.up g, p⟩
  have r := l.issue j (known_union j (m.up g) (known_asset y.1 (d.up g) k))
  rw [show {ticket k a R} ⋆ (U ⋆ {f}) = {ticket k a R} ⋆ U ⋆ {f} by ac_rfl] at r
  exact at_iff.mpr ⟨i.up g, x, e ▸ t, r⟩

end SSA.HeapTest.Locks
