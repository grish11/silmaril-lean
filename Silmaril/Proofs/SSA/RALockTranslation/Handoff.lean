module

public import Silmaril.SSA.RALockTranslation.Handoff.Defs

/-! Handoff between successive owners of Neel Krishnaswami's named lock.
The four operations are individual original machine steps. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples

variable {A Srt L : Type} [DecidableEq A] [Infinite A]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
  {g : Registry A L El} {i : L} {ρ n x : A} {U T : View A} {H : Hist A (Val A)}
  {v b : Val A} {F : Finset L} {B : Finset A} {w : WStore A (Val A)}
  {z z' : WStore A (Val A) × Free L}

/-- Global transfer has exactly the fork and join memory effects. -/
theorem handoff_iff :
    Handoff g i ρ w F n z ↔ z.2 = Free.some (F.erase i) ∧ ∃ p,
      (raW A (Val A)).Step (Tree.op ⟨RKind.fork, g.key i⟩) w {n} (Tree.ret n) p ∧
      (raW A (Val A)).Step (Tree.op ⟨RKind.join, (g.key i, ρ)⟩) p ∅ (Tree.ret ()) z.1 := by
  have he : (insert i F).erase i = F.erase i := by ext j; simp
  constructor
  · rintro ⟨⟨u, D⟩, q, r, hf, hg, ha, hj⟩
    obtain ⟨rfl, hs⟩ := (memory_step g _ _ _).mp hf
    obtain ⟨_, rfl, _⟩ := (give_step g i _ _).mp hg
    obtain ⟨_, _, rfl, _⟩ := (take_step g i _ _).mp ha
    rw [he] at hj
    obtain ⟨hF, h⟩ := (memory_step g _ _ _).mp hj
    exact ⟨hF, u, hs, h⟩
  · rintro ⟨hF, p, hf, hj⟩
    refine ⟨(p, Free.some F), (p, Free.some (insert i F)), (p, Free.some (F.erase i)),
      (memory_step g _ _ _).mpr ⟨rfl, hf⟩, (give_step g i _ _).mpr ⟨rfl, rfl, rfl⟩,
      (take_step g i _ _).mpr ⟨Finset.mem_insert_self _ _, rfl, by rw [he], rfl⟩,
      (memory_step g _ _ _).mpr ⟨hF, hj⟩⟩

/-- An adjacent handoff exists for distinct present views. This statement
is about operations, without a scheduler or an assertion of ownership. -/
theorem handoff_exists (hn : g.key i ≠ ρ) (hu : w.val.val (g.key i) = some (.view U))
    (ht : w.val.val ρ = some (.view T)) : ∃ n z, Handoff g i ρ w F n z := by
  obtain ⟨B, n, p, hf⟩ := operation_exists _ (sub_step_ne_none.mpr (fork_ne_none_iff.mpr ⟨_, hu⟩))
  obtain ⟨rfl, fresh, hp⟩ := fork_copy hu hf
  have hl : g.key i ≠ n := fun e => fresh (e ▸ Store.mem_supp_of_val hu)
  have hr : ρ ≠ n := fun e => fresh (e ▸ Store.mem_supp_of_val ht)
  have hu' : p.val.val (g.key i) = some (.view U) := by rw [hp, Store.put_val_ne _ _ hl, hu]
  have ht' : p.val.val ρ = some (.view T) := by rw [hp, Store.put_val_ne _ _ hr, ht]
  obtain ⟨C, _, z, hj⟩ := operation_exists _ (sub_step_ne_none.mpr
    (join_ne_none_iff.mpr ⟨hn, _, _, hu', ht'⟩))
  obtain rfl := (join_views hu' ht' hj).1
  exact ⟨n, (z, Free.some (F.erase i)), handoff_iff.mpr ⟨rfl, p, hf, hj⟩⟩

/-- Exact store equation. The former owner has a copy at n, the new owner
has the maximum at the lock, and ρ is consumed. No history is reset. -/
theorem handoff_store (hu : w.val.val (g.key i) = some (.view U))
    (ht : w.val.val ρ = some (.view T)) (st : Handoff g i ρ w F n z) :
    z.2 = Free.some (F.erase i) ∧ n ∉ supp (𝔸 := A) w.val ∧ g.key i ≠ ρ ∧
      z.1.val = ((w.val.put n (some (.view U))).put ρ none).put (g.key i) (some (.view (U ⊔ T))) := by
  obtain ⟨hF, p, hf, hj⟩ := handoff_iff.mp st
  obtain ⟨_, fresh, hp⟩ := fork_copy hu hf
  have hl : g.key i ≠ n := fun e => fresh (e ▸ Store.mem_supp_of_val hu)
  have hr : ρ ≠ n := fun e => fresh (e ▸ Store.mem_supp_of_val ht)
  have hu' : p.val.val (g.key i) = some (.view U) := by rw [hp, Store.put_val_ne _ _ hl, hu]
  have ht' : p.val.val ρ = some (.view T) := by rw [hp, Store.put_val_ne _ _ hr, ht]
  obtain ⟨_, hne, hz⟩ := join_views hu' ht' hj
  exact ⟨hF, fresh, hne, by rw [hz, hp]⟩

/-- Transfer the whole current history to the new owner, even from a stale view. -/
theorem handoff_visible (hv : Visible w (g.key i) x H v) (ht : w.val.val ρ = some (.view T))
    (st : Handoff g i ρ w F n z) : Visible z.1 (g.key i) x H v := by
  obtain ⟨_, p, hf, hj⟩ := handoff_iff.mp st
  obtain ⟨U, M, hu, hh, hlast, hm⟩ := hv
  obtain ⟨_, fresh, hp⟩ := fork_copy hu hf
  have keep {a c} (h : w.val.val a = some c) : p.val.val a = some c := by
    have hn : a ≠ n := fun e => fresh (e ▸ Store.mem_supp_of_val h)
    rw [hp, Store.put_val_ne _ _ hn, h]
  exact join_visible ⟨U, M, keep hu, keep hh, hlast, hm⟩ (keep ht) hj

/-- Exact set of next read replies in the global machine. -/
theorem visible_read_iff (hv : Visible w ρ x H v) :
    (∃ p, (lockMachine g.locks).Step (memOp El ⟨.read, (ρ, x)⟩)
      (w, Free.some F) B (Tree.ret b) p) ↔ B = ∅ ∧ b = v := by
  constructor
  · rintro ⟨t, hs⟩
    obtain ⟨he, hb, _⟩ := latest_read hv ((memory_step g _ _ _).mp hs).2
    exact ⟨he, hb⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨_, _, hu, hh, _⟩ := id hv
    obtain ⟨C, r, u, hs⟩ := operation_exists _ (raW_read_ne_none hu hh)
    obtain ⟨rfl, rfl, _⟩ := latest_read hv hs
    exact ⟨(u, Free.some F), (memory_step g _ _ _).mpr ⟨rfl, hs⟩⟩

/-- A read by the next owner is enabled and has precisely the released payload.
The hypothesis on the old view follows from ownership via visible_in_frame. -/
theorem handoff_read (hv : Visible w (g.key i) x H v) (ht : w.val.val ρ = some (.view T))
    (st : Handoff g i ρ w F n z) :
    (∃ z', (lockMachine g.locks).Step (memOp El ⟨.read, (g.key i, x)⟩) z B (Tree.ret b) z') ↔
      B = ∅ ∧ b = v := by
  have hv' := handoff_visible hv ht st
  obtain ⟨p, D⟩ := z
  obtain rfl := (handoff_iff.mp st).1
  exact visible_read_iff hv'

end SSA.RALockTranslation.Proofs
