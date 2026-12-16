module

public import Silmaril.Machine.MemInterface.V2.Sail.NominalRA.Defs
import Mathlib.Data.Nat.Pairing

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.NominalRA.Proofs

open Silmaril.X86.MemoryModel.Tso
open scoped Silmaril.Machine.MemInterface.V2.Sail.NominalRA

-- Timestamp zero names initialization everywhere. Each positive per-cell
-- stamp gets a globally unique image, strictly increasing within the cell.
private def stamp (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.pair a k + 1

private theorem strict (a : Nat) : StrictMono (stamp a) := by
  intro j k h
  cases j <;> cases k
  · omega
  · exact Nat.zero_lt_succ _
  · omega
  · exact Nat.succ_lt_succ (Nat.pair_lt_pair_right _ (Nat.lt_of_succ_lt_succ h))

private theorem apart {a x k : Nat} (hk : k ≠ 0) (hx : x ≠ a) (j : Nat) :
    stamp x j ≠ stamp a k := by
  cases k <;> cases j <;> simp_all [stamp]

variable {T : Type}

private def lift (V : SSA.RA.View (Name T)) : RA.View := fun a => stamp a (V.ts (.inr a))

private structure MatchHist (s : RA.State T) (a : Nat) (H : Hist T) : Prop where
  msgs : ∀ k b V, H.msg k = some (b, V) →
    (s.history (stamp a k)).bind (fun M => M.data a) = some b ∧
    RA.released s (stamp a k) = lift V ∧ V.ts (.inr a) = k
  free : ∀ k, k ≠ 0 → H.msg k = none → s.history (stamp a k) = none
  bound : ∀ k, H.msg k ≠ none → stamp a k ≤ s.latest a
  current : (s.latest a = 0 ∧ RA.finalMem s a = none ∧ ∀ k, H.msg k = none) ∨
    ∃ k, H.msg k ≠ none ∧ s.latest a = stamp a k

private structure Match (keys : Finset (Name T)) (m : Mem) (s : RA.State T) (w : Store T) : Prop where
  threads : ∀ t, .inl t ∈ keys →
    ∃ V, w.val (.inl t) = some (.view V) ∧ lift V = s.view t
  cells : ∀ a, .inr a ∈ keys →
    ∃ H, w.val (.inr a) = some (.hist H) ∧ MatchHist s a H
  frame : ∀ a, .inr a ∉ keys → RA.finalMem s a = m a

variable [DecidableEq T] {keys : Finset (Name T)} {m : Mem}
  {s s' : RA.State T} {w w' : Store T}

private theorem start : Match keys m (RA.initial m) (initial keys m) := by
  have free (a k) (hk : k ≠ 0) : (RA.initial m : RA.State T).history (stamp a k) = none := by
    have h : stamp a k ≠ 0 := (strict a).injective.ne hk
    simpa [RA.initial] using h
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · intro t ht
    exact ⟨.zero, by simp [initial, ht, initialCell], rfl⟩
  · intro a ha
    cases eq : m a with
    | none =>
      refine ⟨.empty, by simp [initial, ha, initialCell, eq], ?_, fun k hk _ => free a k hk, ?_,
        .inl ⟨rfl, eq, fun _ => rfl⟩⟩ <;> simp [SSA.RA.Hist.empty]
    | some b =>
      refine ⟨SSA.RA.Hist.empty.add 0 (b, .zero), by simp [initial, ha, initialCell, eq],
        ?_, fun k hk _ => free a k hk, ?_, .inr ⟨0, by simp [SSA.RA.Hist.add], rfl⟩⟩
      · intro k b' V hv
        by_cases hk : k = 0
        · subst k
          simp [SSA.RA.Hist.add] at hv
          obtain ⟨rfl, rfl⟩ := hv
          exact ⟨eq, rfl, rfl⟩
        · simp [SSA.RA.Hist.add, SSA.RA.Hist.empty, hk] at hv
      · intro k hk
        by_cases hz : k = 0
        · subst k; exact Nat.zero_le _
        · simp [SSA.RA.Hist.add, SSA.RA.Hist.empty, hz] at hk

private theorem finish (h : Match keys m s w) : observes keys m w (RA.finalMem s) := by
  intro a
  split
  · obtain ⟨H, hH, hh⟩ := h.cells a (by assumption)
    refine ⟨H, hH, ?_⟩
    rcases hh.current with ⟨_, eq, empty⟩ | ⟨k, hk, eq⟩
    · exact .inl ⟨empty, eq⟩
    · obtain ⟨⟨b, U⟩, hu⟩ := Option.ne_none_iff_exists'.mp hk
      have last : H.Last k := ⟨hk, fun j hj => (strict a).le_iff_le.mp (eq ▸ hh.bound j hj)⟩
      refine .inr ⟨k, last, ?_⟩
      simp [hu, RA.finalMem, RA.atView, eq, (hh.msgs k b U hu).1]
  · exact h.frame _ (by assumption)

-- Non-allocating results have empty name restrictions, so the concrete
-- reply and state are recoverable from equality in the nominal quotient.
private theorem unpack {B : Type} [SSA.Nom.Nominal (Name T) B]
    {R : Store T → B → Store T → Prop} {v : B}
    (h : ∃ outcomes, SSA.RA.relStep (𝔸 := Name T) R w = some outcomes ∧
      SSA.Nom.Res.mk ∅ (v, w') ∈ outcomes) : R w v w' := by
  obtain ⟨out, eq, mem⟩ := h
  by_cases ok : ∃ b u, R w b u
  · rw [SSA.RA.relStep_some ok] at eq
    cases eq
    obtain ⟨b, u, h, eq⟩ := mem
    cases (SSA.res_eq_empty eq (Finset.empty_subset _)).1
    exact h
  · rw [SSA.RA.relStep_none ok] at eq
    cases eq

private theorem update (h : Match keys m s w) (t : T) (a : Nat)
    (V : SSA.RA.View (Name T)) (H : Hist T)
    (here : lift V = s'.view t) (other : ∀ u, u ≠ t → s.view u = s'.view u)
    (cell : MatchHist s' a H)
    (rest : ∀ x H', x ≠ a → MatchHist s x H' → MatchHist s' x H')
    (outside : ∀ x, .inr x ∉ keys → RA.finalMem s' x = RA.finalMem s x) :
    Match keys m s' ((w.put (.inr a) (some (.hist H))).put (.inl t) (some (.view V))) := by
  constructor
  · intro u hu
    by_cases eq : u = t
    · subst u; exact ⟨V, by simp [SSA.RA.Store.put], here⟩
    · obtain ⟨U, hU, hr⟩ := h.threads u hu
      exact ⟨U, by simp [SSA.RA.Store.put, eq, hU], hr.trans (other u eq)⟩
  · intro x hx
    by_cases eq : x = a
    · subst x; exact ⟨H, by simp [SSA.RA.Store.put], cell⟩
    · obtain ⟨H', hH, hr⟩ := h.cells x hx
      exact ⟨H', by simp [SSA.RA.Store.put, eq, hH], rest x H' eq hr⟩
  · exact fun x hx => (outside x hx).trans (h.frame x hx)

private theorem span_one (a x : Nat) : RA.InSpan a 1 x ↔ x = a := by
  unfold RA.InSpan; omega

private theorem read {t : T} {a : Nat} {b : Byte} (h : Match keys m s w)
    (ht : .inl t ∈ keys) (ha : .inr a ∈ keys)
    (step' : step w (.load t a [b]) w') :
    ∃ s', RA.Step s (.load t a [b]) s' ∧ Match keys m s' w' := by
  simp only [step, action, SSA.RA.step_read] at step'
  obtain ⟨_, _, _, _, _, hV, hH, ⟨V, H, k, U, rfl, rfl, lower, msg, rfl, rfl⟩, rfl⟩ := unpack step'
  obtain ⟨_, hV', hv⟩ := h.threads t ht
  obtain ⟨_, hH', hh⟩ := h.cells a ha
  cases Option.some.inj (hV.symm.trans hV')
  cases Option.some.inj (hH.symm.trans hH')
  obtain ⟨data, rel, self⟩ := hh.msgs _ _ _ msg
  have own : s.view t a ≤ stamp a k := hv ▸ (strict a).monotone lower
  let src := fun _ : Nat => stamp a k
  have st : RA.Step s (.load t a [b]) (RA.load s t a [b] src) := by
    refine .load _ _ _ _ _ ?_ ?_
    · simp [readMem, RA.atView, src, data]
    · intro x hx; rw [(span_one _ _).mp hx]
      refine ⟨?_, hh.bound k (by rw [msg]; simp)⟩
      simp [RA.acquire, RA.join, src, rel, lift, self, own]
  refine ⟨_, st, ?_⟩
  apply update h t a (V ⊔ U) H
  · funext x
    change stamp x (max (V.ts (.inr x)) (U.ts (.inr x))) = _
    rw [(strict x).monotone.map_max]
    change max (lift V x) (lift U x) = _
    rw [hv]
    by_cases hx : x = a
    · subst x; simp [RA.load, span_one, src, lift, self, own]
    · simp [RA.load, RA.acquire, RA.join, span_one, hx, src, rel, max_comm]
  · intro u ne; simp [RA.load, ne]
  · exact ⟨hh.msgs, hh.free, hh.bound, hh.current⟩
  · exact fun _ _ _ g => ⟨g.msgs, g.free, g.bound, g.current⟩
  · exact fun _ _ => rfl

end Silmaril.Machine.MemInterface.V2.Sail.NominalRA.Proofs
