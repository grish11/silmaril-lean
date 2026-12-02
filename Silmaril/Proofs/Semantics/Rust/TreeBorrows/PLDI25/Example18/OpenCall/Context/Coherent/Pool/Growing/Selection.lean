module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ResultRel seq)
open Example18.OpenCall.Context.Coherent
open Example18.OpenCall.Context.Coherent.Pool (Component Compatible SlotRelated)
open Example18.OpenCall.Context.Coherent.Pool.Growing
open Example18.OpenCall.Context.Whole.EmptyMain (local_replay)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Concurrent (PoolStep)

variable {target source : Program} {observe : ResultRel}
variable {slots : Nat → Component target source observe}

theorem bound {p : Example18.Pool} {i : Nat} {a : Thread} (lookup : p.threads[i]? = some a) :
    i < p.threads.length :=
  (List.getElem?_eq_some_iff.mp lookup).1

theorem source_at {r : Nat → Nat} {t s : Example18.Pool} {i : Nat} {a : Thread}
    (held : Related slots r t s) (found : t.threads[i]? = some a) : ∃ b, s.threads[i]? = some b := by
  have inRange := held.1 ▸ bound found
  exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨inRange, rfl⟩⟩

theorem is_running {a e : Source.Expr} (eq : (.inl e : Thread) = asThread a) :
    a = e ∧ a.toResult = none := by
  cases status : a.toResult <;> simp_all [asThread]

theorem is_return {a : Source.Expr} {v : Source.Result} (eq : (.inr v : Thread) = asThread a) :
    a.toResult = some v := by
  cases status : a.toResult <;> simp_all [asThread]

private theorem slot_frame (compat : Compatible slots) {i j r : Nat} {t s t' s' : Sparse.State}
    {a b : Thread} (apart : i ≠ j) (effect : (slots i).effect t s t' s')
    (held : SlotRelated (slots j) r a b t s) :
    SlotRelated (slots j) r a b t' s' := by
  rcases held with ⟨e, f, rfl, rfl, rel⟩ | ⟨v, w, rfl, rfl, zero, world, seen⟩
  · exact .inl ⟨e, f, rfl, rfl, compat.related apart effect rel⟩
  · exact .inr ⟨v, w, rfl, rfl, zero, compat.world apart effect world, seen⟩

private theorem frame (compat : Compatible slots) {i j n r : Nat} {t s t' s' : Sparse.State}
    {a b : Thread} (selected : i < n) (apart : i ≠ j) (effect : (slots i).effect t s t' s')
    (held : At slots n j r t s a b) : At slots n j r t' s' a b := by
  cases held with
  | ordinary held => exact .ordinary (slot_frame compat apart effect held)
  | pending parent child =>
    refine .pending (slot_frame compat apart effect parent) ?_
    intro k future
    obtain ⟨rank, held⟩ := child k future
    exact ⟨rank, slot_frame compat (Nat.ne_of_lt (Nat.lt_of_lt_of_le selected future)) effect held⟩

private theorem enlarge {n n' i r : Nat} {t s : Sparse.State} {a b : Thread}
    (size : n ≤ n') (held : At slots n i r t s a b) : At slots n' i r t s a b := by
  cases held with
  | ordinary rel => exact .ordinary rel
  | pending parent child => exact .pending parent (fun j fresh => child j (Nat.le_trans size fresh))

private def setRank (r : Nat → Nat) (i rank : Nat) (j : Nat) := if j = i then rank else r j

private theorem replace (compat : Compatible slots)
    {r : Nat → Nat} {t s : Example18.Pool} {i rank : Nat} {a b a' b' : Thread} {t' s' : Sparse.State}
    (held : Related slots r t s) (atT : t.threads[i]? = some a) (atS : s.threads[i]? = some b)
    (effect : (slots i).effect t.state s.state t' s')
    (next : SlotRelated (slots i) rank a' b' t' s') :
    Related slots (setRank r i rank) (t.replace i a' t') (s.replace i b' s') := by
  refine ⟨by simpa [Concurrent.Pool.replace] using held.1, ?_⟩
  intro j x y tx sy
  change (t.threads.set i a')[j]? = some x at tx
  change (s.threads.set i b')[j]? = some y at sy
  by_cases same : j = i
  · subst j
    rw [List.getElem?_set_self (bound atT)] at tx
    rw [List.getElem?_set_self (bound atS)] at sy
    cases tx
    cases sy
    simpa [Concurrent.Pool.replace, setRank] using
      (At.ordinary (size := t.threads.length) next)
  · rw [List.getElem?_set_ne (Ne.symm same)] at tx sy
    simpa [Concurrent.Pool.replace, setRank, same] using
      frame compat (bound atT) (Ne.symm same) effect (held.2 j x y tx sy)

private theorem append_length (p : Example18.Pool) (i : Nat) (parent : Thread) (child : Source.Expr) :
    (replaceAndAppend p i parent p.state [child]).threads.length = p.threads.length + 1 := by
  simp [replaceAndAppend, Concurrent.Pool.replace]

private theorem append_old {p : Example18.Pool} {i j : Nat} {parent : Thread} {child : Source.Expr}
    (old : j < p.threads.length) :
    (replaceAndAppend p i parent p.state [child]).threads[j]? = (p.threads.set i parent)[j]? := by
  simp [replaceAndAppend, Concurrent.Pool.replace, List.getElem?_append_left, old]

private theorem append_child (p : Example18.Pool) (i : Nat) (parent : Thread) (child : Source.Expr) :
    (replaceAndAppend p i parent p.state [child]).threads[p.threads.length]? = some (asThread child) := by
  simp [replaceAndAppend, Concurrent.Pool.replace]

/-- A real birth preserves all old ranks, including the parent's. The
child witness uses the pre-birth pool length on both sides. -/
theorem register_child {r : Nat → Nat} {t s : Example18.Pool} {i rChild : Nat}
    {a b parentT parentS : Thread} {ct cs : Source.Expr}
    (held : Related slots r t s) (atT : t.threads[i]? = some a) (atS : s.threads[i]? = some b)
    (parent : SlotRelated (slots i) (r i) parentT parentS t.state s.state)
    (child : SlotRelated (slots t.threads.length) rChild (asThread ct) (asThread cs) t.state s.state) :
    Related slots (register r t.threads.length rChild)
      (replaceAndAppend t i parentT t.state [ct]) (replaceAndAppend s i parentS s.state [cs]) := by
  refine ⟨by rw [append_length, append_length, held.1], ?_⟩
  intro j x y tx sy
  have limit := bound tx
  rw [append_length] at limit
  by_cases old : j < t.threads.length
  · have oldS := held.1 ▸ old
    rw [append_old old] at tx
    rw [append_old oldS] at sy
    have unchanged : register r t.threads.length rChild j = r j := by
      simp [register, Nat.ne_of_lt old]
    rw [unchanged, append_length]
    by_cases selected : j = i
    · subst j
      rw [List.getElem?_set_self (bound atT)] at tx
      rw [List.getElem?_set_self (bound atS)] at sy
      cases tx
      cases sy
      exact .ordinary parent
    · rw [List.getElem?_set_ne (Ne.symm selected)] at tx sy
      exact enlarge (Nat.le_succ _) (held.2 j x y tx sy)
  · have atChild : j = t.threads.length := by omega
    subst j
    rw [append_child] at tx
    have sourceChild := append_child s i parentS cs
    rw [← held.1] at sourceChild
    rw [sourceChild] at sy
    cases tx
    cases sy
    rw [append_length]
    change At slots _ _ (register r t.threads.length rChild t.threads.length) t.state s.state _ _
    simpa [register] using (At.ordinary (size := t.threads.length + 1) child)

theorem ordinary_ready {r : Nat} {i : Nat} {a b : Thread} {t s : Sparse.State} {e : Source.Expr}
    (rel : SlotRelated (slots i) r a b t s) (found : a = .inl e) :
    Concurrent.Reducible (Entry.Scheduled.Step target) t e := by
  rcases rel with ⟨x, y, atX, _, related⟩ | ⟨_, _, atX, _⟩
  · obtain ⟨rfl, status⟩ := is_running (found.symm.trans atX)
    obtain ⟨out, step⟩ := (slots i).sim.ready related status
    exact ⟨asThread out.1, out.2, out.1, step, rfl⟩
  · rw [found] at atX
    cases atX

private theorem advance_ordinary (compat : Compatible slots)
    {r : Nat → Nat} {t s t' : Example18.Pool} {i : Nat} {e : Source.Expr} {b : Thread}
    (held : Related slots r t s) (atT : t.threads[i]? = some (.inl e)) (atS : s.threads[i]? = some b)
    (stored : SlotRelated (slots i) (r i) (.inl e) b t.state s.state)
    (actual : PoolStep (Entry.Scheduled.Step target) t i t') :
    ∃ n r' s', Finite.Steps source s (List.replicate n i) s' ∧ Related slots r' t' s' ∧
      (n = 0 → r' i < r i) ∧ ∀ j, j ≠ i → r' j = r j := by
  cases actual with
  | @run input next state found chosen =>
    cases Option.some.inj (found.symm.trans atT)
    rcases stored with ⟨a, back, atA, rfl, rel⟩ | ⟨_, _, impossible, _⟩
    · obtain ⟨rfl, _⟩ := is_running atA
      obtain ⟨out, edge, rfl⟩ := chosen
      obtain ⟨n, rank, after, trace, strict, nextRel, effect⟩ :=
        (slots i).advance (next := (out, state)) rel edge
      refine ⟨n, setRank r i rank, _, Finite.of_scheduled ((local_replay trace).toPool atS),
        replace compat held atT atS effect (.inl ⟨out, after.1, rfl, rfl, nextRel⟩), ?_, ?_⟩
      · intro zero
        simpa [setRank] using strict zero
      · intro j other
        simp [setRank, other]
    · cases impossible

theorem selected (compat : Compatible slots)
    {r : Nat → Nat} {t s t' : Example18.Pool} {i : Nat} {spawned : List Source.Expr}
    (held : Related slots r t s) (actual : Step target t i spawned t') :
    ∃ n r' s', Finite.Steps source s (List.replicate n i) s' ∧ Related slots r' t' s' ∧
      (n = 0 → spawned = [] ∧ r' i < r i) ∧
      ∀ j, j < t.threads.length → (j ≠ i ∨ spawned ≠ []) → r' j = r j := by
  obtain ⟨e, atT⟩ := Finite.selected_lookup actual
  obtain ⟨b, atS⟩ := source_at held atT
  have stored := held.2 _ _ _ atT atS
  cases stored with
  | ordinary slot =>
    have empty := Finite.empty_of_ready atT (ordinary_ready slot rfl) actual
    subst spawned
    obtain ⟨n, r', s', run, next, strict, other⟩ :=
      advance_ordinary compat held atT atS slot (empty_step_iff.mp actual)
    exact ⟨n, r', s', run, next, fun zero => ⟨rfl, strict zero⟩,
      fun j _ h => other j (h.resolve_right (fun bad => bad rfl))⟩
  | pending parent children =>
    obtain ⟨rfl, rfl⟩ := fork_selected_inv atT actual
    obtain ⟨rank, child⟩ := children t.threads.length (Nat.le_refl _)
    refine ⟨1, register r t.threads.length rank, _, .cons (fork_selected atS) .refl,
      register_child held atT atS parent child, nofun, ?_⟩
    intro j old _
    simp [register, Nat.ne_of_lt old]

private theorem replace_self {t : Example18.Pool} {i : Nat} {a : Thread}
    (found : t.threads[i]? = some a) : t.replace i a t.state = t := by
  obtain ⟨index, same⟩ := List.getElem?_eq_some_iff.mp found
  rcases t with ⟨threads, state⟩
  simp only [Concurrent.Pool.replace, Concurrent.Pool.mk.injEq, and_true]
  exact same ▸ List.set_getElem_self index

theorem finish (compat : Compatible slots) {r : Nat → Nat} {t s : Example18.Pool}
    {i : Nat} {v : Source.Result} (held : Related slots r t s)
    (atT : t.threads[i]? = some (.inr v)) :
    ∃ n r' s' w, Concurrent.PoolSteps (Entry.Scheduled.Step source) s (List.replicate n i) s' ∧
      Related slots r' t s' ∧ s'.threads[i]? = some (.inr w) ∧ observe v w ∧
      ∀ j, j ≠ i → r' j = r j := by
  obtain ⟨b, atS⟩ := source_at held atT
  have slot := held.2 i _ b atT atS
  cases slot with
  | ordinary slot =>
    rcases slot with ⟨a, b, atA, rfl, rel⟩ | ⟨_, w, eq, rfl, _, _, seen⟩
    · obtain ⟨n, w, back, trace, world, seen, effect⟩ := (slots i).finish rel (is_return atA)
      have result : asThread w.toExpr = .inr w := by cases w <;> rfl
      have replay := local_replay trace
      rw [result] at replay
      have actual := replay.toPool atS
      have paired := replace compat held atT atS effect
        (.inr ⟨v, w, rfl, rfl, rfl, world, seen⟩)
      rw [replace_self atT] at paired
      exact ⟨n, _, _, w, actual, paired, List.getElem?_set_self (bound atS),
        seen, fun j other => by simp [setRank, other]⟩
    · cases eq
      exact ⟨0, r, s, w, .refl, held, atS, seen, fun _ _ => rfl⟩

theorem observe_returned (compat : Compatible slots) {r : Nat → Nat} {t s : Example18.Pool}
    {i : Nat} {v w : Source.Result} (held : Related slots r t s)
    (atT : t.threads[i]? = some (.inr v)) (atS : s.threads[i]? = some (.inr w)) :
    observe v w := by
  obtain ⟨n, _, _, v', replay, _, found, seen, _⟩ := finish compat held atT
  cases n with
  | zero =>
    cases replay
    have equal := Option.some.inj (atS.symm.trans found)
    cases equal
    exact seen
  | succ n =>
    cases replay with
    | cons first _ =>
      cases first with
      | run running _ =>
        rw [atS] at running
        cases running

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing
