module

public import Silmaril.SSA.SeparationComparison.Reachable.Defs
public import Silmaril.Proofs.SSA.SeparationComparison.Reachable.Load

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, parallel §§9.2–9.6.
See `NOTICES/KrishnaswamiSSA` for attribution and revision. -/

public section
namespace SSA.SeparationComparison.Reachable.Proofs
open Nom Machine RA SepAlg HeapLaws Silmaril.SSA.RARawTriples

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]

open Silmaril.SSA.RAMovingFrame

variable {τ ρ x y : A} {v : Val A} {w k : WStore A (Val A)} {B : Finset A}

variable {t : ℕ} {U : View A} {acq : Bool} {b : Val A}

private abbrev logAt (y : A) (t : ℕ) : Hist A (Val A) :=
  (Hist.empty.add 0 (.num 0, View.zero)).add t (.num 1, View.zero.set y t)

omit [DecidableEq A] [Infinite A] in
theorem probe_true (τ y x : A) : probe τ y true x =
    Tree.node (load τ x) (fun _ => Tree.op (load τ y)) := by
  unfold probe
  simp only [↓reduceIte, lower, HeapLaws.read, Tree.mapSig_bind, Tree.mapSig_op, Tree.bind_node, Tree.ret_bind]
  rfl

omit [DecidableEq A] [Infinite A] in
theorem probe_false (τ y x : A) : probe τ y false x = Tree.op (load τ y) :=
  lower_read τ y

private theorem old_values (key : w.val.val τ = some (.view U))
    (hist : w.val.val y = some (.hist (logAt y t)))
    (e : (raW A (Val A)).Exits (Tree.op (load τ y)) w B b k) :
    b = .num 1 ∨ U.ts y = 0 ∧ b = .num 0 := by
  obtain ⟨_, _, _, _, s, more, _⟩ := exits_node e
  obtain ⟨u, z, P, le, msg, rfl, _⟩ := load_inv key hist s
  obtain ⟨_, rfl, _⟩ := (raW A (Val A)).exits_ret_iff.mp more
  by_cases last : u = t
  · simp only [last, logAt, Hist.add_msg_self, Option.some.injEq, Prod.mk.injEq] at msg
    exact .inl msg.1.symm
  rw [logAt, Hist.add_msg_ne _ _ last] at msg
  cases u with
  | zero => exact .inr ⟨Nat.eq_zero_of_le_zero le, (Prod.mk.inj (Option.some.inj msg)).1.symm⟩
  | succ => simp [Hist.add_msg, Hist.empty] at msg

-- After an acquire of the fresh cell the reader must see the peer's write.
private theorem acquired (key : w.val.val τ = some (.view View.zero))
    (hx : w.val.val x = some (.hist (Hist.empty.add 0 (v, View.zero.set y t))))
    (hy : w.val.val y = some (.hist (logAt y t))) {d : Tree (raSig A (Val A)).R (Val A)}
    (s : (raW A (Val A)).Step (Tree.node (load τ x) (fun _ => Tree.op (load τ y))) w B d k) :
    d = Tree.op (load τ y) ∧ ∃ U, k.val.val τ = some (.view U) ∧ U.ts y = t ∧
      k.val.val y = some (.hist (logAt y t)) := by
  have ne : y ≠ τ := by rintro rfl; rw [key] at hy; cases hy
  obtain ⟨u, z, P, _, msg, eq, upd⟩ := load_inv key hx s
  have le := (single_last v (View.zero.set y t)).2 u (by rw [msg]; exact Option.some_ne_none _)
  rw [Nat.eq_zero_of_le_zero le, Hist.add_msg_self] at msg
  cases msg
  rw [upd]
  refine ⟨eq, _, Store.put_val_self .., ?_, (Store.put_val_ne _ _ ne).trans hy⟩
  change max 0 ((View.zero.set y t).ts y) = t
  simp

theorem probe_bound (ready : Published τ y x v w) (e : (raW A (Val A)).Exits (probe τ y acq x) w B b k) :
    b = .num 1 ∨ acq = false ∧ b = .num 0 := by
  obtain ⟨_, t, pos, key, hx, hy⟩ := ready
  cases acq with
  | false =>
    rw [probe_false] at e
    exact (old_values key hy e).imp_right fun h => ⟨rfl, h.2⟩
  | true =>
    rw [probe_true] at e
    obtain ⟨_, _, _, _, s, more, _⟩ := exits_node e
    obtain ⟨rfl, U, a, atY, m⟩ := acquired key hx hy s
    exact .inl ((old_values a m more).resolve_right fun e => pos.ne' (atY.symm.trans e.1))

theorem probe_exists (ready : Published τ y x v w) (value : b = .num 1 ∨ acq = false ∧ b = .num 0) :
    ∃ k, (raW A (Val A)).Exits (probe τ y acq x) w ∅ b k := by
  obtain ⟨_, t, pos, key, hx, hy⟩ := ready
  rcases value with rfl | ⟨rfl, rfl⟩
  · cases acq with
    | false =>
      rw [probe_false]
      obtain ⟨k, s, _⟩ := select_msg key hy (Nat.zero_le t) (Hist.add_msg_self ..) (load_support τ y)
      exact ⟨k, Exits.step_empty s (.ret ..)⟩
    | true =>
      rw [probe_true]
      obtain ⟨k, s, _⟩ := select_msg key hx (t := 0) le_rfl (Hist.add_msg_self ..)
        (Tree.finSupp_node_const (load τ x) (load_support τ y))
      obtain ⟨_, U, a, atY, m⟩ := acquired key hx hy s
      obtain ⟨l, s', _⟩ := select_msg a m atY.le (Hist.add_msg_self ..) (load_support τ y)
      exact ⟨l, Exits.step_empty s (Exits.step_empty s' (.ret ..))⟩
  · rw [probe_false]
    have old : (logAt y t).msg 0 = some (.num 0, View.zero) := by simp [logAt, Hist.add_msg, pos.ne]
    obtain ⟨k, s, _⟩ := select_msg key hy (t := 0) le_rfl old (load_support τ y)
    exact ⟨k, Exits.step_empty s (.ret ..)⟩

theorem probe_safe (ready : Published τ y x v w) (acq : Bool) :
    ¬ (raW A (Val A)).Faults (probe τ y acq x) w ∧ ¬ (raW A (Val A)).Diverges (probe τ y acq x) w := by
  obtain ⟨_, t, _, key, hx, hy⟩ := ready
  cases acq with
  | false =>
    rw [probe_false, faults_op_iff]
    exact ⟨sub_step_ne_none.mpr (read_ne_none_of_wf w.wf key hy), not_diverges_op⟩
  | true =>
    rw [probe_true]
    constructor
    · intro fault
      rcases faults_node fault with err | ⟨_, _, k, s, f⟩
      · exact sub_step_ne_none.mpr (read_ne_none_of_wf w.wf key hx) err
      obtain ⟨rfl, _, a, _, m⟩ := acquired key hx hy s
      exact sub_step_ne_none.mpr (read_ne_none_of_wf k.wf a m) (faults_op_iff.mp f)
    · intro div
      obtain ⟨_, _, _, s, more⟩ := diverges_node div
      rw [(acquired key hx hy s).1] at more
      exact not_diverges_op more

end SSA.SeparationComparison.Reachable.Proofs
