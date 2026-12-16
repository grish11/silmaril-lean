module

public import Silmaril.Machine.SQLiteCSL.Clients.Defs

public section
namespace Silmaril.Proofs.Machine.SQLiteCSL.Clients

open Silmaril.Machine.MemInterface.V2.Sail
open Silmaril.Machine.SQLiteCSL
open Silmaril.Machine.SQLiteCSL.Buffer
open Silmaril.Machine.SQLiteCSL.Mixed
open Silmaril.Machine.SQLiteCSL.Clients
open Silmaril.SSA.RangeCSL (Agrees slice whole Share)
open _root_.SSA.SepAlg (Join)

variable {key t i : Nat} {s : State} {b : Box} {h f w : Bytes}

theorem append_checked (a : Append) (hb : b.ready) (fast : a.fast b) :
    Live b.heap (some a.dst) .write a.dst.address a.count ∧
      Live b.heap (some a.source) .read a.source.address a.count := by
  obtain ⟨_, pos, bound, _, ⟨x, dst⟩, y, src⟩ := fast
  have hc : b.heap.check a.dst .write a.count = .ok x := by
    have lookup : b.heap.table.lookup a.dst = b.heap.table.lookup a.text := rfl
    have perm := (Alloc.checked_live dst).2.2.2.1
    have le := (Alloc.checked_live dst).2.2.2.2.1
    have fits : a.dst.offset + a.count ≤ x.capacity := by
      unfold Append.len at bound
      change a.text.offset + a.used + a.count ≤ x.capacity
      omega
    have found : b.heap.table.lookup a.text = some x := by
      unfold Alloc.Heap.check at dst
      split at dst <;> grind
    have p : a.dst.permits .write = true := perm
    simp [Alloc.Heap.check, lookup, found, p, fits]
  exact ⟨live_positive hb.1 pos hc, live_positive hb.1 pos src⟩

theorem append_output (a : Append) (b : Box) : a.output b (result b a.cmd) := by
  intro j
  have addr : a.dst.address = a.text.address + a.used := by
    simp [Append.dst, Alloc.Ref.address, Alloc.Ref.advance, Nat.add_assoc]
  simp only [result, Append.cmd, Bulk.paint, Bulk.Op.input, Bulk.Input.get, addr,
    Nat.add_zero, Nat.add_assoc, Nat.add_le_add_iff_left, Nat.add_lt_add_iff_left,
    Nat.add_sub_add_left, Append.len]
  rfl

theorem append_triple (a : Append) (hb : b.ready) (fast : a.fast b)
    (l : Mutex.Lock Box) (L : Set R.carrier) (n : Nat) {q : Share} {old src : Nat → Option (BitVec 8)}
    (split : Join (slice whole a.dst.address a.count old) (slice q a.source.address a.count src) h)
    (j : Join h f w) (hv : Agrees w b.heap.bytes) :
    (applyAt l.key t i (copy l.key t a.refs a.cmd)).Triple (Mutex.bank l L)
      (R.sep (Mutex.ticket l t (n+1)) (owns i (· = b)))
      (fun _ => R.sep (Mutex.ticket l t (n+1))
        (owns i (fun u => Framed b a.cmd h f w u ∧ u.ready ∧ a.output b u))) := by
  obtain ⟨dst, source⟩ := append_checked a hb fast
  obtain ⟨dom, own⟩ := memcpy_domain (refs := a.refs) dst source split
  refine (copy_triple l L n dom own j hv).consequence le_rfl ?_
  rintro _ _ ⟨_, _, g, tick, u, frame, eq⟩
  have eu := frame.1
  subst u
  exact ⟨_, _, g, tick, _, ⟨frame, hb, append_output a b⟩, eq⟩

theorem clear_normal (n : BitVec 64) (own : s.owners key = some t)
    {old : Box} (hr : Resized n.toNat old b) :
    ∃ u, clear key t n s b () = some u ∧ Initialized n u := by
  obtain ⟨hb, _, post⟩ := hr
  cases e : b.reply with
  | none => exact ⟨b, by simp [clear, e], hb, by simp [e]⟩
  | some r =>
    rw [e] at post
    obtain ⟨saved, pos, _, ⟨block, hc⟩, _⟩ := post
    have dom : Domain b.heap ⟨some r, none⟩ (fill r n) :=
      ⟨live_positive hb.1 pos hc, (fun _ g => nomatch g), fun _ g => nomatch g⟩
    have spec : (port key ⟨some r, none⟩).spec t (fill r n) (b.heap,s,()) =
        some (.ok r.address, (result b (fill r n)).heap,s,()) :=
      (Bulk.spec_ok ..).mpr ⟨allowed own dom, rfl, rfl⟩
    refine ⟨result b (fill r n), ?_, hb, ?_⟩
    · unfold clear
      rw [e]
      simp only [copy, spec]
      rfl
    · intro r' eq
      change b.reply = some r' at eq
      cases Option.some.inj (e.symm.trans eq)
      refine ⟨saved, ?_⟩
      intro j hj
      simp [result, fill, Bulk.paint, Bulk.Op.input, Bulk.Input.get, hj]

theorem scratch_triple (l : Mutex.Lock Box) (L : Set R.carrier) (n : BitVec 64) (d : Nat) :
    (scratch l t i n).Triple (Mutex.bank l L)
      (R.sep (Mutex.ticket l t (d+1)) (owns i Box.ready))
      (fun _ => R.sep (Mutex.ticket l t (d+1)) (owns i (Initialized n))) := by
  let Q := fun u => ∃ b, Resized n.toNat b u
  refine (apply_rule (resize n) l L t i d Box.ready Q ?_).seq
    (apply_rule (clear l.key t n) l L t i d Q (Initialized n) ?_)
  · intro s b c _ hb
    obtain ⟨u, e, post⟩ := resize_normal n s b hb c
    exact ⟨u, e, b, post⟩
  · rintro s b _ own ⟨old, post⟩
    exact clear_normal n own post

theorem guarded_scratch (l : Mutex.Lock Box) (n : BitVec 64) :
    (Mutex.critical l t (scratch l t i n)).Triple (Mutex.bank l (owns i Box.ready))
      (Mutex.ticket l t 0) (fun _ => Mutex.ticket l t 0) := by
  have h := scratch_triple (t := t) (i := i) l (owns i Box.ready) n 0
  refine (Mutex.first l _ t).seq ((h.consequence le_rfl ?_).seq (Mutex.last l _ t))
  rintro _ _ ⟨_, _, j, tick, u, h, eq⟩
  exact ⟨_, _, j, tick, u, h.1, eq⟩

end Silmaril.Proofs.Machine.SQLiteCSL.Clients
