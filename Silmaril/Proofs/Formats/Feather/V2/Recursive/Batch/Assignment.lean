module

public import Silmaril.Formats.Feather.V2.Recursive.Batch.Defs
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch.Metadata

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch

open Silmaril.Formats
open Arrow (RecordBatch FieldNode Buffer BuffersFit)
open Arrow.RecursiveSchema.Batch
open Feather.V2.Recursive.Batch

variable {r : RecordBatch} {body : KBytes} {c m e : Cursor}

private structure Segment (r : RecordBatch) (body : KBytes) (c e : Cursor)
    (ns : List FieldNode) (bs : List Buffer) : Prop where
  nsEq : r.nodes.drop c.nodeIndex = ns ++ r.nodes.drop e.nodeIndex
  bsEq : r.buffers.drop c.bufferIndex = bs ++ r.buffers.drop e.bufferIndex
  slots : e.slots = c.slots + (ns.map FieldNode.length).sum
  ordered : BuffersFit body.len e.previousEnd (r.buffers.drop e.bufferIndex) →
    BuffersFit body.len c.previousEnd (r.buffers.drop c.bufferIndex)

private theorem Segment.append {ns ns' bs bs'} (a : Segment r body c m ns bs)
    (b : Segment r body m e ns' bs') : Segment r body c e (ns ++ ns') (bs ++ bs') := by
  refine ⟨by rw [a.nsEq, b.nsEq, List.append_assoc], by rw [a.bsEq, b.bsEq, List.append_assoc],
    ?_, fun h => a.ordered (b.ordered h)⟩
  rw [List.map_append, List.sum_append, b.slots, a.slots, Nat.add_assoc]

private theorem drop_head {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    l.drop i = x :: l.drop (i + 1) := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.drop_eq_getElem_cons bound

private theorem region {b : Buffer} (h : Region r body c b) :
    Segment r body c (c.afterBuffer b) [] [b] := by
  refine ⟨rfl, drop_head h.ordinal, rfl, fun tail => ?_⟩
  rw [drop_head h.ordinal]
  exact ⟨h.fits, tail⟩

private theorem own {rows k p next} (h : Own r body c rows k p next e) :
    Segment r body c e [] p.toList := by
  cases h with
  | struct => exact ⟨rfl, rfl, rfl, id⟩
  | values _ h _ | list h _ _ => exact region h

variable {limits : Limits} {schema : Arrow.RecursiveSchema.Schema} {layouts : List FieldLayout}

private theorem walk {cap d rows fs} (h : Forest r body cap d rows fs c layouts e) :
    Segment r body c e (layouts.flatMap nodes) (buffers layouts) ∧
      (c.slots ≤ cap → e.slots ≤ cap) := by
  induction h with
  | nil => exact ⟨⟨rfl, rfl, rfl, id⟩, id⟩
  | @cons d rows name nullable k children siblings c n v p childRows childStart kids middle rest stop
      _ atNode _ _ fit valid _ payload _ _ child tail =>
    have node : Segment r body c (c.afterNode n) [n] [] := ⟨drop_head atNode, rfl, rfl, id⟩
    have localPart := (node.append (region valid)).append (own payload)
    have all := (localPart.append child.1).append tail.1
    refine ⟨?_, fun _ => tail.2 (child.2 ?_)⟩
    · simpa [nodes, buffers, FieldLayout.buffers, List.append_assoc] using all
    · rw [localPart.slots]
      exact fit

public theorem exhaustion (h : Complete r body limits schema layouts e) :
    layouts.flatMap nodes = r.nodes ∧ buffers layouts = r.buffers ∧
    e.slots = (r.nodes.map FieldNode.length).sum ∧ e.slots ≤ limits.slots ∧
    BuffersFit body.len 0 r.buffers := by
  obtain ⟨s, fit⟩ := walk h.forest
  have ns : layouts.flatMap nodes = r.nodes := by simpa [h.nodes] using s.nsEq.symm
  have bs : buffers layouts = r.buffers := by simpa [h.buffers] using s.bsEq.symm
  exact ⟨ns, bs, by simpa [ns] using s.slots, fit (Nat.zero_le _),
    s.ordered (by simp [h.buffers, BuffersFit])⟩

private theorem ordered {len prev : Nat} {bs : List Buffer} (h : BuffersFit len prev bs) :
    bs.Pairwise (fun a b => a.offset + a.length ≤ b.offset) := by
  induction bs generalizing prev with
  | nil => exact .nil
  | cons b bs ih =>
    exact .cons (fun _ member => (h.2.mem_fits member).1) (ih h.2)

public theorem regions (h : Complete r body limits schema layouts e) :
    (∀ b ∈ r.buffers, b.offset % 8 = 0 ∧ b.offset + b.length ≤ body.len) ∧
    r.buffers.Pairwise (fun a b => a.offset + a.length ≤ b.offset) := by
  have fit := (exhaustion h).2.2.2.2
  exact ⟨fun _ hb => (fit.mem_fits hb).2, ordered fit⟩

private theorem prepend {s : KBytes} {i a z n : Nat} (pre : OffsetPrefix s i a)
    (tail : Steps s n i a z) : Offsets s (n + i) z := by
  induction pre generalizing n with
  | zero read => exact ⟨((Arrow.Body.offsetAt_iff ..).mp read).1, tail⟩
  | @step index prev curr _ read order ih =>
    obtain ⟨word, sign⟩ := (Arrow.Body.offsetAt_iff ..).mp read
    rw [show n + (index + 1) = (n + 1) + index by omega]
    exact ih (.next word sign order tail)

variable {ipc : Arrow.Limits} {s : KBytes} {len cap : Nat}
  (w : Feather.V2.Temporal.Metadata.BatchAt ipc s r len)

private theorem from_buffer {b : Buffer} (h : BufferWire (carrier w body cap) c b) :
    Region r body c b := by
  exact ⟨(buffer_iff w).mp h.original, h.region⟩

private theorem from_payload {n : FieldNode} {k : Arrow.RecursiveSchema.Wire.Kind}
    {p : Option Buffer} {rows : Nat} (h : PayloadWire (carrier w body cap) c n k p rows e) :
    Own r body c n.length k p rows e := by
  cases h with
  | struct => exact .struct
  | values signed buf size => exact .values signed (from_buffer w buf) size
  | offsets buf size pre =>
    refine .list (from_buffer w buf) size ?_
    simpa [carrier] using prepend pre .done

public theorem from_fields {d rows : Nat} {fs : List Arrow.RecursiveSchema.Field}
    (h : FieldsWire (carrier w body cap) d rows fs c layouts e) :
    Forest r body cap d rows fs c layouts e := by
  induction d generalizing rows fs c layouts e with
  | zero =>
    cases h with
    | nil => exact .nil
    | cons head _ => cases head
  | succ d child =>
    induction fs generalizing c layouts e with
    | nil => cases h; exact .nil
    | cons f fs tail =>
      cases h with
      | cons head rest =>
        cases head with
        | field arity node valid extent payload kids =>
          exact .cons arity ((node_iff w).mp node.original) node.length_eq node.count_bound
            node.slots_bound (from_buffer w valid) extent (from_payload w payload) (child kids) (tail rest)

end Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch
