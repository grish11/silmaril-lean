module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Defs
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter

open Silmaril.Formats Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter
open Feather.V2.MapInt32 (Layout record)
open Arrow.MetadataWriter.Wire (words halfwords longs)
open Arrow.StreamWriter (Window)

@[expose] public def head := words [24, halfwords 12 24, halfwords 4 6, halfwords 8 16, 0, 0,
  20, halfwords 4 3, 32, 0]
@[expose] public def table := words [halfwords 10 24, halfwords 8 16, 20, 0, 16, 0]
@[expose] public def links := words [12, 80, 0, 4]
@[expose] public def buffers := words [0, 7]

@[expose] public def pairs {α : Type} (xs : List α) (a b : α → Nat) :=
  xs.flatMap fun x => [a x, b x]

private def nodes (d : Layout) := pairs (record d).nodes Arrow.FieldNode.length Arrow.FieldNode.nullCount
private def regions (d : Layout) := pairs d.buffers Arrow.Buffer.offset Arrow.Buffer.length

private theorem spelled (d : Layout) (len : Nat) :
    metadata d len = (head ++ longs [len]) ++ (table ++ (longs [d.parent.length] ++
      (links ++ (longs (nodes d) ++ (buffers ++ longs (regions d)))))) := rfl

public theorem len_append (a b : KBytes) : (a ++ b).len = a.len + b.len := rfl

private theorem wf_cat (a b : KBytes) : (a ++ b).wf = (a.wf && b.wf) := by
  change ((a.len + b.len == a.len + b.len) && a.wf && b.wf) = _
  simp

private theorem nlen (d : Layout) : (nodes d).length = 8 := rfl
private theorem rlen (d : Layout) : (regions d).length = 14 := rfl

public theorem extent (d : Layout) (len : Nat) :
    (metadata d len).wf = true ∧ (metadata d len).len = 280 := by
  rw [spelled]
  constructor
  · simp [head, table, links, buffers, words, longs, wf_cat, Arrow.Writer.emitWords_wf]
  · simp [len_append, head, table, links, buffers, words, longs, Arrow.Writer.emitWords_length, nlen, rlen]

/-- Transport each bounded little-endian read through a subtree and
then across an arbitrary representation of the same octets. -/
@[expose] public def Reads (s : KBytes) (pos : Nat) (p : KBytes) : Prop :=
  ∀ off w, off + w ≤ p.len → s.readLE (pos + off) w = p.readLE off w

variable {s p : KBytes} {d : Layout} {len pos : Nat}

private theorem reads (wf : s.wf = true) (bytes : s.toList = (metadata d len).toList)
    (win : Window p (metadata d len) pos) (wp : p.wf = true) (bound : pos + p.len ≤ 280) :
    Reads s pos p := by
  obtain ⟨wm, lm⟩ := extent d len
  intro off w hw
  have inside : pos + off + w ≤ (metadata d len).len := by omega
  rw [KBytes.readLE_eq s wf, bytes, KBytes.length_toList _ wm, ite_eq_left inside,
    KBytes.readLE_eq p wp, KBytes.length_toList _ wp, ite_eq_left hw,
    ← KBytes.toList_slice _ _ _ wm inside, ← KBytes.toList_slice _ _ _ wp hw, win.slice _ _ hw]

public structure Parts (s : KBytes) (d : Layout) (len : Nat) : Prop where
  source : s.wf = true
  size : s.len = 280
  first : Reads s 0 head
  body : Reads s 40 (longs [len])
  header : Reads s 48 table
  rows : Reads s 72 (longs [d.parent.length])
  pointers : Reads s 80 links
  nodes : Reads s 96 (longs (pairs (record d).nodes Arrow.FieldNode.length Arrow.FieldNode.nullCount))
  count : Reads s 160 buffers
  regions : Reads s 168 (longs (pairs d.buffers Arrow.Buffer.offset Arrow.Buffer.length))

public theorem parts (wf : s.wf = true) (bytes : s.toList = (metadata d len).toList) : Parts s d len := by
  have sz : (longs (nodes d)).len = 64 := by simp [longs, Arrow.Writer.emitWords_length, nlen]
  have endNodes (k : Nat) : 160 + k = 48 + (24 + (8 + (16 + ((longs (nodes d)).len + k)))) := by omega
  have n : s.len = 280 := by
    rw [← KBytes.length_toList _ wf, bytes, KBytes.length_toList _ (extent d len).1, (extent d len).2]
  constructor
  · exact wf
  · exact n
  all_goals refine reads wf bytes ?_ ?_ ?_
  all_goals first
    | solve | simp [Arrow.Writer.emitWords_wf, head, table, links, buffers, words, longs,
        Arrow.Writer.emitWords_length, pairs, record, Layout.buffers]
    | rw [spelled]
  · exact .left (.left .self _) _
  · exact .left (.right _ .self) _
  · exact .right _ (.left .self _)
  · exact .right _ (.right _ (.left .self _))
  · exact .right _ (.right _ (.right _ (.left .self _)))
  · exact .right _ (.right _ (.right _ (.right _ (.left .self _))))
  · rw [show 160 = _ from endNodes 0]
    exact .right _ (.right _ (.right _ (.right _ (.right _ (.left .self _)))))
  · rw [show 168 = _ from endNodes 8]
    exact .right _ (.right _ (.right _ (.right _ (.right _ (.right _ .self)))))

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter
