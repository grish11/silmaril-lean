module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.StreamWriter.Defs
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Wire
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter

open Silmaril.Formats
open Parquet.MapFile.V2Plain.ToArrow (Groups)
open Parquet.MapFile.V2Plain.ToArrow.Ipc Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter
open Arrow.StreamWriter (Window)

private theorem nested {a b s : KBytes} {i j : Nat} (inner : Window a b i) (outer : Window b s j) :
    Window a s (j + i) := by
  induction outer with
  | self => simpa
  | left _ back ih => exact .left ih back
  | right front _ ih => rw [Nat.add_assoc]; exact .right front ih

private theorem counts (name : String) (pos : Nat) (ps : Groups) :
    let bs := placed name pos ps
    groups bs = ps ∧ bs.length = ps.length ∧ height bs = rowCount ps ∧ count bs = entryCount ps := by
  induction ps generalizing pos with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons rs ps ih =>
    have h := ih (next (RecordWriter.batch name pos rs))
    simpa [placed, groups, height, count, rowCount, entryCount, RecordWriter.batch] using h

public theorem observations (name : String) (ps : Groups) :
    let bs := batches name ps
    groups bs = ps ∧ bs.length = ps.length ∧ height bs = rowCount ps ∧ count bs = entryCount ps :=
  counts name (SchemaWriter.cursor name) ps

private theorem append (name : String) (pos : Nat) (ps qs : Groups) :
    placed name pos (ps ++ qs) = placed name pos ps ++ placed name (pos + recordBytes ps) qs := by
  induction ps generalizing pos with
  | nil => simp [placed, recordBytes]
  | cons rs ps ih => simp [placed, ih, RecordWriter.next_cursor, recordBytes, Nat.add_assoc]

public theorem positions (name : String) (ps qs : Groups) :
    batches name (ps ++ qs) = batches name ps ++ placed name (cursor name ps) qs :=
  append name (SchemaWriter.cursor name) ps qs

variable {name : String} {l : Caps} {entryCap pos : Nat} {s : KBytes} {ps qs : Groups}

/-- Lift each frame and the unconsumed tail into the original carrier.
The induction stops at an arbitrary cut. -/
public theorem walk (wf : s.wf = true) (ok : PerRecord l entryCap ps) (aligned : pos % 8 = 0)
    (w : Window (tail (ps ++ qs)) s pos) :
    Chain l s name pos (pos + recordBytes ps) (placed name pos ps) ∧
      Window (tail qs) s (pos + recordBytes ps) ∧ (pos + recordBytes ps) % 8 = 0 := by
  induction ps generalizing pos with
  | nil => exact ⟨.nil _, w, aligned⟩
  | cons rs ps ih =>
    let b := RecordWriter.batch name pos rs
    change Window (RecordWriter.frame rs ++ tail (ps ++ qs)) s pos at w
    have here := nested (.left .self (tail (ps ++ qs))) w
    have later := nested (.right (RecordWriter.frame rs) .self) w
    have step : next b = pos + (RecordWriter.frame rs).len := by
      simp only [b, RecordWriter.next_cursor, (RecordWriter.frame_extent rs).2.1, Nat.add_assoc]
    have at_ : Record l s name pos b := RecordWriter.selected (ok rs (by simp)) wf aligned here
    have ready := (RecordWriter.progress name rs aligned).2
    simp only [Nat.add_zero, ← step] at later
    obtain ⟨more, suffix, finish⟩ := ih (fun a mem => ok a (by simp [mem])) ready later
    have stop : pos + recordBytes (rs :: ps) = next b + recordBytes ps := by
      simp [b, recordBytes, RecordWriter.next_cursor, Nat.add_assoc]
    rw [stop]
    exact ⟨.cons at_ more, suffix, finish⟩

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter
