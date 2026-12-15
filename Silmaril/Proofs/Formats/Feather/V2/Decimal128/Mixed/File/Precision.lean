module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.File.Defs
import all Silmaril.Formats.Feather.V2.Decimal128.Mixed.File.Reader.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.File.Read
import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.File

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Decimal128
open Silmaril.Formats.Feather.V2.Decimal128.Mixed.File

variable {limits : ObservationLimits} {input : KBytes} {ix : Index} {b : FileBlock}
  {x : Batch} {y : Mixed.Result} {i j prior : Nat}

private theorem visit_error (w : IndexAt limits.ipc input ix) (mem : b ∈ ix.blocks)
    (r : BlockAt w b x) (cap : Budget limits ix (prior + x.rows))
    (obs : Observed .physical ix x y) (bad : x.firstFailure j) :
    visit .checked limits input ix prior b = .error (.precision j) := by
  obtain ⟨before, v, after, split, rfl, good, bad⟩ := bad
  have schema := Except.ok.inj ((Mixed.read_schema r.record.header).symm.trans (Mixed.read_schema w.message))
  unfold Budget at cap
  rw [← schema, ← r.rows] at cap
  have cols := obs.2.2.1
  rw [← r.slots] at split cols
  rw [checked_eq w mem r]
  exact (Mixed.precision_error r.record cap.1 cap.2 cols split good bad).2

public theorem indexed_precision_error (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (r : BlockAt w b x) (cap : Budget limits ix x.rows)
    (obs : Observed .physical ix x y) (bad : x.firstFailure j) :
    readAt .physical limits input i = .ok (some y) ∧
      readAt .checked limits input i = .error (.record i (.precision j)) := by
  refine ⟨(indexed_iff w pos r y).mpr ⟨cap, obs⟩, ?_⟩
  have err := visit_error (prior := 0) w (List.mem_of_getElem? pos) r (by simpa using cap) obs bad
  simp [readAt, index w, pos, Option.mapM, err, Except.mapError, bind, Except.bind]

/-- A failing block terminates traversal. Only the prefix contributes
to its ordinal and prior budget. The trailing payloads need no witnesses. -/
private theorem prefix_error (w : IndexAt limits.ipc input ix) {earlier rest : List FileBlock}
    {xs : List Batch} (sub : earlier ⊆ ix.blocks) (mem : b ∈ ix.blocks)
    (rs : List.Forall₂ (fun b x => Nonempty (BlockAt w b x)) earlier xs)
    (good : ∀ t ∈ xs, t.valid .checked)
    (r : BlockAt w b x) (cap : Budget limits ix (prior + (xs.map Batch.rows).sum + x.rows))
    (obs : Observed .physical ix x y) (bad : x.firstFailure j) :
    readBlocks .checked limits input ix i prior (earlier ++ b :: rest) =
      .error (.record (i + earlier.length) (.precision j)) := by
  induction rs generalizing prior i with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at cap
    have err := visit_error w mem r cap obs bad
    simp [readBlocks, err, Except.mapError, bind, Except.bind]
  | @cons a t bs xs wire more ih =>
    obtain ⟨wire⟩ := wire
    obtain ⟨valid, good⟩ := List.forall_mem_cons.mp good
    obtain ⟨z, observed⟩ := (exists_batch (ix := ix) t).mpr valid
    simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc] at cap
    have le : prior + t.rows ≤ prior + t.rows + (xs.map Batch.rows).sum + x.rows := by omega
    have budget : Budget limits ix (prior + t.rows) :=
      ⟨le.trans cap.1, (Nat.mul_le_mul_left _ le).trans cap.2⟩
    have one := (visit_iff w (sub List.mem_cons_self) wire prior z).mpr ⟨budget, observed⟩
    have next := ih (i := i + 1) (fun _ h => sub (List.mem_cons_of_mem _ h)) good cap
    simp only [List.cons_append, readBlocks, one, Except.mapError, bind, Except.bind,
      observed.2.1, next, List.length_cons]
    rw [show i + 1 + bs.length = i + (bs.length + 1) by omega]

public theorem first_precision_error (w : IndexAt limits.ipc input ix) {earlier rest : List FileBlock}
    {xs : List Batch} (order : ix.blocks = earlier ++ b :: rest)
    (rs : List.Forall₂ (fun b x => Nonempty (BlockAt w b x)) earlier xs)
    (good : ∀ t ∈ xs, t.valid .checked)
    (r : BlockAt w b x) (cap : Budget limits ix ((xs.map Batch.rows).sum + x.rows))
    (obs : Observed .physical ix x y) (bad : x.firstFailure j) :
    read .checked limits input = .error (.record earlier.length (.precision j)) := by
  have sub : earlier ⊆ ix.blocks := by rw [order]; exact fun _ h => List.mem_append_left _ h
  have mem : b ∈ ix.blocks := by simp [order]
  have err := prefix_error (i := 0) (prior := 0) (rest := rest) w sub mem rs good r (by simpa using cap) obs bad
  simp [Mixed.File.read, index w, order, err, bind, Except.bind]

end Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.File
