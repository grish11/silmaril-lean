module

public import Silmaril.Formats.Feather.V2.Recursive.File.Traversal.Defs
import Silmaril.Proofs.Formats.Feather.V2.Recursive.File.Traversal.Admission
import Silmaril.Formats.Feather.V2.Recursive.File.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.File.Traversal

open Silmaril.Formats
open Arrow (FileBlock)
open Arrow.RecursiveSchema (Schema)
open Arrow.RecursiveSchema.Batch (Limits)
open Feather.V2.Recursive.Position (IndexAt RecordAt)
open Feather.V2.Recursive.File
open Feather.V2.Recursive.File.Traversal

variable {limits : Limits} {cap : Counts} {schema : Schema} {input : KBytes}
  {b : FileBlock} {bs : List FileBlock} {xs : List Selected}

public theorem cut_lengths (h : Ordered limits schema input bs xs) :
    (total xs).records = bs.length ∧ cuts xs = xs.map (fun x => x.observation.rows.length) := by
  induction h with
  | nil => simp [total, Counts.add, cuts]
  | cons one _ ih =>
    obtain ⟨_, _, _, _, _, count, _, len, _⟩ := record_facts one
    simp [total, Counts.add, cuts, count, len] at ih ⊢
    exact ih

public theorem indexed (ix : IndexAt limits.schema input schema bs)
    (h : Ordered limits schema input bs xs) (i : Nat) :
    readAt limits input i = .ok (xs[i]?.map fun x => (schema, x)) := by
  have len := h.length_eq
  by_cases inside : i < bs.length
  · have within : i < xs.length := by omega
    have one := h.get inside within
    simp only [List.get_eq_getElem] at one
    rw [lookup ix (List.getElem?_eq_getElem inside), bound_read one, List.getElem?_eq_getElem within]
    rfl
  · have absent : bs[i]? = none := List.getElem?_eq_none (by omega)
    rw [missing ix absent, List.getElem?_eq_none (by omega)]
    rfl

public theorem total_append (xs ys : List Selected) : total (xs ++ ys) = (total xs).add ys := by
  simp [total, Counts.add, cuts]

private theorem suffix_fit (h : Ordered limits schema input bs xs) {start footer : Nat} {tail : List FileBlock}
    (fit : Arrow.FileReader.BlocksFit footer start (bs ++ tail)) :
    Arrow.FileReader.BlocksFit footer (cursor start xs) tail := by
  induction h generalizing start with
  | nil => exact fit
  | cons one _ ih =>
    obtain ⟨_, _, next, _⟩ := one
    obtain ⟨_, _, _, _, _, _, fit⟩ := fit
    simpa [cursor, next] using ih fit

public theorem terminal (ix : IndexAt limits.schema input schema bs) (h : Ordered limits schema input bs xs) :
    cursor (16 + ix.size) xs + 8 = ix.span.start ∧
      Arrow.EnvelopeWire limits.schema.ipc input.toList (cursor (16 + ix.size) xs) .eos := by
  have e : cursor (16 + ix.size) xs + 8 = ix.span.start :=
    suffix_fit (tail := []) h (by simpa using ix.fits)
  exact ⟨e, by rw [show cursor (16 + ix.size) xs = ix.span.start - 8 by omega]; exact ix.marker⟩

public theorem index_error {e : Feather.V2.Recursive.File.Error} (bad : readIndex limits.schema input = .error e) :
    read limits cap input = .error (.index e) := by
  simp [Feather.V2.Recursive.File.Traversal.read, bad]

public theorem semantic_refusal {u : Counts} (room : u.records < cap.records)
    (w : RecordAt limits schema input b.offset) (bad : ¬ ∃ p, w.Physical p) :
    ∃ e, Refusal limits cap schema input u b (.source e) := by
  cases src : readBlock limits schema input b with
  | error e => exact ⟨e, .source room src⟩
  | ok x =>
    obtain ⟨_, _, _, p, phys, _⟩ := (block_iff w x).mp src
    exact (bad ⟨p, phys⟩).elim

private theorem refused {u : Counts} {why : Cause} (bad : Refusal limits cap schema input u b why) :
    step limits cap schema input u b = .error why := by
  cases bad with
  | records full => simp [step, full]
  | source room err => simp [step, Nat.not_le.mpr room, err]
  | rows room h over => simp [step, Nat.not_le.mpr room, bound_read h, over]
  | slots room h ok over => simp [step, Nat.not_le.mpr room, bound_read h, Nat.not_lt.mpr ok, over]

public theorem stopped {all tail : List FileBlock} {why : Cause} (ix : IndexAt limits.schema input schema all)
    (split : all = bs ++ b :: tail) (h : Ordered limits schema input bs xs) (fit : Fits cap (total xs))
    (bad : Refusal limits cap schema input (total xs) b why) :
    read limits cap input = .error (.stopped ⟨schema, xs, total xs⟩ b why) ∧
      (total xs).records = bs.length ∧ b.offset = cursor (16 + ix.size) xs := by
  have fits : Arrow.FileReader.BlocksFit ix.span.start (16 + ix.size) (bs ++ b :: tail) := by
    rw [← split]
    exact ix.fits
  refine ⟨?_, (cut_lengths h).1, (suffix_fit h fits).1⟩
  rw [resume ix split h fit, walk, refused bad]
  simp [State.result]

end Silmaril.Proofs.Formats.Feather.V2.Recursive.File.Traversal
