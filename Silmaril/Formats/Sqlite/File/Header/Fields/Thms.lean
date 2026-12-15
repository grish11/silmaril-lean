module

public import Silmaril.Prelude.OffsetSet.Thms
public import Silmaril.Formats.Sqlite.File.Header.Fields.Defs
public import Silmaril.Formats.Sqlite.File.Header.Raw.Thms

@[expose] public section
namespace Silmaril.Formats.Sqlite.File.Header.Raw

namespace Field

@[simp] theorem mem_all (f : Field) : f ∈ all := by cases f <;> decide

theorem nodup_all : all.Nodup := by decide +kernel

theorem mem_rows (p : Span) : p ∈ rows ↔ ∃ f : Field, f.span = p := by
  simp [rows]

/-- Each row reads the corresponding wire value on any observed header. -/
theorem readBE? {V : Type _} [View.Ops V] {v : V} {h : Raw} (seen : Observed v h)
    (f : Field) : View.readBE? v f.span.start f.span.length = some (h.value f) :=
  seen.readBE? f

theorem positive : OffsetSet.Positive rows :=
  ⟨show ∀ s ∈ rows, 0 < s.length by decide +kernel⟩

theorem sorted : rows.Pairwise OffsetSet.lt := by decide +kernel

theorem check : OffsetSet.checkPartition rows 0 100 = true := by decide +kernel

theorem partition : OffsetSet.Partition rows 0 100 := OffsetSet.partition_of_check check

theorem rows_fit : OffsetSet.Fits rows 0 100 := OffsetSet.fits_of_check check

theorem span_injective : Function.Injective span :=
  fun f g => List.inj_on_of_nodup_map (OffsetSet.Sorted.nodup ⟨rows, sorted⟩)
    (mem_all f) (mem_all g)

theorem owner (i : Nat) (hi : i < 100) : ∃! f : Field, i ∈ OffsetSet.bytes f.span := by
  obtain ⟨s, hs, hit⟩ := partition.covers ⟨Nat.zero_le i, hi⟩
  obtain ⟨f, rfl⟩ := (mem_rows s).1 hs
  exact ⟨f, hit, fun g hg => span_injective
    (partition.disjoint.unique ((mem_rows _).2 ⟨g, rfl⟩) hs hg hit)⟩

theorem not_coversByOne : ¬ OffsetSet.CoversByOne rows 0 100 := by
  rintro ⟨_, s, hs, covers⟩
  have short : ∀ t ∈ rows, ¬ (t.start ≤ 0 ∧ 99 < t.stop) := by decide +kernel
  exact short s hs ⟨(covers (a := 0) (by simp)).1, (covers (a := 99) (by simp)).2⟩

end Field

def fieldLayout : OffsetSet.SortedDisjoint :=
  ⟨⟨Field.rows, Field.sorted⟩, Field.partition.disjoint.congr rfl⟩

instance : OffsetSet.HasDisjointOffsets Raw :=
  OffsetSet.HasDisjointOffsets.ofFn fun _ => fieldLayout

instance fieldPartition (h : Raw) : OffsetSet.Partition h 0 100 :=
  OffsetSet.partition_of_sorted_check Field.check

instance fieldFits (h : Raw) : OffsetSet.Fits h 0 100 :=
  OffsetSet.fits_of_sorted_check Field.check

instance : OffsetSet.HasDisjointOffsets Validated :=
  OffsetSet.HasDisjointOffsets.ofFn fun h => OffsetSet.toDisjoint h.raw

instance Validated.fieldPartition (h : Validated) : OffsetSet.Partition h 0 100 :=
  OffsetSet.partition_of_sorted_check Field.check

instance Validated.fieldFits (h : Validated) : OffsetSet.Fits h 0 100 :=
  OffsetSet.fits_of_sorted_check Field.check

end Silmaril.Formats.Sqlite.File.Header.Raw
