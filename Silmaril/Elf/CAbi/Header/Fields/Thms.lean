module

public import Silmaril.Prelude.OffsetSet.Thms
public import Silmaril.Elf.CAbi.Header.Fields.Defs

@[expose] public section
namespace Silmaril.Elf.CAbi.Header

namespace Field

@[simp] theorem mem_all (f : Field) : f ∈ all := by cases f <;> decide

theorem nodup_all : all.Nodup := by decide +kernel

theorem mem_rows32 (p : Span) : p ∈ rows32 ↔ ∃ f : Field, f.span32 = p := by
  simp [rows32]

theorem mem_rows64 (p : Span) : p ∈ rows64 ↔ ∃ f : Field, f.span64 = p := by
  simp [rows64]

/-- All identification bytes form a single field in both classes. -/
theorem ident (i : EIdent) :
    span32 .e_ident = ⟨0, i.toList.length⟩ ∧ span64 .e_ident = ⟨0, EI_NIDENT⟩ :=
  ⟨rfl, rfl⟩

/-- Each observation by the ELF64 decoder lies in its named main field. -/
theorem slice_within (f : Formats.ELF.HeaderSlice.Field) :
    (Span.mk f.slice.1 f.slice.2).Within (ofSlice f).span64 := by
  cases f <;> decide

/-- Outside the identification array the reader consumes the entire field. -/
theorem slice_eq (f : Formats.ELF.HeaderSlice.Field) (h : ofSlice f ≠ .e_ident) :
    Span.mk f.slice.1 f.slice.2 = (ofSlice f).span64 := by
  cases f <;> first | rfl | exact (h rfl).elim

theorem positive32 : OffsetSet.Positive rows32 :=
  ⟨show ∀ s ∈ rows32, 0 < s.length by decide +kernel⟩

theorem sorted32 : rows32.Pairwise OffsetSet.lt := by decide +kernel

theorem check32 : OffsetSet.checkPartition rows32 0 52 = true := by decide +kernel

theorem partition32 : OffsetSet.Partition rows32 0 52 := OffsetSet.partition_of_check check32

theorem rows32_fit : OffsetSet.Fits rows32 0 52 := OffsetSet.fits_of_check check32

theorem span32_injective : Function.Injective span32 :=
  fun f g => List.inj_on_of_nodup_map (OffsetSet.Sorted.nodup ⟨rows32, sorted32⟩)
    (mem_all f) (mem_all g)

theorem owner32 (i : Nat) (hi : i < 52) : ∃! f : Field, i ∈ OffsetSet.bytes f.span32 := by
  obtain ⟨s, hs, hit⟩ := partition32.covers ⟨Nat.zero_le i, hi⟩
  obtain ⟨f, rfl⟩ := (mem_rows32 s).1 hs
  exact ⟨f, hit, fun g hg => span32_injective
    (partition32.disjoint.unique ((mem_rows32 _).2 ⟨g, rfl⟩) hs hg hit)⟩

theorem not_coversByOne32 : ¬ OffsetSet.CoversByOne rows32 0 52 := by
  rintro ⟨_, s, hs, covers⟩
  have short : ∀ t ∈ rows32, ¬ (t.start ≤ 0 ∧ 51 < t.stop) := by decide +kernel
  exact short s hs ⟨(covers (a := 0) (by simp)).1, (covers (a := 51) (by simp)).2⟩

theorem positive64 : OffsetSet.Positive rows64 :=
  ⟨show ∀ s ∈ rows64, 0 < s.length by decide +kernel⟩

theorem sorted64 : rows64.Pairwise OffsetSet.lt := by decide +kernel

theorem check64 : OffsetSet.checkPartition rows64 0 64 = true := by decide +kernel

theorem partition64 : OffsetSet.Partition rows64 0 64 := OffsetSet.partition_of_check check64

theorem rows64_fit : OffsetSet.Fits rows64 0 64 := OffsetSet.fits_of_check check64

theorem span64_injective : Function.Injective span64 :=
  fun f g => List.inj_on_of_nodup_map (OffsetSet.Sorted.nodup ⟨rows64, sorted64⟩)
    (mem_all f) (mem_all g)

theorem owner64 (i : Nat) (hi : i < 64) : ∃! f : Field, i ∈ OffsetSet.bytes f.span64 := by
  obtain ⟨s, hs, hit⟩ := partition64.covers ⟨Nat.zero_le i, hi⟩
  obtain ⟨f, rfl⟩ := (mem_rows64 s).1 hs
  exact ⟨f, hit, fun g hg => span64_injective
    (partition64.disjoint.unique ((mem_rows64 _).2 ⟨g, rfl⟩) hs hg hit)⟩

theorem not_coversByOne64 : ¬ OffsetSet.CoversByOne rows64 0 64 := by
  rintro ⟨_, s, hs, covers⟩
  have short : ∀ t ∈ rows64, ¬ (t.start ≤ 0 ∧ 63 < t.stop) := by decide +kernel
  exact short s hs ⟨(covers (a := 0) (by simp)).1, (covers (a := 63) (by simp)).2⟩

end Field

instance : Unique Elf32Layout := ⟨⟨{}⟩, fun _ => rfl⟩

def fieldLayout32 : OffsetSet.SortedDisjoint :=
  ⟨⟨Field.rows32, Field.sorted32⟩, Field.partition32.disjoint.congr rfl⟩

instance : OffsetSet.HasDisjointOffsets Elf32Layout :=
  OffsetSet.HasDisjointOffsets.ofFn fun _ => fieldLayout32

instance fieldPartition32 (h : Elf32Layout) : OffsetSet.Partition h 0 52 :=
  OffsetSet.partition_of_sorted_check Field.check32

instance fieldFits32 (h : Elf32Layout) : OffsetSet.Fits h 0 52 :=
  OffsetSet.fits_of_sorted_check Field.check32

def fieldLayout64 : OffsetSet.SortedDisjoint :=
  ⟨⟨Field.rows64, Field.sorted64⟩, Field.partition64.disjoint.congr rfl⟩

instance : OffsetSet.HasDisjointOffsets Elf64_Ehdr :=
  OffsetSet.HasDisjointOffsets.ofFn fun _ => fieldLayout64

instance fieldPartition64 (h : Elf64_Ehdr) : OffsetSet.Partition h 0 64 :=
  OffsetSet.partition_of_sorted_check Field.check64

instance fieldFits64 (h : Elf64_Ehdr) : OffsetSet.Fits h 0 64 :=
  OffsetSet.fits_of_sorted_check Field.check64

end Silmaril.Elf.CAbi.Header
