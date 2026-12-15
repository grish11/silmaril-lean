module

public import Silmaril.Prelude.CUnion.Rep.Frame

public section
namespace Silmaril.Proofs.Prelude.CUnion
open Silmaril.CUnion LayoutRep
universe u
variable {T : Type u} {l : Layout} (f : Frame T l)

private theorem zeros_size (n : Nat) : (Frame.zeros n).size = n := Array.size_replicate

theorem assemble_valid {x : T} {tag data : ByteArray}
    (ht : f.prefixModel.valid x tag) (hd : f.payloadModel.valid x data) :
    f.valid x (f.assemble tag data) := by
  have st : tag.size = f.header.size := f.prefixModel.size_eq ht
  have sd := f.payloadModel.size_eq hd
  have ord := f.ordered
  have fits := f.fits x
  have pref : (tag ++ Frame.zeros (f.start - tag.size)).size = f.start := by
    rw [ByteArray.size_append, zeros_size]
    omega
  unfold Frame.valid Frame.assemble
  refine ⟨?_, ?_, ?_⟩
  · rw [ByteArray.size_append, pref, ByteArray.size_append, zeros_size]
    omega
  · rw [ByteArray.append_assoc, ByteArray.extract_append_eq_left st.symm]
    exact ht
  · have e := ByteArray.extract_append_size_add'
      (b := data ++ Frame.zeros (l.size - (f.start + data.size)))
      (i := 0) (j := (f.active x).size) pref.symm
    simp only [Nat.add_zero] at e
    rw [e, ByteArray.extract_append_eq_left sd.symm]
    exact hd

private theorem slice_padding {g : T → Layout} (m : Model T g) (x : T) (start : Nat)
    {a b : ByteArray} (size : b.size = a.size)
    (valid : m.valid x (a.extract start (start + (g x).size)))
    (agree : ∀ i, start + i < a.size → m.meaningful x i = true →
      a.data[start + i]? = b.data[start + i]?) :
    m.valid x (b.extract start (start + (g x).size)) := by
  apply m.padding_irrel valid (by simp [ByteArray.size_extract, size])
  intro i hi hm
  have range := hi
  rw [ByteArray.size_extract] at range
  have range' : i < min (start + (g x).size) b.size - start := by rwa [size]
  rw [ByteArray.data_extract, ByteArray.data_extract,
    Array.getElem?_extract_of_lt range, Array.getElem?_extract_of_lt range']
  have ha : start + i < a.data.size := show start + i < a.size by omega
  have hb : start + i < b.data.size := show start + i < b.size by omega
  rw [← getElem?_pos a.data (start+i) ha, ← getElem?_pos b.data (start+i) hb]
  apply agree i ha
  simp [Model.meaningful, hm, show i < (g x).size by omega]

theorem frame_padding {x : T} {a b : ByteArray} (ha : f.valid x a) (size : b.size = a.size)
    (agree : Agree (f.mask x) a b) : f.valid x b := by
  refine ⟨size.trans ha.1, ?_, ?_⟩
  · have e := slice_padding f.prefixModel x 0 size (by simpa using ha.2.1) (by
      intro i hi hm
      apply agree _ hi
      simp [Frame.mask, hm])
    simpa using e
  · apply slice_padding f.payloadModel x f.start size ha.2.2
    intro i hi hm
    apply agree _ hi
    simp [Frame.mask, hm]

open OffsetSet.Placement in
theorem header_offset (outer : CLayout.Layout 2) (hs : outer.kind = .struct) :
    outer.offset 0 = 0 := by
  rcases outer with ⟨kind, fs, len⟩
  cases hs
  cases fs with
  | nil => contradiction
  | cons hd tl =>
    change alignUp 0 hd.align = 0
    have hp := hd.positive
    simp [alignUp, Nat.div_eq_of_lt (show hd.align - 1 < hd.align by omega)]

end Silmaril.Proofs.Prelude.CUnion
