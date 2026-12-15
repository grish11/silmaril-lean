module

public import Silmaril.Prelude.StructLayout.Projection.Thms
import Silmaril.Proofs.Prelude.StructLayout.Builder
import Silmaril.Proofs.Prelude.StructLayout.Partition

namespace Silmaril.Proofs.Prelude.StructLayout

open Silmaril.StructLayout

variable {S T : Type} {m : Mode} {L : Schema S m} {get : S → T}

public theorem image_iff [Blob.Image T] [Representative T] (g : Getter L get) (s : S) (a : Blob) :
    Blob.IsImage (get s) a ↔ ∃ b, L.Valid s b ∧ Blob.segment (g.span s) b a := by
  constructor
  · intro h
    let data := fun i => if i = g.index then a.out else (L.field i).encode s
    have hd : ∀ i, (L.field i).Valid s (Blob.ofBytes (data i)) := by
      intro i
      unfold data
      split
      · subst i
        rw [Blob.ofBytes_out]
        exact (g.valid_iff s a).mpr h
      · exact (L.field i).encode_valid s
    obtain ⟨valid, cut, _⟩ := L.assemble_spec s data (fun g => Blob.zeros g.length) hd
      (fun _ _ => (Blob.length_ofBytes _).symm.trans (Blob.length_zero _))
    refine ⟨_, valid, ?_⟩
    simpa [Blob.segment, Getter.span, Schema.span, data] using cut _ _ (L.row_mem _ g.index)
  · rintro ⟨b, h, ha⟩
    obtain ⟨v, atV, hv⟩ := g.project h
    exact atV.2 a ha ▸ hv

private theorem extract_of_cut {b a : ByteArray} {u : Span} (h : Blob.segment? u b = some a) :
    b.extract u.start u.stop = a := by
  unfold Blob.segment? at h
  split at h <;> cases h
  rfl

variable (L) {s : S} {b : ByteArray}

private theorem repad_assemble (pad : Span → ByteArray) :
    L.repad s b pad = L.assemble s (fun i => b.extract (L.span s i).start (L.span s i).stop) pad := by
  apply congrArg Blob.concatBytes
  apply List.map_congr_left
  rintro (⟨i, r⟩ | g) he
  · rw [(L.row_iff _ i r).mp ((inl _ _ _).mp he)]
    rfl
  · rfl

public theorem repad_spec (h : L.Valid s (Blob.ofBytes b)) (pad : Span → ByteArray)
    (hp : ∀ g ∈ (L.planFor s).padding L.tailPad, (pad g).size = g.length) :
    let c := L.repad s b pad
    L.Valid s (Blob.ofBytes c) ∧
      (∀ i, Blob.segment? (L.span s i) c = Blob.segment? (L.span s i) b) ∧
      (∀ g ∈ (L.planFor s).padding L.tailPad, Blob.segment? g c = some (pad g)) := by
  rw [repad_assemble]
  let data := fun i => b.extract (L.span s i).start (L.span s i).stop
  have orig : ∀ i, Blob.segment? (L.span s i) b = some (data i) ∧
      (L.field i).Valid s (Blob.ofBytes (data i)) := by
    intro i
    obtain ⟨a, cut, ha⟩ := h.2 i _ (L.row_mem _ i)
    have hc : Blob.segment? (L.span s i) b = some a.out := by
      simpa only [Blob.segment, Blob.out_ofBytes, Schema.span] using cut
    rw [show data i = a.out from extract_of_cut hc, Blob.ofBytes_out]
    exact ⟨hc, ha⟩
  obtain ⟨valid, cut, gaps⟩ := L.assemble_spec s data pad (fun i => (orig i).2) hp
  exact ⟨valid, fun i => (cut i _ (L.row_mem _ i)).trans (orig i).1.symm, gaps⟩

public theorem repad_self (h : b.size = L.byteLength s) :
    L.repad s b (fun g => b.extract g.start g.stop) = b := by
  unfold Schema.repad
  refine (congrArg Blob.concatBytes (List.map_congr_left ?_)).trans
    (reconstruct (L.planFor s) L.tailPad b h)
  rintro (⟨_, _⟩ | _) _ <;> rfl

public theorem eq_encode (h : b.size = L.byteLength s)
    (hd : ∀ i, Blob.segment? (L.span s i) b = some ((L.field i).encode s))
    (hp : ∀ g ∈ (L.planFor s).padding L.tailPad, Blob.segment? g b = some (Blob.zeros g.length)) :
    b = L.encode s := by
  rw [← repad_self L h, repad_assemble]
  unfold Schema.encode Schema.assemble
  apply congrArg Blob.concatBytes
  apply List.map_congr_left
  rintro (⟨i, r⟩ | g) he
  · exact extract_of_cut (hd i)
  · exact extract_of_cut (hp g ((inr _ _ _).mp he))

public theorem unique_image {a : Blob} (h : L.Valid s a)
    (hd : ∀ i v, (L.field i).Valid s v → v = Blob.ofBytes ((L.field i).encode s))
    (hp : (L.planFor s).padding L.tailPad = []) : a = Blob.ofBytes (L.encode s) := by
  apply Blob.out_inj
  rw [Blob.out_ofBytes]
  refine eq_encode L h.1 ?_ (by simp [hp])
  intro i
  obtain ⟨v, cut, hv⟩ := h.2 i _ (L.row_mem _ i)
  rw [hd _ _ hv] at cut
  simpa only [Schema.span, Blob.segment, Blob.out_ofBytes] using cut

public theorem alternate (hp : (L.planFor s).padding L.tailPad ≠ []) :
    ∃ c : ByteArray, L.Valid s (Blob.ofBytes c) ∧ c ≠ L.encode s := by
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ hp
  have pos := (OffsetSet.Placement.padding_positive (L.planFor s).fields L.tailPad).pos g
    ((OffsetSet.mem_offsets_list _ _).mpr hg)
  let pad := fun u : Span => (⟨Array.replicate u.length 1⟩ : ByteArray)
  obtain ⟨valid, _, gaps⟩ := repad_spec L (L.encode_valid s) pad
    (fun _ _ => by simp [pad, ByteArray.size])
  refine ⟨_, valid, fun eq => ?_⟩
  have cut := gaps g hg
  rw [eq, (L.encode_spec s).2.2 g hg] at cut
  have first := congrArg (fun a : ByteArray => a.data[0]?) (Option.some.inj cut)
  simp [Blob.zeros, pad, pos] at first

public theorem unique_fields (h : ∀ b, L.Valid s b → b = Blob.ofBytes (L.encode s))
    (i : L.Index) (a : Blob) (ha : (L.field i).Valid s a) :
    a = Blob.ofBytes ((L.field i).encode s) := by
  let _ := (L.field i).image
  let _ := (L.field i).repr
  obtain ⟨b, hb, cut⟩ := (image_iff (L.getter i) s a).mp ha
  rw [h b hb, Blob.segment, Blob.out_ofBytes] at cut
  have hp := (L.getter i).encode_segment s
  apply Blob.out_inj
  rw [Blob.out_ofBytes]
  exact Option.some.inj (cut.symm.trans hp)

public theorem no_padding (h : ∀ b, L.Valid s b → b = Blob.ofBytes (L.encode s)) :
    (L.planFor s).padding L.tailPad = [] := by
  by_contra hp
  obtain ⟨c, hc, ne⟩ := alternate L hp
  exact ne (Blob.ofBytes_inj.mp (h _ hc))

end Silmaril.Proofs.Prelude.StructLayout
