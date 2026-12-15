module

public import Silmaril.Machine.Memory.Blob.Defs

public section
namespace Silmaril.Machine.Memory

variable {s : Span} {m : Memory} {b : Blob}

theorem Observation.length {o : Observation} (h : Blob.IsImage o b) :
    Blob.length b = o.span.length := by
  obtain ⟨v, _, rfl⟩ := h
  exact Blob.Sized.size_eq (Canon.image v).mem

theorem Extension.observe_iff (e : Extension) (s : Span) (v : PackedNat (8 * s.length)) :
    Blob.IsImage (e.observe s) (Blob.toBlob v) ↔ e.Agrees s v :=
  ⟨fun ⟨u, h, eq⟩ => (PackedNat.toListLE_injective (by omega)
    (congrArg (fun a : ByteArray => a.data.toList) (Blob.ofBytes_inj.mp eq))).symm ▸ h,
   fun h => ⟨v, h, rfl⟩⟩

theorem Nondet.observe_iff (m : Nondet) (s : Span) (v : PackedNat (8 * s.length)) :
    Blob.IsImage (m.toExtension.observe s) (Blob.toBlob v) ↔
      ∀ i < s.length, v.getByte i ∈ m.point (s.start + i) := by
  rw [Extension.observe_iff, m.coherent, Cellwise.PackedSlice.agrees_iff]

theorem observe_iff (m : Memory) (s : Span) (b : Blob) :
    Blob.IsImage (m.toExtension.observe s) b ↔ (m.readPacked? s).map Blob.toBlob = some b := by
  change (∃ v, m.toExtension.Agrees s v ∧ b = Blob.toBlob v) ↔ _
  simp only [Option.map_eq_some_iff, readPacked?_eq_some_iff, eq_comm (a := b)]

theorem canonImage_of_read {xs : List UInt8} (h : m.readBytes? s.start s.length = some xs) :
    Blob.CanonImage (m.blobWindow s) (Blob.ofBytes (Blob.buffer xs)) :=
  Blob.Window.canonImage_of_exact ((readBytes?_eq_some_iff _ _ _ _).mp h).1
    ((readBytes?_eq_some_iff _ _ _ _).mp h).2

theorem canonImage_of_agrees {v : PackedNat (8 * s.length)} (h : m.toExtension.Agrees s v) :
    Blob.CanonImage (m.blobWindow s) (Blob.toBlob v) :=
  Blob.Window.canonImage_of_exact (by simp [blobWindow, Blob.Window.ofSource])
    (fun i (hi : i < s.length) =>
      ((agrees_iff _ _ _).mp h i hi).trans (v.getElem?_toListLE (by omega)).symm)

/-- Any strict read determines the sole completion. -/
theorem canonImage_of_observe (h : Blob.IsImage (m.toExtension.observe s) b) :
    Blob.CanonImage (m.blobWindow s) b := by
  obtain ⟨v, hv, rfl⟩ := h
  exact canonImage_of_agrees hv

/-- Preservation of packed reads on all subspans refines the completion relation. -/
theorem blobWindow_refine {after : Memory}
    (keep : ∀ t : Span, t.Within s → ∀ v, m.readPacked? t = some v → after.readPacked? t = some v)
    (h : Blob.IsImage (after.blobWindow s) b) : Blob.IsImage (m.blobWindow s) b :=
  Blob.Window.refine (readPacked?_subset_iff.mp keep) h

end Silmaril.Machine.Memory
