module

public import Silmaril.Prelude.Blob.Window.Defs
import Silmaril.Proofs.Prelude.Blob.Window.Basic

@[expose] public section
namespace Silmaril.Blob.Window

theorem isImage_buffer (w : Window) (xs : List UInt8) :
    IsImage w (ofBytes (buffer xs)) ↔ w.Compatible xs := by
  change w.Compatible (ofBytes (buffer xs)).out.data.toList ↔ _
  simp [ofBytes, buffer]

/-- Every independent assignment of hole bytes is admitted. -/
theorem fill (w : Window) (f : Fin w.span.length → UInt8) :
    IsImage w (ofBytes (buffer (List.ofFn fun i => (w.lookup (w.span.start + i.val)).getD (f i)))) :=
  (isImage_buffer _ _).mpr (Proofs.Blob.Window.fill w f)

instance : DynSized Window where
  byteLength w := w.span.length
  inhabitedImage w := ⟨⟨_, fill w (fun _ => 0)⟩⟩
  size_eq h := h.1

theorem canonical {w : Window} (h : w.Covered) : IsCanon w :=
  { toHasImage := DynSized.inhabitedImage w, toIsAtom := Proofs.Blob.Window.unique h }

theorem canonical_iff (w : Window) : IsCanon w ↔ w.Covered :=
  ⟨fun h => Proofs.Blob.Window.covered h.toIsAtom, canonical⟩

theorem canonImage_of_exact {w : Window} {xs : List UInt8}
    (len : xs.length = w.span.length)
    (get : ∀ i < w.span.length, w.lookup (w.span.start + i) = xs[i]?) :
    CanonImage w (ofBytes (buffer xs)) := by
  have covered : w.Covered := fun i hi => by simp [get i hi, len, hi]
  exact (canonical covered).toIsAtom.canonImage ((isImage_buffer _ _).mpr
    ⟨len, fun i hi _ h => (get i hi).symm.trans h⟩)

theorem ofFn_image {n : Nat} (f : Fin n → UInt8) :
    CanonImage (ofFn f) (ofBytes (buffer (List.ofFn f))) :=
  canonImage_of_exact List.length_ofFn (fun i (hi : i < n) => by simp [ofFn, hi])

theorem whole_kbytes (t : KBytes) (ht : t.wf = true) :
    CanonImage (whole t) (toBlob t) :=
  canonImage_of_exact (t.length_toList ht) (fun i _ => by
    change t.get? (0 + i) = t.toList[i]?
    rw [Nat.zero_add, t.get?_eq ht])

/-- Adding observations can only shrink the image at a fixed extent. -/
theorem refine {s : Span} {before after : Nat → Option UInt8}
    (keep : ∀ i < s.length, ∀ b, before (s.start + i) = some b → after (s.start + i) = some b)
    {v : Blob} (h : IsImage (Window.mk s after) v) : IsImage (Window.mk s before) v :=
  ⟨h.1, fun i hi b hb => h.2 i hi b (keep i hi b hb)⟩

theorem read?_isSome (w : Window) (s : Span) :
    (w.read? s).isSome ↔ s.Fits w.span.length ∧
      ∀ i < s.length, (w.lookup (w.span.start + s.start + i)).isSome := by
  unfold read?
  split <;> simp_all [PageRead.readExact?_isSome_iff, PageRead.ByteSource.byte?]

/-- A successful local read has the same result for every completion. -/
theorem readBoth {w : Window} {s : Span} {xs : List UInt8}
    (h : w.read? s = some xs) : ReadBoth (segment s) w (buffer xs) :=
  Proofs.Blob.Window.readBoth (DynSized.inhabitedImage w) h

/-- Transfer the local read to a carrier without evaluating its byte provider. -/
theorem readBoth_of_canonImage {S : Type _} [Image S] [BlobLike S] {a : S}
    {w : Window} {s : Span} {xs : List UInt8}
    (same : CanonImage w (toBlob a)) (h : w.read? s = some xs) :
    ReadBoth (segment s) a (buffer xs) :=
  ⟨fun v hv => (readBoth h).1 v ((same.iff_eq _).mpr ((Silmaril.Canon.image a).only hv)),
    (Silmaril.Canon.image a).isCanon.toHasImage⟩

end Silmaril.Blob.Window
