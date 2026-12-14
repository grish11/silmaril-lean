module

public import Silmaril.Prelude.Blob.Window.Defs

public section
namespace Silmaril.Proofs.Blob.Window

open Silmaril.Blob

theorem fill (w : Window) (f : Fin w.span.length → UInt8) :
    w.Compatible (List.ofFn fun i => (w.lookup (w.span.start + i.val)).getD (f i)) := by
  refine ⟨List.length_ofFn, fun i hi b h => ?_⟩
  simp [hi, h]

theorem unique {w : Window} (covered : w.Covered) : Blob.IsAtom w := by
  constructor
  intro a b ha hb
  apply Erased.out_inj
  apply ByteArray.ext
  apply Array.ext'
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w.span.length
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (covered i hi)
    exact (ha.2 i hi v hv).trans (hb.2 i hi v hv).symm
  · rw [List.getElem?_eq_none (by rw [ha.1]; omega),
        List.getElem?_eq_none (by rw [hb.1]; omega)]

theorem covered {w : Window} (h : Blob.IsAtom w) : w.Covered := by
  intro i hi
  cases hole : w.lookup (w.span.start + i) with
  | some b => rfl
  | none =>
    let xs (b : UInt8) := List.ofFn fun j : Fin w.span.length =>
      (w.lookup (w.span.start + j.val)).getD b
    have mem (b : UInt8) : Blob.IsImage w (ofBytes (buffer (xs b))) := by
      change w.Compatible (ofBytes (buffer (xs b))).out.data.toList
      rw [Erased.out_mk]
      exact fill w (fun _ => b)
    have eq := Erased.mk_inj.mp (h.unique (mem 0) (mem 1))
    have diff := congrArg (fun a : ByteArray => a.data.toList[i]?) eq
    simp [xs, hi, hole] at diff

theorem readBoth {w : Window} {s : Span} {xs : List UInt8} (inh : Blob.HasImage w)
    (h : w.read? s = some xs) : Blob.ReadBoth (segment s) w (buffer xs) := by
  unfold Window.read? at h
  split at h
  next fit =>
    obtain ⟨len, get⟩ := (PageRead.readExact?_eq_some_iff _ _ _ _).mp h
    refine ⟨fun v hv => ⟨_, (segment_at _ _ _).mpr ?_, Blob.Bytes.spec _⟩, inh⟩
    change w.Compatible v.out.data.toList at hv
    have eq : ((v.out.data.toList.drop s.start).take s.length) = xs := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < s.length
      · rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
        have bound : s.start + i < w.span.length := by unfold Span.Fits Span.stop at fit; omega
        have entry := get i hi
        change w.lookup (w.span.start + s.start + i) = xs[i]? at entry
        rw [Nat.add_assoc, List.getElem?_eq_getElem (by omega)] at entry
        rw [List.getElem?_eq_getElem (l := xs) (by omega)]
        exact hv.2 _ bound _ entry
      · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
            List.getElem?_eq_none (by omega)]
    change segment? s (buffer v.out.data.toList) = some (ofBytes (buffer xs)).out
    rw [segment?_buffer, hv.1, ite_eq_left fit, eq]
    simp [ofBytes]
  next => cases h

end Silmaril.Proofs.Blob.Window
