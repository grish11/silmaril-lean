module

import Silmaril.Semantics.Page.Blob.Thms

namespace Silmaril.Semantics.Page

private abbrev PairPage := Fin 2 → UInt8

private def table : MapMemory Nat PairPage
  | 1 => .defined (fun _ => 7)
  | 3 => .defined (fun _ => 9)
  | _ => .absent

-- Cut into a mapped page at address 3. Include an interior hole and a trailing gap.
private def window := table.blobWindow ⟨3, 6⟩
private def pattern (x : UInt8) := Blob.ofBytes (Blob.buffer [7, x, x, 9, 9, x])

private theorem compatible (x : UInt8) : Blob.IsImage window (pattern x) :=
  Blob.Window.fill window (fun _ => x)

example : Blob.IsImage window (pattern 0) ∧ Blob.IsImage window (pattern 42) ∧
    pattern 0 ≠ pattern 42 :=
  ⟨compatible 0, compatible 42, fun h => by
    have := congrArg (fun a : ByteArray => a.data.toList[1]?) (Blob.ofBytes_inj.mp h)
    contradiction⟩

example : ¬ Blob.IsImage window (Blob.ofBytes (Blob.buffer [7, 0, 0, 9, 8, 0])) := by
  intro h
  have := ((Blob.Window.isImage_buffer _ _).mp h).2 4 (by decide) 9 rfl
  contradiction

example : ¬ Blob.IsImage window (Blob.ofBytes (Blob.buffer [7, 0, 0, 9, 9])) := by
  intro h
  have := ((Blob.Window.isImage_buffer _ _).mp h).1
  contradiction

example : window.read? ⟨0, 2⟩ = none := by decide +kernel
example : window.read? ⟨6, 0⟩ = some [] := by decide +kernel
example : window.read? ⟨7, 0⟩ = none := by decide +kernel
example : window.read? ⟨5, 2⟩ = none := by decide +kernel
example : Blob.ReadBoth (Blob.segment ⟨3, 2⟩) window (Blob.buffer [9, 9]) :=
  Blob.Window.readBoth (by decide +kernel)

private def extended := override table 2 (.defined (fun _ => 42))

example {b : Blob} (h : Blob.IsImage (MapMemory.blobWindow extended ⟨3, 6⟩) b) :
    Blob.IsImage window b := by
  apply (mapStore Nat PairPage).refine (h := h)
  intro k p hp
  by_cases hk : k = 2
  · subst k; cases hp
  · simpa [mapStore, extended, override, hk] using hp

example (a : Array 3 PairPage) : Blob.CanonImage a.embed (Blob.toBlob a) := a.embed_canonImage
example (a : UndefArray 3 PairPage) : Blob.HasLen a 6 := inferInstance

example : True := by
  fail_if_success have : BlobLike (UndefArray 3 PairPage) := inferInstance
  fail_if_success have : BlobLike Blob.Window := inferInstance
  trivial

end Silmaril.Semantics.Page
