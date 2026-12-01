module

public import Silmaril.Prelude.Bytes.Literal.Defs
import Silmaril.Prelude.Span.Thms
import Silmaril.Prelude.Span.KBytes.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.Bytes.Literal

open Silmaril.KBytes

theorem window_of_slice {source : Literal} {start stop size : Nat} {result : KBytes}
    (size_eq : source.bytes.len = size) (ordered : start ≤ stop)
    (fits : start + (stop - start) ≤ size)
    (slice_eq : source.bytes.slice start (stop - start) = result) :
    source.window? start stop = some result := by
  have bounded : start + (stop - start) ≤ source.bytes.len := size_eq.symm ▸ fits
  let span : Span.Absolute := ⟨start, stop - start⟩
  have sliced : source.bytes.sliceSpan? span = some result :=
    sliceSpan?_eq_some_iff.mpr ⟨bounded, slice_eq.symm⟩
  simpa [Literal.window?, Span.Absolute.ofBounds, ordered, span] using sliced

theorem window_spec {source : Literal} {start stop : Nat} {result : KBytes}
    (h : source.window? start stop = some result) :
    start ≤ stop ∧ stop ≤ source.bytes.len ∧ result.wf = true ∧
      result.len = stop - start ∧ result.toList = (source.bytes.toList.drop start).take (stop - start) := by
  by_cases ordered : start ≤ stop
  · let span : Span.Absolute := ⟨start, stop - start⟩
    have sliced : source.bytes.sliceSpan? span = some result := by
      simpa [Literal.window?, Span.Absolute.ofBounds, ordered, span] using h
    have fits := (sliceSpan?_eq_some_iff.mp sliced).1
    change start + (stop - start) ≤ source.bytes.len at fits
    exact ⟨ordered, by omega, sliceSpan?_spec source.wf sliced⟩
  · simp [Literal.window?, Span.Absolute.ofBounds, ordered] at h

end Silmaril.Proofs.Prelude.Bytes.Literal
