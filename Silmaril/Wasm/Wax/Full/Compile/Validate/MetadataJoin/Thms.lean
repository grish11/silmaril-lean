module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Metadata.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms

public section

/-! # Accepted metadata against the decoder's hint join

This composes T5's metadata check with the decoder's readback interface (#7927,
`Binary.Decode.Readback`). It is kept in its own module, so the validator does not import
the decoder.

If `checkMetadata` accepts an output, consider any entry whose hints are sorted by ordinal,
which is the order `Target.detachHints` produces and the order `Norm.code` (the decoder's
normal form of writer metadata) has. For such an entry, attaching and then detaching gives
back exactly the body and the hint list. The proof uses `checkMetadata_lossless` (T5) and
`detach_attach`/`detachHints_hintFree` (decoder), without duplicating either.

The remaining step is the byte-offset ↔ ordinal composition with `decodeModule`. It waits
for the decoder's module-level readback theorem, which is in progress upstream.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target Binary.Decode

theorem checkMetadata_exact {o : Output} (h : checkMetadata o = .ok ()) :
    ∀ e ∈ o.metadata.code, HintsSorted e.2.hints → ∃ c, o.payload.code[e.1]? = some c ∧
      ∃ b, attachHints e.2.hints c.body = .ok b ∧ detachHints b = (c.body, e.2.hints) := by
  intro e he hs
  obtain ⟨c, hc, b, hb, hd, -⟩ := checkMetadata_lossless h e he
  have hfree : HintFree.list c.body = true := hd ▸ detachHints_hintFree b
  exact ⟨c, hc, b, hb, detach_attach hs hfree hb⟩

end Silmaril.Wasm.Wax.Full.Validate
