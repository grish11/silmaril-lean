module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Compose.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms

public section

/-! # Decode-then-check on the writer's own bytes

This composes T5's `decodeCheck` with the decoder lane's module readback,
`Binary.Decode.decodeModule_outputBytes` (#7955). No readback is re-proved here.

For an output that has no metadata, writes every import alone, and whose payload
satisfies `Fits.module`, the following holds of the writer's bytes. They decode, and
`decodeCheck` validates exactly the original payload with its type names erased
(`Norm.recType`). The decoded metadata is empty.

Two things are not covered:

* **Outputs with metadata.** The decoder's module theorem does not cover them yet. Their
  hint part is `Task.metadataReadback` (`Validate/MetadataJoin`).
* **Name independence.** The theorem does not state that erasing type names leaves the
  verdict unchanged. That holds by construction (`canonTable` keys and every lookup drop
  names) but is not proved. `ComposeReadbackTests` checks it on the writer's golden
  module.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target Binary.Decode

theorem decodeCheck_outputBytes (o : Output) (hf : Fits.module o.payload)
    (hmd : o.metadata = {}) (hg : o.encoding.importGroups = []) {b : ByteArray}
    (hb : Binary.outputBytes o = .ok b) (cd : Bool) :
    ∃ r, decodeCheck b cd = .ok r ∧
      r.validity = checkModule { o.payload with types := o.payload.types.map Norm.recType } cd ∧
      r.decoded.output.metadata = {} := by
  obtain ⟨d, hd, hp, hm, -⟩ := decodeModule_outputBytes o hf hmd hg hb
  refine ⟨⟨d, checkModule d.output.payload cd, checkMetadata d.output⟩, ?_, by rw [hp], hm⟩
  simp [decodeCheck, hd, bind, Except.bind, pure, Except.pure]

end Silmaril.Wasm.Wax.Full.Validate
