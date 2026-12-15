module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Bytes
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Text
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Readback
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Read
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Bounds
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Metadata
import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms
import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open Binary MultiFnFrame
open GuardedLoops.Wire (NamesFit names)

theorem writeBoth {p} (g : Scoped 1 p) (hc : CanWrite p) :
    GuardedLoops.Exits.Encoded p { payload := payload p } (stripped p) ∧
      ∀ nm x ts, Printed [nm] GuardedLoops.Slots.start x p ts → NamesFit (resolved p nm x ts) →
        GuardedLoops.Exits.Encoded p (resolved p nm x ts) (withNames p (resolved p nm x ts)) := by
  have hf := limits g hc
  have sh := frameShell p
  have fit := frameFits g hc
  have proj := projection p hf
  have hint := CoreGrammar.Frag.hintFree (inFrag p)
  have data := CoreGrammar.Frag.dataIdxs (inFrag p) (bodyProjects p hf)
  obtain ⟨he, hg⟩ := expressionLaw p hf
  constructor
  · apply certify hf (.inl rfl)
    · apply moduleBytes_shell sh (.cons he .nil) _ fit
      simpa [payload] using hint
    · unfold stripped
      rw [List.toList_toArray]
      apply shell_encodes sh fit proj (.cons hg .nil)
      simpa [core] using data
  intro nm x ts ht hn
  have bound : (names (resolved p nm x ts)).length + 5 < 2 ^ 32 := by simpa only [NamesFit, Nat.add_comm] using hn
  have hb := emits_nameBody (labels := true) rfl (namesOk ht hn)
  apply certify hf (.inr ⟨nm, x, ts, ht, rfl⟩)
  · apply outputBytes_named_shell sh (.cons he .nil) _ fit (emits_nameSection hb bound)
    simpa [payload] using hint
  · unfold withNames
    rw [List.toList_toArray]
    apply named_encodes sh fit proj (.cons hg .nil) _ bound
    simpa [core] using data

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
