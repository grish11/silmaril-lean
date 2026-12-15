module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Binary
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Frame
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Inverse
import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms
import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Wire
open Binary MultiFnFrame
open Silmaril.Wasm.Binary.Core (Encodes)

theorem plain {p : Plan} (hc : CodeFits p) :
    moduleBytes (target p) = .ok (bare p) ∧ Encodes (bare p).data.toList (moduleCore p) := by
  have hf := indices hc
  obtain ⟨he, hg⟩ := expressionLaw p hf
  constructor
  · apply moduleBytes_shell (shell p) _ _ (fits hc)
    · exact .cons he .nil
    · simpa [target] using CoreGrammar.Frag.hintFree (frag p)
  · unfold bare
    rw [List.toList_toArray]
    apply shell_encodes (shell p) (fits hc) (project p hf) (.cons hg .nil)
    simpa [moduleCore] using CoreGrammar.Frag.dataIdxs (frag p) (projected p hf)

theorem withNames {p x ts} (hc : CodeFits p) (hn : NamesFit (GuardedLoops.output p x ts))
    (hm : NamesOk (GuardedLoops.output p x ts).metadata.names) :
    let o := GuardedLoops.output p x ts
    outputBytes o = .ok (named p o) ∧ Encodes (named p o).data.toList (moduleCore p) := by
  have hf := indices hc
  obtain ⟨he, hg⟩ := expressionLaw p hf
  have bound : (names (GuardedLoops.output p x ts)).length + 5 < 2 ^ 32 := by simpa only [NamesFit, Nat.add_comm] using hn
  constructor
  · have hb := emits_nameBody (labels := true) rfl hm
    apply outputBytes_named_shell (shell p) _ _ (fits hc) (emits_nameSection hb bound)
    · exact .cons he .nil
    · simpa [target] using CoreGrammar.Frag.hintFree (frag p)
  · unfold named
    rw [List.toList_toArray]
    apply named_encodes (shell p) (fits hc) (project p hf) (.cons hg .nil) _ bound
    simpa [moduleCore] using CoreGrammar.Frag.dataIdxs (frag p) (projected p hf)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire
