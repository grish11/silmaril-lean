module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.Defs
public import Silmaril.Wasm.Binary.Core.Modules
import Silmaril.Wasm.Binaryen.Exe.GcEncodeSound
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.NumericThms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups
open Silmaril.Wasm.Binary (Seq Vec U32)
open Silmaril.Wasm.Binary.Core (Forms)

private theorem member (i : Wasm.TypeIdx) :
    Wasm.Binary.Core.SubType Forms.all (memberBytes i.toNat) (coreMember i) := by
  have hx : Wasm.Binary.S33 (Binary.sleb i.toNat) i.toNat := by
    rw [sleb_eq_encS]
    exact Wasm.Binaryen.Exe.encS_typeIdx_sound i
  have hf : Wasm.Binary.Core.FieldType Forms.all ([0x63] ++ Binary.sleb i.toNat ++ [0])
      ⟨.const, .val (.ref ⟨true, .typeIdx i⟩)⟩ :=
    .mk (.val (.ref (.null rfl (.idx i hx)))) .const
  have one : U32 [1] 1 := .byte 1 (by decide) (by decide)
  have h := Wasm.Binary.Core.SubType.plain (.struct (Vec.mk one (Seq.cons hf .nil)))
  simpa [coreMember, memberBytes] using h

private theorem pair (n : Nat) (hn : n + 1 < 2 ^ 32) :
    Wasm.Binary.Core.RecType Forms.all (pairBytes n) (corePair n hn) := by
  let a : Wasm.TypeIdx := ⟨⟨n + 1, hn⟩⟩
  let b : Wasm.TypeIdx := ⟨⟨n, by omega⟩⟩
  have two : U32 [2] 2 := .byte 2 (by decide) (by decide)
  have h := Wasm.Binary.Core.RecType.group (F := Forms.all) rfl
    (Vec.mk two (Seq.cons (member a) (Seq.cons (member b) .nil)))
  simpa [corePair, pairBytes, a, b, Wasm.Idx.toNat] using h

private theorem types_only {bs : List UInt8} {ts : List Wasm.RecType}
    (ht : Wasm.Binary.Core.TypeSec Forms.all bs ts) :
    Wasm.Binary.Core.Module Forms.all (Binary.Decode.header ++ bs) { types := ts } := by
  have h := Wasm.Binary.Core.ModuleWithImports.mk (I := Vec (Wasm.Binary.Core.Import Forms.all))
    .nil ht .nil .empty .nil .empty .nil .empty .nil .empty .nil .absent
    .nil .empty .nil .empty .nil (.mk .empty) .nil .empty .nil .absent
    .nil .empty .nil .empty .nil (by simp) (Or.inr rfl) rfl
  simpa [Wasm.Binary.magic, Wasm.Binary.version, Binary.Decode.header, Wasm.Binary.Core.zipFuncs] using h

public theorem core_grammar (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    Wasm.Binary.Core.Module Forms.all (typesBytes pre post).data.toList (coreModule pre post hs) := by
  obtain ⟨hp, hq, hn⟩ := module_counts pre post hs
  have hi : pre.length + 1 < 2 ^ 32 := by omega
  have hv := frame_core pre post hp hq hn (pair pre.length hi)
  have hl := Nat.lt_of_le_of_lt (module_sizes pre post hs).1 hs
  have h : Wasm.Binary.Core.TypeSec Forms.all (Binary.Decode.frame (1, typesPayload pre post))
      (coreModule pre post hs).types := .mk (Bridge.uleb_U32 hl) rfl hv
  exact types_only h

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair
