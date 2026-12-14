module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Defs
public import Silmaril.Wasm.Binary.Core.Modules
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Encodes.Thms

/-! Relate the custom-section length check to the exact suffix and extend the Core grammar. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack

open Silmaril.Wasm.Wax.Full
open Binary Binary.MultiFnFrame

private theorem customs {a b : List UInt8} (ha : Wasm.Binary.Customs a) (hb : Wasm.Binary.Customs b) :
    Wasm.Binary.Customs (a ++ b) := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => rw [List.append_assoc]; exact .cons h ih

public theorem append_custom {m : Wasm.Module} {bs tail : List UInt8}
    (h : Wasm.Binary.Core.Module .all bs m) (hc : Wasm.Binary.Customs tail) :
    Wasm.Binary.Core.Module .all (bs ++ tail) m := by
  cases h with
  | mk a t b i c f d l e n g j k w x y s z u v p q r o h da last count idx len =>
    rw [List.append_assoc]
    exact .mk a t b i c f d l e n g j k w x y s z u v p q r o h da (customs last hc) count idx len

private theorem nameHeader : Wasm.Binary.Name [4,110,97,109,101] "name" := by
  refine .mk (bs := [110,97,109,101]) ?_ ?_
  · exact .mk (.byte 4 (by decide) (by decide))
      (.cons (Wasm.Binary.Byte.mk 110) (.cons (Wasm.Binary.Byte.mk 97)
        (.cons (Wasm.Binary.Byte.mk 109) (.cons (Wasm.Binary.Byte.mk 101) .nil))))
  · have step (c : Char) (b : UInt8) {cs : List Char} {bs : List UInt8}
        (h : c.toNat < 128 ∧ c.toNat = b.toNat) (ht : Wasm.Binary.Utf8 cs bs) :
        Wasm.Binary.Utf8 (c :: cs) (b :: bs) :=
      Wasm.Binary.Seq.cons (b := [b]) (a := c) (G := fun bs d => Wasm.Binary.Utf8Char d bs)
        (Wasm.Binary.Utf8Char.one b h.1 h.2) ht
    exact step 'n' 110 (by decide) (step 'a' 97 (by decide)
      (step 'm' 109 (by decide) (step 'e' 101 (by decide) .nil)))

private theorem namePrefix (c : List UInt8) :
    run (do name "name"; bytes c) = .ok { bytes := ([4,110,97,109,101] ++ c).toArray } := by
  have h : (name "name").run {} = .ok ((), { bytes := #[4,110,97,109,101] }) := by
    have a : "name".toUTF8.size = 4 := by decide +kernel
    have b : "name".toUTF8.toList = [110,97,109,101] := by decide +kernel
    simp only [name, a, b, u32, u32?]
    rw [ite_eq_left (by decide), uleb]
    rfl
  simp only [run, StateT.run_bind, h]
  simp [bytes, Except.map, bind, Except.bind]
  rfl

/-- A nonempty name body is framed with its five-byte name header. -/
public theorem custom_run (c : List UInt8) (hc : c ≠ []) (s t : Out) :
    (customSection "name" (bytes c)).run s = .ok ((), t) ↔
      c.length + 5 < 2 ^ 32 ∧ t = { s with bytes := s.bytes ++ (nameSecBytes c).toArray } := by
  let body : List UInt8 := [4,110,97,109,101] ++ c
  have hsub : sub (do name "name"; bytes c) = pure { bytes := body.toArray } := by
    simp [sub, namePrefix, body]
  have hlen : body.length = c.length + 5 := by simp [body]
  simp only [customSection, sect, hsub, pure_bind, List.size_toArray, hlen, u32, u32?]
  by_cases hl : c.length + 5 < 2 ^ 32
  · simp only [hl, ↓reduceIte, true_and]
    simp [byte, bytes, StateT.run_bind, nameSecBytes, hc, body]
    constructor <;> intro h <;> cases h <;> rfl
  · simp only [hl, ↓reduceIte, false_and, iff_false]
    intro h
    cases h

public theorem name_tail (c : List UInt8) (hc : c ≠ []) (hl : c.length + 5 < 2 ^ 32) :
    nameSecBytes c ≠ [] ∧ Wasm.Binary.Customs (nameSecBytes c) := by
  have hlen : c.length + 5 = ([4,110,97,109,101] ++ c).length := by simp
  have sec := Wasm.Binary.Section.mk (N := 0) (Bridge.uleb_U32 hl) hlen
    (Wasm.Binary.Custom.mk c nameHeader)
  refine ⟨by simp [nameSecBytes, hc], ?_⟩
  simpa [nameSecBytes, hc] using Wasm.Binary.Customs.cons ⟨_, sec⟩ Wasm.Binary.Customs.nil

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack
