module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CanonicalThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.WriterDefs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.NameBound
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Writer
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.WriterNames

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame.Wire

variable {F : Frame} {name : String} {xs : List Fold.Term} {ws : List (Instr Loc)}

/-- Under the exact Core section guards, every accepted representation takes
the same path. In `Written`, only the named output requires `NamesFit`. -/
theorem roundTrip_iff (h : Body F.entry (.int F.result) xs ws)
    (hf : Fits F name (Fold.flattenList xs)) (b : ByteArray) :
    let code := Fold.flattenList xs
    (∃ text p out, FromBytes b (F.core name code) (F.ast name ws) text p out ∧
      Written F name code text out) ↔
      Wasm.Binary.Core.Encodes b.data.toList (F.core name code) ∧ F.locals.length ≤ 50000 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire.roundTrip_iff h hf b

/-- Start from the canonical encoder's bytes. The bare writer reproduces
them exactly. The default compiler appends generated names and reads back
the identical Core module, including both type slots and all indices. -/
theorem canonical_roundTrip (h : Body F.entry (.int F.result) xs ws)
    (hf : Fits F name (Fold.flattenList xs)) (hl : F.locals.length ≤ 50000)
    (hn : NamesFit F) :
    let code := Fold.flattenList xs
    let src : ByteArray := ⟨(canonical F name code).toArray⟩
    let dst : ByteArray := ⟨(named F name code).toArray⟩
    ∃ text p out, FromBytes src (F.core name code) (F.ast name ws) text p out ∧
      Binary.moduleBytes out.payload = .ok src ∧ Pipeline.compile {} text.toUTF8 = .ok dst ∧
      Wasm.Binary.Core.Decode.decodeModule dst = .ok (F.core name code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire.canonical_roundTrip h hf hl hn

/-- Even with zero slots, the generated function name makes the output longer. -/
theorem named_longer (F : Frame) (name code) :
    (canonical F name code).length < (named F name code).length :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire.named_longer F name code

/-- A sufficient estimate for the exact name guard. Each parameter or local
requires at most five index bytes, a one-byte length, and up to twelve ASCII bytes. -/
theorem namesFit_of_slots (h : 39 + 18 * F.slots.length < 2 ^ 32) : NamesFit F :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire.namesFit_of_slots h

/-- Within this envelope exactly the generated named representation is a
byte-for-byte fixed point of the default compiler. -/
theorem default_fixed_iff (h : Body F.entry (.int F.result) xs ws)
    (hf : Fits F name (Fold.flattenList xs)) (hl : F.locals.length ≤ 50000)
    (hn : NamesFit F) (b : ByteArray) :
    let code := Fold.flattenList xs
    (∃ text p out, FromBytes b (F.core name code) (F.ast name ws) text p out ∧
      Pipeline.compile {} text.toUTF8 = .ok b) ↔ b = ⟨(named F name code).toArray⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire.default_fixed_iff h hf hl hn b

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame.Wire
