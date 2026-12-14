module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.Names
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.Readback

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.StructPair.Source

open Binary.Decode.NumericGroups

/-- The exact printed group, its ASCII lexer segment and its parser cursor at any offset. -/
theorem fieldRT_pair (n : Nat) :
    Param.FieldRoundTrip.FieldRT ⟨tokens n, 1, Convert.L (.type_ (pair n))⟩ (text n) :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.fieldRT_pair n

/-- Every accepted non-singleton type group has precisely the generated shape and spelling. -/
theorem only_pair (g : RecType) (s : String) (hg : g.length ≠ 1)
    (hr : Render.field (.type_ g) = .ok s) :
    ∃ n, relocRecType Loc.dummy g = pair n ∧ s = text n :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.only_pair g s hg hr

/-- Production rendering and parsing preserve the complete AST after resetting locations. -/
theorem readback (pre post : List Signature) :
    ∃ s p, Render.render (ast pre post) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = ast pre post :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.readback pre post

/-- Both checked inputs give the AST recovered from the generated source. -/
theorem checked_readback (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    Convert.decompile (coreModule pre post hs) = .ok (ast pre post) ∧
    Convert.decompileBytes (typesBytes pre post) = .ok (ast pre post) ∧
    ∃ s p, Render.render (ast pre post) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = ast pre post := by
  obtain ⟨hm, hb, _⟩ := conversion pre post hs
  exact ⟨hm, hb, readback pre post⟩

end Silmaril.Wasm.Wax.Full.Decompile.StructPair.Source
