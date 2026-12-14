module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

/-- An unannotated numeric function type. Either vector may be empty. -/
structure Signature where
  params : List Wasm.NumType
  results : List Wasm.NumType

def value (t : Wasm.NumType) : Target.BValType := Bridge.toTargetVal (.num t)

def single (s : Signature) : Target.BRecType :=
  MultiFnFrame.shellRec (s.params.map value) (s.results.map value)

def coreSingle (s : Signature) : Wasm.RecType :=
  ⟨[⟨true, [], .func ⟨s.params.map .num, s.results.map .num⟩⟩]⟩

def sigBytes (s : Signature) : List UInt8 := MultiFnFrame.recBytes (single s)

/-- Each numeric parameter and result count fits the binary vector format. -/
def bounded (ss : List Signature) : Prop :=
  ∀ s ∈ ss, s.params.length < 2 ^ 32 ∧ s.results.length < 2 ^ 32

/-- Type section payload. The middle contributes one group, regardless of its subtype count. -/
def frameBytes (pre post : List Signature) (middle : List UInt8) : List UInt8 :=
  uleb (pre.length + 1 + post.length) ++ pre.flatMap sigBytes ++ middle ++ post.flatMap sigBytes

end Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups
