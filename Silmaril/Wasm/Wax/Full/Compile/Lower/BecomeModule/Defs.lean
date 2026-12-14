module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeBody.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Lower.BecomeModule

open BecomeEnv BecomeReads Binary.MultiFnFrame.LocalReads

/-- The source expression and absolute index for one private function. -/
structure Tail where
  site : Site
  target : Silmaril.Wasm.FuncIdx

def Tail.entry (t : Tail) : Target.Code :=
  ⟨[], tailBody (t.site.reads.map Read.idx) t.target⟩

/-- Every body is a singleton and names a declared callee. Each site carries
    the lexical, parameter-position and typing requirements of `Call`. -/
def Bodies (fs : List Decl) (calls : Decl → Tail) : Prop :=
  ∀ f ∈ fs, ∃ g, fs[(calls f).target.toNat]? = some g ∧
    Call (calls f).site f g ∧ f.body = [(calls f).site.source]

/-- Fill the code section in function order, retaining every explicit slot. -/
def payload (ts : List Signature) (fs : List Decl) (calls : Decl → Tail) : Target.Module :=
  { sections ts fs with code := fs.map fun f => (calls f).entry }

end Silmaril.Wasm.Wax.Full.Lower.BecomeModule
