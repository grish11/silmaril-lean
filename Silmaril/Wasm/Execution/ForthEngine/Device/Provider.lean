module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Machine.Spec

/-! # A stateful provider for the independent list machine -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device

def machineReply : Reply → Machine.Reply Nat
  | none => .trap
  | some xs => .values xs

/-- The public table is `[@, !]`. An unknown slot or bad arity is
outside this relation. A bounds trap is an explicit reply. -/
def provider (n : Nat) : Machine.Provider State Nat := fun d id xs d' r =>
  ∃ q : Call, q.word.index = id.toNat ∧ q.args = xs ∧
    d' = (step n d q).1 ∧ r = machineReply (step n d q).2

end Silmaril.Wasm.Execution.ForthEngine.Device
