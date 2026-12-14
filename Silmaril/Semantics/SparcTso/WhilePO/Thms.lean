module

public import Silmaril.Semantics.SparcTso.WhilePO.Defs
public import Silmaril.Semantics.Pomset.While.Thms
import Silmaril.Proofs.Semantics.SparcTso.WhilePO.Specialize

/-! # Exact comparison with Kavanagh–Brookes program order -/

public section

namespace Silmaril.Semantics.SparcTso.WhilePO

universe v w

variable {X : Type v} {V : Type w}

theorem unroll_eq (b : BExp X V) (C : Set (TPomset X V)) (n : ℕ) :
    Pomset.While.unroll b.ppoAt C n = unrollPo b C n :=
  Proofs.unroll_eq b C n

/-- Equality of concrete sets, including both loop clauses. -/
theorem program_eq_ppo (c : Cmd X V) : program c = c.ppo :=
  Proofs.program_eq_ppo c

/-- Even a literal contributes a skip occurrence. -/
theorem guard_nonempty (b : BExp X V) (t : Bool) (P : TPomset X V) (h : P ∈ b.ppoAt t) :
    Nonempty P.E :=
  Proofs.guard_nonempty b t P h

end Silmaril.Semantics.SparcTso.WhilePO
