module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Defs
public import Iris.Algebra.IProp
public import Iris.Algebra.Agree
public import Iris.BI
public import Iris.Instances.IProp
public import Iris.Std.PartialMap

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program

open Iris Iris.Algebra Iris.Std Iris.Std.PartialMap
open Example18.OpenCall

abbrev Tables (V : Type) := Std.ExtTreeMap String V compare
abbrev Table := Tables Function

def program (table : Table) : Program :=
  fun name => Std.ExtTreeMap.get? table name

structure Pair where
  target : Table
  source : Table
  contract : ∀ allowed scalar result,
    Callee.ProgramRel (program target) (program source) allowed scalar result

structure Names where
  target : GName
  source : GName

variable {GF : BundledGFunctors}
abbrev AuthorityF := constOF (Agree (DiscreteO Table))

class ProgramAuthority (GF : BundledGFunctors) where
  elem : ElemG GF AuthorityF

attribute [reducible, instance] ProgramAuthority.elem

variable [ProgramAuthority GF]
local bi (IProp GF)

/-- Persistent ownership of the actual finite installed target and source tables.
This is the [has_prog] slice of frozen [gen_sim_prog.v], with the two
installed maps retained as equal-agree ghost values. -/
def ProgramOwnership (names : Names) (pair : Pair) : IProp GF :=
  iprop(iOwn (E := ProgramAuthority.elem) names.target (toAgree (DiscreteO.mk pair.target)) ∗
    iOwn (E := ProgramAuthority.elem) names.source (toAgree (DiscreteO.mk pair.source)))

instance ownership_persistent (names : Names) (pair : Pair) :
    BI.Persistent (ProgramOwnership (GF := GF) names pair) := by
  unfold ProgramOwnership
  infer_instance

/-- Allocate persistent authorities for the actual installed tables. -/
theorem init (pair : Pair) :
    ⊢ |==> ∃ names : Names, ProgramOwnership (GF := GF) names pair := by
  imod (iOwn_alloc (E := ProgramAuthority.elem)
    (toAgree (DiscreteO.mk pair.target)) Agree.toAgree_valid) with ⟨%target, authTarget⟩
  imod (iOwn_alloc (E := ProgramAuthority.elem)
    (toAgree (DiscreteO.mk pair.source)) Agree.toAgree_valid) with ⟨%source, authSource⟩
  imodintro
  iexists ⟨target, source⟩
  iunfold ProgramOwnership
  iframe authTarget authSource

/-- An installed source lookup is resolved through the related table contract. -/
theorem dispatch (pair : Pair) {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {result : ResultRel} {name : String} {fnS : Function}
    (found : program pair.source name = some fnS) :
    ∃ fnT, program pair.target name = some fnT ∧
      ∀ argT argS, result argT argS →
        Callee.Body allowed scalar result (fnT.apply argT) (fnS.apply argS) :=
  pair.contract allowed scalar result name fnS found

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program
