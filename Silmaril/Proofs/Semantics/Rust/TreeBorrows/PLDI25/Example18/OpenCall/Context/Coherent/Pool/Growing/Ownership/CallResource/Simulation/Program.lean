module

public import Iris.Algebra.IProp
public import Iris.Algebra.Agree
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Iris Iris.BI

variable {GF : BundledGFunctors} [ProgramAuthority GF]
local bi (IProp GF)

/-- Actual installed tables receive two ghost authorities at initialization. -/
theorem init (pair : Pair) :
    ⊢ |==> ∃ names : Names, ProgramOwnership (GF := GF) names pair :=
  Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.init pair

/-- A source lookup is related to a target body through the installed-table contract. -/
theorem dispatch (pair : Pair) {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {result : ResultRel} {name : String} {fnS : Function}
    (found : program pair.source name = some fnS) :
    ∃ fnT, program pair.target name = some fnT ∧
      ∀ argT argS, result argT argS →
        Body allowed scalar result (fnT.apply argT) (fnS.apply argS) :=
  Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.dispatch pair found

/-- Table ownership is carried through any already-proved physical transition.
Instantiating [P] with the cleanup assertion keeps installed program ownership
alongside the existing protected EndCall/free proof. -/
theorem frame_transition (pair : Pair) (P : IProp GF)
    (continuation : ⊢ |==> P) :
    ⊢ |==> ∃ names : Names, ProgramOwnership names pair ∗ P := by
  imod (init pair) with ⟨%names, ownership⟩
  imod continuation with result
  imodintro
  iexists names
  iframe ownership result

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program
