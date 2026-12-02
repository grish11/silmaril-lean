module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph

open OpenCall (Program ScalarRel seq callExpr)
open PhaseScheduler (Model Slot)
open Callee.Read (BodyUsing nestedBind)

/-- The finite list of ordinary call names admitted by the certificate. -/
abbrev Helpers := List String

/-- Finite related syntax at the current evaluation point. The invocation
rule checks a concrete table name and paired scalar arguments. Expanding
that call consumes a physical selection on each side. -/
inductive Body (helpers : Helpers) (reads writes : Sparse.Place → Prop) (rel : ScalarRel) :
    Source.Expr → Source.Expr → Prop where
  | flat {t s} : BodyUsing reads writes rel t s → Body helpers reads writes rel t s
  | invoke {name v w} : name ∈ helpers → rel v w →
      Body helpers reads writes rel (callExpr name (.val [v])) (callExpr name (.val [w]))
  | bind {t s} : Body helpers reads writes rel t s →
      Body helpers reads writes rel (nestedBind t) (nestedBind s)
  | sequence {t s kT kS} : Body helpers reads writes rel t s → Body helpers reads writes rel kT kS →
      Body helpers reads writes rel (seq t kT) (seq s kS)

/-- Each body has a finite syntax certificate. Calls inside a body are
leaves of that certificate, so installed helpers may call each other. -/
structure Tables (target source : Program) (names : Helpers)
    (reads writes : Sparse.Place → Prop) (rel : ScalarRel) : Prop where
  installed : ∀ {name}, name ∈ names →
    ∃ fnT fnS, target name = some fnT ∧ source name = some fnS ∧
      ∀ {v w}, rel v w → Body names reads writes rel (fnT.apply (.val [v])) (fnS.apply (.val [w]))
  /-- Source replay must inspect the real helper body even when no target
  scalar is known to be related to the source argument. -/
  sourceBody : ∀ {name fn}, name ∈ names → source name = some fn →
    ∀ v, ∃ paired, Body names reads writes rel paired (fn.apply (.val [v]))

abbrev EntryBodies (target source : Program) (names : Helpers)
    (argT argS : Source.Result) (reads writes : Sparse.Place → Prop) (rel : ScalarRel) :=
  ∃ fnT fnS, target "g" = some fnT ∧ source "g" = some fnS ∧
    Body names reads writes rel (fnT.apply argT) (fnS.apply argS)

inductive Pending (m : Model) (reads : Sparse.Place → Prop) (names : Helpers) :
    Source.Expr → Source.Expr → Prop where
  | dispatch : Pending m reads names (callExpr "g" m.argGT) (callExpr "g" m.argGS)
  | body {t s} : Body names reads m.allowed m.scalarRel t s → Pending m reads names t s

abbrev Tail (m : Model) (reads : Sparse.Place → Prop) (names : Helpers) :=
  CPS.TailUsing m reads (Pending m reads names)

abbrev Phase (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop) (names : Helpers) :=
  CPS.PhaseUsing m plan reads (Pending m reads names)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph
