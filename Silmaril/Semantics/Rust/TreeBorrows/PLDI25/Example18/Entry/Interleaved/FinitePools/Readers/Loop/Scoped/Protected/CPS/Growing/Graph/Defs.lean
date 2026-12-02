module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph

open OpenCall (Program ScalarRel seq callExpr)
open PhaseScheduler (Model Slot)
open Callee.Read (BodyUsing nestedBind)

/-- A finite table of the ranks of ordinary helpers. Each admitted call edge
must strictly lower its rank. Slot-zero `g` has a separate entry rank. -/
abbrev Ranks := List (String × Nat)

/-- A related body at the current call rank. The two let constructors keep
the exact residual evaluation frames, including the child's scalar return. -/
inductive Body (ranks : Ranks) (reads writes : Sparse.Place → Prop) (rel : ScalarRel) :
    Nat → Source.Expr → Source.Expr → Prop where
  | flat {n t s} : BodyUsing reads writes rel t s → Body ranks reads writes rel n t s
  | invoke {n k name v w} : ranks.lookup name = some k → k < n → rel v w →
      Body ranks reads writes rel n (callExpr name (.val [v])) (callExpr name (.val [w]))
  | bind {n t s} : Body ranks reads writes rel n t s →
      Body ranks reads writes rel n (nestedBind t) (nestedBind s)
  | sequence {n t s kT kS} : Body ranks reads writes rel n t s → Body ranks reads writes rel n kT kS →
      Body ranks reads writes rel n (seq t kT) (seq s kS)

structure Tables (target source : Program) (ranks : Ranks)
    (reads writes : Sparse.Place → Prop) (rel : ScalarRel) : Prop where
  installed : ∀ {name n}, ranks.lookup name = some n →
    ∃ fnT fnS, target name = some fnT ∧ source name = some fnS ∧
      ∀ {v w}, rel v w → Body ranks reads writes rel n (fnT.apply (.val [v])) (fnS.apply (.val [w]))
  /-- Source replay must inspect the real helper body even when no target
  scalar is known to be related to the source argument. -/
  sourceBody : ∀ {name n fn}, ranks.lookup name = some n → source name = some fn →
    ∀ v, ∃ paired, Body ranks reads writes rel n paired (fn.apply (.val [v]))

abbrev EntryBodies (target source : Program) (ranks : Ranks) (root : Nat)
    (argT argS : Source.Result) (reads writes : Sparse.Place → Prop) (rel : ScalarRel) :=
  ∃ fnT fnS, target "g" = some fnT ∧ source "g" = some fnS ∧
    Body ranks reads writes rel root (fnT.apply argT) (fnS.apply argS)

inductive Pending (m : Model) (reads : Sparse.Place → Prop) (ranks : Ranks) (root : Nat) :
    Source.Expr → Source.Expr → Prop where
  | dispatch : Pending m reads ranks root (callExpr "g" m.argGT) (callExpr "g" m.argGS)
  | body {t s} : Body ranks reads m.allowed m.scalarRel root t s → Pending m reads ranks root t s

abbrev Tail (m : Model) (reads : Sparse.Place → Prop) (ranks : Ranks) (root : Nat) :=
  CPS.TailUsing m reads (Pending m reads ranks root)

abbrev Phase (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop) (ranks : Ranks) (root : Nat) :=
  CPS.PhaseUsing m plan reads (Pending m reads ranks root)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph
