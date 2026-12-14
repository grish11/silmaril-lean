module

public import Silmaril.Semantics.SparcTso.Evaluation.Defs
import Silmaril.Proofs.Semantics.SparcTso.Evaluation.Basic

/-! # Exact expression program orders and snapshot renaming -/

public section

namespace Silmaril.Semantics.SparcTso

universe u v w
variable {Loc : Type u} {Loc' : Type v} {Val : Type w}

/-- The executable choices give exactly the concrete §3.2 pomsets and values. -/
theorem VExp.ppo_eq_range (e : VExp Loc Val) : e.ppo = Set.range e.evalPo :=
  Proofs.Semantics.SparcTso.Evaluation.value_range e

theorem BExp.ppo_eq_range (b : BExp Loc Val) : b.ppo = Set.range b.evalPo :=
  Proofs.Semantics.SparcTso.Evaluation.test_range b

/-- Snapshot evaluation commutes with renaming, including read labels. -/
theorem VExp.snapshot_rename (e : VExp Loc Val) (f : Loc → Loc') (h : Loc' → Val) :
    (e.rename f).evalPo ((e.rename f).snapshot h) =
      Prod.map (Pomset.relabel (Act.rename f)) id (e.evalPo (e.snapshot (h ∘ f))) :=
  Proofs.Semantics.SparcTso.Evaluation.value_rename e f h

theorem BExp.snapshot_rename (b : BExp Loc Val) (f : Loc → Loc') (h : Loc' → Val) :
    (b.rename f).evalPo ((b.rename f).snapshot h) =
      Prod.map (Pomset.relabel (Act.rename f)) id (b.evalPo (b.snapshot (h ∘ f))) :=
  Proofs.Semantics.SparcTso.Evaluation.test_rename b f h

end Silmaril.Semantics.SparcTso
