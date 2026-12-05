module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Conditions
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Outcomes

public section

/-! # Configurations: the regions decide every atom

The checked part of the configuration model (`Conditions.Defs`). Every value of a string
or version variable lies in one of the variable's regions, and that region compares with
each constant of the variable exactly as the value does. So each atom of a condition
(`x = "s"`, `x != "s"`, `v op (a, b, c)`) has one value per region, and enumerating the
regions misses no assignment of values. This holds for the integer triples `-D` can give
and for every other value.

What is not proved here, and rests on the definitions of upstream's theories and on the
differential tests, is the converse direction: upstream also explores every
combination of regions, including gaps with no integer inside (its `Leq` theory is
dense). -/

namespace Silmaril.Wasm.Wax.Full.Conditions

/-- Every version value has a region comparing with every constant as it does. -/
theorem version_region_complete (cs : List (Int × Int × Int)) (v : Int × Int × Int) :
    ∃ r ∈ versionRegions cs, ∀ c ∈ cs, compareVersion v c = compareRegion r c :=
  Proofs.Wasm.Wax.Full.Conditions.version_region_complete cs v

/-- Every string value has a region equal to each constant exactly when it is. -/
theorem string_region_complete (cs : List (List UInt8)) (s : List UInt8) :
    ∃ r ∈ stringRegions cs, ∀ c ∈ cs, (r == some c) = (s == c) :=
  Proofs.Wasm.Wax.Full.Conditions.string_region_complete cs s

/-! # Configurations: equal guard outcomes, equal specialization

`configurations` keeps one region combination per distinct vector of guard outcomes over
`collect m` (`Pipeline.openConds m` is `collect m` by definition). This is justified
here, against the production traversal (`mapModuleM` is total, so `collect` and `apply`
are the functions the pipeline runs):

* `collect_eq_occModule`: `collect m` is `occModule m`, a total specification listing
  each visited condition in source order. That is the occurrence domain: field-level
  conditionals at any depth, statement-level `#[if]` guards in every instruction position
  `mapModuleM` visits, and attribute guards (except a module annotation's, which the
  grammar cannot express: see `occModule`).
* `mapModule_congr`, `apply_congr`, `apply_eq_of_outcomes`: two rewritings that agree on
  every occurrence give the same module, so two configurations with equal outcome
  vectors over `collect m` give the same `apply`d module, and so the same result in any
  pure consumer (`Preprocess.specialize`, the lowering, …) applied to it.
* `configurations_ok`: a successful exploration enumerated every combination numbered
  below `combinations vs`, and keeps exactly one representative of each outcome vector
  that occurs among them (the first, by construction). `apply_representative` combines
  the two.
* `configurations_budget`, `configurations_cap`: the two resource exits are honest. The
  budget exit fires exactly when there are more combinations than the budget; the cap
  exit only after `cap + 1` combinations with pairwise distinct outcome vectors.

Not claimed here: that the combinations cover every assignment of values (that is the
atom-level completeness above, plus an unproved step from atoms to whole conditions,
since `eval` is `partial`); that the representative count equals upstream's run count;
or that the exits are where upstream truncates. -/

/-- `collect` lists exactly the conditions `occModule` specifies, in that order. -/
theorem collect_eq_occModule (m : Module Loc) : collect m = occModule m :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.collect_eq_occModule m

/-- Two condition rewritings agreeing on every occurrence rewrite a module identically. -/
theorem mapModule_congr (g₁ g₂ : Cond → Cond) (m : Module Loc)
    (h : ∀ c ∈ collect m, g₁ c = g₂ c) : mapModule g₁ m = mapModule g₂ m :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.mapModule_congr g₁ g₂ m h

/-- Configurations agreeing on every occurrence apply to the same module. -/
theorem apply_congr (vs : Vars) (ρ ρ' : Config) (m : Module Loc)
    (h : ∀ c ∈ collect m, eval vs ρ c = eval vs ρ' c) : apply vs ρ m = apply vs ρ' m :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.apply_congr vs ρ ρ' m h

/-- **Outcome deduplication**: equal outcome vectors over `collect m` give the same
applied module. -/
theorem apply_eq_of_outcomes (vs : Vars) (ρ ρ' : Config) (m : Module Loc)
    (h : outcomes vs (collect m) ρ = outcomes vs (collect m) ρ') :
    apply vs ρ m = apply vs ρ' m :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.apply_eq_of_outcomes vs ρ ρ' m h

/-- Representative replacement for any pure consumer of the applied module. -/
theorem consumer_eq_of_outcomes {α : Type} (F : Module Loc → α) (vs : Vars) (ρ ρ' : Config)
    (m : Module Loc) (h : outcomes vs (collect m) ρ = outcomes vs (collect m) ρ') :
    F (apply vs ρ m) = F (apply vs ρ' m) :=
  congrArg F (apply_eq_of_outcomes vs ρ ρ' m h)

/-- A successful exploration: within budget, every enumerated combination has a kept
representative with its outcomes, every kept configuration is an enumerated combination,
the kept outcome vectors are pairwise distinct, and at most `cap` are kept. -/
theorem configurations_ok (vs : Vars) (conds : List Cond) (cap budget : Nat) (cs : List Config)
    (h : configurations vs conds cap budget = .ok cs) :
    combinations vs ≤ budget ∧
    (∀ k < combinations vs, ∃ ρ ∈ cs, outcomes vs conds ρ = outcomes vs conds (decode vs k)) ∧
    (∀ ρ ∈ cs, ∃ k < combinations vs, ρ = decode vs k) ∧
    (cs.map (outcomes vs conds)).Nodup ∧ cs.length ≤ cap :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.configurations_ok vs conds cap budget cs h

/-- The budget exit fires exactly past the budget, with the combination count. -/
theorem configurations_budget (vs : Vars) (conds : List Cond) (cap budget n : Nat)
    (h : configurations vs conds cap budget = .error (.budget n)) :
    n = combinations vs ∧ budget < n :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.configurations_budget vs conds cap budget n h

/-- The cap exit fires only with `cap + 1` enumerated combinations of pairwise distinct
outcome vectors in hand. -/
theorem configurations_cap (vs : Vars) (conds : List Cond) (cap budget n : Nat)
    (h : configurations vs conds cap budget = .error (.cap n)) :
    combinations vs ≤ budget ∧ n = cap + 1 ∧
    ∃ l : List Config, l.length = n ∧ (∀ ρ ∈ l, ∃ k < combinations vs, ρ = decode vs k) ∧
      (l.map (outcomes vs conds)).Nodup :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.configurations_cap vs conds cap budget n h

/-- Over a module's own occurrences, each enumerated combination applies to the same
module as one kept representative. -/
theorem apply_representative (vs : Vars) (m : Module Loc) (cap budget : Nat) (cs : List Config)
    (h : configurations vs (collect m) cap budget = .ok cs) (k : Nat) (hk : k < combinations vs) :
    ∃ ρ ∈ cs, apply vs (decode vs k) m = apply vs ρ m :=
  Proofs.Wasm.Wax.Full.Conditions.Outcomes.apply_representative vs m cap budget cs h k hk

end Silmaril.Wasm.Wax.Full.Conditions
