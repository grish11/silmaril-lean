module

public import Silmaril.Logic.Temporal.TLA.LeafScope.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.LeafScope

/-! # What leaf scoping guarantees

The scoping rules only ever remove facts, never add one, and never accept a name alone as a
fact:

* a declaration domain is always usable (`usable_declaration`), a fact that must be cited is
  usable exactly when cited (`usable_citation`), and under `ONLY` nothing else is
  (`usable_only`);
* `T!lab` names only a hypothesis labelled `lab` of the theorem `T` being proved
  (`names_hypothesis`), an assumption citation names only that named assumption
  (`names_assumption`), and `<level>label` names only that step (`names_step`), or, for a
  named `CASE` step, only its condition inside its proof (`names_condition`) and only its
  judgment after it (`names_branch`). No citation
  names a `SUFFICES` assertion (`not_names_sufficient`), so `ONLY` always drops it;
* `usableFacts` is a sublist of the theorem's context (`usableFacts_sublist`), and under
  `ONLY` each kept fact is a domain or is named by a citation (`mem_usableFacts_only`);
* without `ONLY`, each kept fact is a domain, is named by a citation, is a `SUFFICES`
  assertion, is the assumption of a `SUFFICES ASSUME … PROVE` step or is the formula of an
  unnamed `HAVE` step (`mem_usableFacts_plain`): plain `BY` adds no uncited hypothesis,
  assumption or step. No citation names that assumption or that formula either
  (`not_names_assumed`, `not_names_had`), and the generated citation of a `HAVE` step's
  implicit proof names only its generated `Origin.antecedent` fact (`names_antecedent`), which
  source cannot write (`ofName_ne_antecedent`);
* `LeafPolicy.byOnly` reads exactly the `BY ONLY` leaves (`reads_byOnly`),
  `LeafPolicy.sufficient` reads plain `BY` only in a scope with a `SUFFICES` assertion
  (`reads_sufficient`), `LeafPolicy.sequent` only in a scope with a `SUFFICES` assertion
  or a `SUFFICES ASSUME … PROVE` assumption (`reads_sequent`), and `LeafPolicy.had` only in a
  scope with the formula of an unnamed `HAVE` step (`reads_had`);
* when `checkCitations` succeeds, every citation names exactly one fact
  (`checkCitations_ok`), so no citation is dropped or resolved by choice;
* `select` draws only from the citations and the given scope (`mem_select`), and under
  `ONLY` the uncited facts it keeps are declaration domains (`mem_select_only`).
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.LeafScope

open Surface (Ident)

theorem usable_declaration (only cited : Bool) : usable only cited .declaration = true := by
  cases cited <;> rfl

theorem usable_citation (only cited : Bool) : usable only cited .citation = cited := by
  cases cited <;> rfl

theorem usable_only {cited : Bool} {retention : Retention} :
    usable true cited retention = true ↔ cited = true ∨ retention = .declaration :=
  Proofs.Logic.Temporal.TLA.LeafScope.usable_only

theorem names_hypothesis {theoremName owner label : Ident} {origin : Origin} :
    (Citation.hypothesis owner label).names theoremName origin = true ↔
      owner = theoremName ∧ origin = .hypothesis (some label) :=
  Proofs.Logic.Temporal.TLA.LeafScope.names_hypothesis

theorem names_assumption {theoremName name : Ident} {origin : Origin} :
    (Citation.assumption name).names theoremName origin = true ↔
      origin = .assumption (some name) :=
  Proofs.Logic.Temporal.TLA.LeafScope.names_assumption

theorem names_step {theoremName : Ident} {level : Nat} {label : Ident} {origin : Origin} :
    (Citation.step level label).names theoremName origin = true ↔ origin = .step level label :=
  Proofs.Logic.Temporal.TLA.LeafScope.names_step

/-- In the proof of the named `CASE` step `<level>label`, its name cites only its condition. -/
theorem names_condition {theoremName : Ident} {level : Nat} {label : Ident} {origin : Origin} :
    (Citation.condition level label).names theoremName origin = true ↔
      origin = .condition level label :=
  Proofs.Logic.Temporal.TLA.LeafScope.names_condition

/-- After the named `CASE` step `<level>label`, its name cites only its judgment. -/
theorem names_branch {theoremName : Ident} {level : Nat} {label : Ident} {origin : Origin} :
    (Citation.branch level label).names theoremName origin = true ↔
      origin = .branch level label :=
  Proofs.Logic.Temporal.TLA.LeafScope.names_branch

theorem not_names_sufficient {theoremName : Ident} (citation : Citation) :
    citation.names theoremName .sufficient = false := by
  cases citation <;> rfl

theorem not_names_assumed {theoremName : Ident} (citation : Citation) :
    citation.names theoremName .assumed = false := by
  cases citation <;> rfl

/-- The generated citation of a `HAVE` step's implicit proof names only its generated fact. -/
theorem names_antecedent {theoremName : Ident} {origin : Origin} :
    Citation.antecedent.names theoremName origin = true ↔ origin = .antecedent :=
  Proofs.Logic.Temporal.TLA.LeafScope.names_antecedent

/-- Source cannot write the generated citation: no citation name reads as it. -/
theorem ofName_ne_antecedent {theorems : List Ident} (name : Name) :
    Citation.ofName theorems name ≠ .ok .antecedent := by
  cases name with
  | ident name =>
    simp only [Citation.ofName]
    split <;> simp
  | qualified owner first rest => cases rest <;> simp [Citation.ofName]
  | step => simp [Citation.ofName]

/-- No citation names the formula of an unnamed `HAVE` step, so `ONLY` always drops it. -/
theorem not_names_had {theoremName : Ident} (citation : Citation) :
    citation.names theoremName .had = false := by
  cases citation <;> rfl

theorem usableFacts_sublist {α : Type} (origin : α → Origin) (only : Bool) (theoremName : Ident)
    (citations : List Citation) (facts : List α) :
    (usableFacts origin only theoremName citations facts).Sublist facts :=
  List.filter_sublist

theorem mem_usableFacts_only {α : Type} {origin : α → Origin} {theoremName : Ident}
    {citations : List Citation} {facts : List α} {fact : α}
    (h : fact ∈ usableFacts origin true theoremName citations facts) :
    fact ∈ facts ∧ (origin fact = .domain ∨
      ∃ citation ∈ citations, citation.names theoremName (origin fact) = true) :=
  Proofs.Logic.Temporal.TLA.LeafScope.mem_usableFacts_only h

theorem mem_usableFacts_plain {α : Type} {origin : α → Origin} {theoremName : Ident}
    {citations : List Citation} {facts : List α} {fact : α}
    (h : fact ∈ usableFacts origin false theoremName citations facts) :
    fact ∈ facts ∧ (origin fact = .domain ∨ origin fact = .sufficient ∨
      origin fact = .assumed ∨ origin fact = .had ∨
      ∃ citation ∈ citations, citation.names theoremName (origin fact) = true) :=
  Proofs.Logic.Temporal.TLA.LeafScope.mem_usableFacts_plain h

theorem reads_byOnly (only : Bool) (scope : List Origin) :
    LeafPolicy.byOnly.reads only scope = only := by
  cases only <;> simp [LeafPolicy.reads, LeafPolicy.byOnly]

theorem reads_sufficient {only : Bool} {scope : List Origin} :
    LeafPolicy.sufficient.reads only scope = true ↔ only = true ∨ .sufficient ∈ scope := by
  simp [LeafPolicy.reads, LeafPolicy.sufficient]

theorem reads_sequent {only : Bool} {scope : List Origin} :
    LeafPolicy.sequent.reads only scope = true ↔
      only = true ∨ .sufficient ∈ scope ∨ .assumed ∈ scope := by
  simp only [LeafPolicy.reads, LeafPolicy.sequent, Bool.or_eq_true, List.any_eq_true,
    beq_iff_eq]
  constructor
  · rintro (h | ⟨o, m, rfl | rfl⟩)
    · exact .inl h
    · exact .inr (.inl m)
    · exact .inr (.inr m)
  · rintro (h | m | m)
    · exact .inl h
    · exact .inr ⟨_, m, .inl rfl⟩
    · exact .inr ⟨_, m, .inr rfl⟩

theorem reads_had {only : Bool} {scope : List Origin} :
    LeafPolicy.had.reads only scope = true ↔ only = true ∨ .had ∈ scope := by
  simp [LeafPolicy.reads, LeafPolicy.had]

theorem lookupUnique_found {α : Type} {names : α → Bool} {facts : List α} {fact : α}
    (h : lookupUnique names facts = .found fact) : facts.filter names = [fact] :=
  Proofs.Logic.Temporal.TLA.LeafScope.lookupUnique_found h

theorem checkCitations_ok {α : Type} {origin : α → Origin} {theoremName : Ident}
    {citations : List Citation} {facts : List α}
    (h : checkCitations origin theoremName citations facts = .ok ()) :
    ∀ citation ∈ citations,
      ∃ fact, facts.filter (citation.names theoremName ∘ origin) = [fact] :=
  Proofs.Logic.Temporal.TLA.LeafScope.checkCitations_ok h

theorem mem_select {α κ : Type} [BEq κ] {key : α → κ} {only : Bool} {cited : List α}
    {scope : List (α × Retention)} {fact : α} (h : fact ∈ select key only cited scope) :
    fact ∈ cited ∨ ∃ retention, (fact, retention) ∈ scope ∧ retention.keeps only = true :=
  Proofs.Logic.Temporal.TLA.LeafScope.mem_select h

theorem mem_select_only {α κ : Type} [BEq κ] {key : α → κ} {cited : List α}
    {scope : List (α × Retention)} {fact : α} (h : fact ∈ select key true cited scope) :
    fact ∈ cited ∨ (fact, .declaration) ∈ scope :=
  Proofs.Logic.Temporal.TLA.LeafScope.mem_select_only h

end Silmaril.Logic.Temporal.TLA.LeafScope
