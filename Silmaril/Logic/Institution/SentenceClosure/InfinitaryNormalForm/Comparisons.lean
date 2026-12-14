module

public import Silmaril.Logic.Fragments.SentenceClosure.NormalForm
public import Silmaril.Logic.Institution.SentenceClosure.Embeddings
public import Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm

/-!
# Institution comparisons for indexed positive normal forms

For atoms in `Type u` and indices in `Type i`, all three infinitary
syntaxes have output level `max u (i+1)`. Every comparison between
them induces a comorphism by `Comparison.coHom`, preserving the
signature, models and reducts. `Comparison.entails_iff` applies to
arbitrary premise sets.

The finite comparisons retain list positions in both layers. They certify
injectivity as well as preservation and reflection of truth. Their
input syntax has output level `u`. Use `Comparison.aligned` before
`Comparison.coHom` when the two output levels differ.
-/

@[expose] public section

namespace Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm

universe u i

/-- Conjunction of disjunctions. An empty clause is false. -/
def conjunctive : Syntax.{u,max u (i+1)} :=
  familyDisjunctions.{u,i}.comp familyConjunctions.{_,i}

/-- Disjunction of conjunctions. An empty term is true. -/
def disjunctive : Syntax.{u,max u (i+1)} :=
  familyConjunctions.{u,i}.comp familyDisjunctions.{_,i}

def treeCNF : Comparison tree.{u,i} conjunctive.{u,i} :=
  ⟨cnf, cnf_map, eval_cnf⟩

def treeDNF : Comparison tree.{u,i} disjunctive.{u,i} :=
  ⟨dnf, dnf_map, eval_dnf⟩

def cnfTree : Comparison conjunctive.{u,i} tree.{u,i} :=
  ⟨realizeCNF, realizeCNF_map, eval_realizeCNF⟩

def dnfTree : Comparison disjunctive.{u,i} tree.{u,i} :=
  ⟨realizeDNF, realizeDNF_map, eval_realizeDNF⟩

/-- Change normal form directly, without constructing a tree. -/
def cnfDNF : Comparison conjunctive.{u,i} disjunctive.{u,i} :=
  ⟨distribute, distribute_map, evalDNF_distribute⟩

def dnfCNF : Comparison disjunctive.{u,i} conjunctive.{u,i} :=
  ⟨distribute, distribute_map, evalCNF_distribute⟩

variable {α β : Type u}

/-- Keep every occurrence by indexing both lists by their positions. -/
def ofLists (xs : List (List α)) : Form.{u,i} α :=
  Family.ofList (xs.map Family.ofList)

theorem ofLists_map (f : α → β) (xs : List (List α)) :
    ofLists.{u,i} (xs.map (List.map f)) = map f (ofLists xs) := by
  unfold ofLists map
  rw [← Family.ofList_map, List.map_map, List.map_map]
  simp only [Function.comp_def, Family.ofList_map]

theorem ofLists_injective : Function.Injective (ofLists : List (List α) → Form.{u,i} α) :=
  Family.ofList_injective.comp Family.ofList_injective.list_map

theorem evalCNF_ofLists (p : α → Prop) (xs : Fragments.CNF α) :
    evalCNF p (ofLists.{u,i} xs) ↔ Fragments.CNF.eval p xs := by
  refine (listFamilyConjunction.{_,i}.satisfaction (Family.any p) (xs.map Family.ofList)).trans ?_
  change (∀ ys ∈ xs.map Family.ofList, Family.any p ys) ↔ _
  simp [Fragments.CNF.eval, Fragments.all, show ∀ ys, Family.any p (Family.ofList.{u,i} ys) ↔
    Fragments.any p ys from listFamilyDisjunction.satisfaction p]

theorem evalDNF_ofLists (p : α → Prop) (xs : Fragments.DNF α) :
    evalDNF p (ofLists.{u,i} xs) ↔ Fragments.DNF.eval p xs := by
  refine (listFamilyDisjunction.{_,i}.satisfaction (Family.all p) (xs.map Family.ofList)).trans ?_
  change (∃ ys ∈ xs.map Family.ofList, Family.all p ys) ↔ _
  simp [Fragments.DNF.eval, Fragments.any, show ∀ ys, Family.all p (Family.ofList.{u,i} ys) ↔
    Fragments.all p ys from listFamilyConjunction.satisfaction p]

def finiteCNF : Comparison (ofFragment Fragments.cnf.{u}) conjunctive.{u,i} :=
  ⟨ofLists, ofLists_map, evalCNF_ofLists⟩

def finiteDNF : Comparison (ofFragment Fragments.dnf.{u}) disjunctive.{u,i} :=
  ⟨ofLists, ofLists_map, evalDNF_ofLists⟩

/-- Normalizing before or after embedding a finite positive formula gives
the same truth value. The two paths can build different index types. -/
theorem eval_cnf_ofPositive (p : α → Prop) (t : Fragments.Positive α) :
    evalCNF p (cnf (Tree.ofPositive.{u,i} t)) ↔ evalCNF p (ofLists.{u,i} t.toCNF) := by
  rw [eval_cnf, Tree.eval_ofPositive, evalCNF_ofLists, Fragments.Positive.eval_toCNF]

theorem eval_dnf_ofPositive (p : α → Prop) (t : Fragments.Positive α) :
    evalDNF p (dnf (Tree.ofPositive.{u,i} t)) ↔ evalDNF p (ofLists.{u,i} t.toDNF) := by
  rw [eval_dnf, Tree.eval_ofPositive, evalDNF_ofLists, Fragments.Positive.eval_toDNF]

end Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm
