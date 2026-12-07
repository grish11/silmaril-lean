module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Bags.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.FiniteSets.Thms
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Functions.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.Bags

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

namespace Graph

variable {g h : Graph.{u}} {x y : Value.{u}}

/-! ### `CopiesIn` and positive multiplicities -/

theorem copies_of_relates (hr : g.relates x y) : g.copies x = y :=
  BagProofs.copies_of_relates hr

/-- An absent member has no copies, including in a graph that is not a bag. -/
theorem copies_of_not_mem (hx : ¬ g.domain.mem x) : g.copies x = .integer 0 :=
  BagProofs.copies_of_not_mem hx

theorem count_of_not_mem (hx : ¬ g.domain.mem x) : g.count x = 0 :=
  BagProofs.count_of_not_mem hx

theorem IsBag.copies (hg : g.IsBag) (x : Value.{u}) : g.copies x = .integer (g.count x) :=
  BagProofs.copies_of_bag hg x

theorem IsBag.count_pos (hg : g.IsBag) (hx : g.domain.mem x) : 0 < g.count x :=
  BagProofs.count_pos hg hx

/-! ### `SetToBag` -/

@[simp] theorem domain_setToBag (s : SetData.{u}) : (setToBag s).domain = s := by
  simp [setToBag]

theorem isBag_setToBag (s : SetData.{u}) : (setToBag s).IsBag :=
  BagProofs.isBag_setToBag s

open Classical in
theorem count_setToBag (s : SetData.{u}) (x : Value.{u}) :
    (setToBag s).count x = if s.mem x then 1 else 0 :=
  BagProofs.count_setToBag s x

/-! ### `(+)` -/

@[simp] theorem domain_bagSum (numeric : Unspecified.{u}) (g h : Graph.{u}) :
    (bagSum numeric g h).domain = g.domain.union h.domain := by
  simp [bagSum]

theorem IsBag.bagSum (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    (Graph.bagSum numeric g h).IsBag :=
  BagProofs.isBag_bagSum numeric hg hh

/-- Counts add pointwise, so a member of both operands is counted twice. -/
theorem count_bagSum (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) (x : Value.{u}) :
    (bagSum numeric g h).count x = g.count x + h.count x :=
  BagProofs.count_bagSum numeric hg hh x

/-! ### Extensionality -/

/-- A bag's domain is exactly its set of keys with a positive count. -/
theorem IsBag.count_pos_iff (hg : g.IsBag) : 0 < g.count x ↔ g.domain.mem x :=
  BagProofs.count_pos_iff hg

/-- Bags with the same counts are equal. -/
theorem IsBag.ext (hg : g.IsBag) (hh : h.IsBag) (hc : ∀ x, g.count x = h.count x) : g = h :=
  BagProofs.bag_ext hg hh hc

/-! ### `IsABag` -/

theorem _root_.Silmaril.Logic.Temporal.TLA.Data.Tagged.SetData.mem_positiveCounts
    (numeric : Unspecified.{u}) {v : Value.{u}} :
    (SetData.positiveCounts numeric).mem v ↔ ∃ n : Nat, 0 < n ∧ v = .integer n :=
  BagProofs.mem_positiveCounts numeric

/-- The pinned body `B \in [DOMAIN B -> {n \in Nat : n > 0}]` holds of a graph
exactly when it is a bag, for every `numeric` policy. -/
theorem isBag_iff_mem_functionSet (numeric : Unspecified.{u}) :
    g.IsBag ↔ (g.domain.functionSet (SetData.positiveCounts numeric)).mem (.function g) :=
  BagProofs.isBag_iff_mem_functionSet numeric

/-! ### `(-)` -/

/-- Only keys of the left operand remain, for arbitrary graphs. -/
theorem domain_bagDiff_subset (numeric : Unspecified.{u}) (g h : Graph.{u}) :
    (bagDiff numeric g h).domain.subset g.domain :=
  fun x hx => by
    simp only [bagDiff, domain_ofFn, SetData.mem_sep] at hx
    exact hx.1

/-- A key remains exactly when the right operand has fewer copies of it. -/
theorem mem_domain_bagDiff (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    (bagDiff numeric g h).domain.mem x ↔ h.count x < g.count x :=
  BagProofs.mem_domain_bagDiff numeric hg hh

/-- Counts subtract pointwise, truncated at zero. -/
theorem count_bagDiff (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) (x : Value.{u}) :
    (bagDiff numeric g h).count x = g.count x - h.count x :=
  BagProofs.count_bagDiff numeric hg hh x

theorem IsBag.bagDiff (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    (Graph.bagDiff numeric g h).IsBag :=
  BagProofs.isBag_bagDiff numeric hg hh

/-- A key with at least as many copies on the right is eliminated. -/
theorem not_mem_bagDiff_of_le (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag)
    (hle : g.count x ≤ h.count x) : ¬ (bagDiff numeric g h).domain.mem x := by
  rw [mem_domain_bagDiff numeric hg hh]
  omega

/-- A key absent from the right operand keeps its count. -/
theorem count_bagDiff_of_not_mem (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag)
    (hx : ¬ h.domain.mem x) : (bagDiff numeric g h).count x = g.count x := by
  rw [count_bagDiff numeric hg hh, count_of_not_mem hx, Nat.sub_zero]

/-- `(B1 (+) B2) (-) B2 = B1` on bags. -/
theorem bagDiff_bagSum (numeric numeric' : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    bagDiff numeric (bagSum numeric' g h) h = g :=
  ((hg.bagSum numeric' hh).bagDiff numeric hh).ext hg fun x => by
    rw [count_bagDiff numeric (hg.bagSum numeric' hh) hh, count_bagSum numeric' hg hh, Nat.add_sub_cancel]

/-- `B (-) B = EmptyBag` on bags. -/
theorem bagDiff_self (numeric : Unspecified.{u}) (hg : g.IsBag) :
    bagDiff numeric g g = setToBag SetData.empty :=
  (hg.bagDiff numeric hg).ext (isBag_setToBag _) fun x => by
    rw [count_bagDiff numeric hg hg, Nat.sub_self, count_setToBag]
    simp [SetData.empty, SetData.mem]

/-! ### `\sqsubseteq` -/

/-- On bags the pinned body states that every count is at most the right count. -/
theorem subbag_iff (numeric : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    Subbag numeric g h ↔ ∀ x, g.count x ≤ h.count x :=
  BagProofs.subbag_iff numeric hg hh

theorem subbag_bagDiff (numeric numeric' : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    Subbag numeric (bagDiff numeric' g h) g :=
  (subbag_iff numeric (hg.bagDiff numeric' hh) hg).mpr fun x => by
    rw [count_bagDiff numeric' hg hh]
    exact Nat.sub_le _ _

theorem subbag_bagSum (numeric numeric' : Unspecified.{u}) (hg : g.IsBag) (hh : h.IsBag) :
    Subbag numeric g (bagSum numeric' g h) :=
  (subbag_iff numeric hg (hg.bagSum numeric' hh)).mpr fun x => by
    rw [count_bagSum numeric' hg hh]
    exact Nat.le_add_right _ _

theorem Subbag.antisymm {numeric : Unspecified.{u}} (hg : g.IsBag) (hh : h.IsBag)
    (gh : Subbag numeric g h) (hg' : Subbag numeric h g) : g = h :=
  hg.ext hh fun x =>
    Nat.le_antisymm ((subbag_iff numeric hg hh).mp gh x) ((subbag_iff numeric hh hg).mp hg' x)

/-! ### `BagCardinality` -/

theorem bagCardinality_of_bag (hg : g.IsBag) (hfin : g.domain.Finite) :
    g.bagCardinality = some (g.partialCount g.domain) :=
  BagProofs.bagCardinality_of_bag hg hfin

theorem bagCardinality_of_infinite (hfin : ¬ g.domain.Finite) : g.bagCardinality = none := by
  simp [bagCardinality, hfin]

theorem bagCardinality_of_not_bag (hg : ¬ g.IsBag) : g.bagCardinality = none := by
  simp [bagCardinality, hg]

theorem bagCardinality_setToBag {s : SetData.{u}} (hs : s.Finite) :
    (setToBag s).bagCardinality = s.cardinality :=
  BagProofs.bagCardinality_setToBag hs

/-- `EmptyBag == SetToBag({})` has cardinality zero. -/
theorem bagCardinality_emptyBag : (setToBag SetData.empty.{u}).bagCardinality = some 0 := by
  rw [bagCardinality_setToBag (s := SetData.empty) (SetData.finite_enum []), SetData.cardinality_empty]

theorem bagCardinality_bagSum (numeric : Unspecified.{u}) {a b : Nat}
    (hg : g.bagCardinality = some a) (hh : h.bagCardinality = some b) :
    (bagSum numeric g h).bagCardinality = some (a + b) :=
  BagProofs.bagCardinality_bagSum numeric hg hh

open Classical in
/-- `partialCount` satisfies the `DSum` recursion of the pinned `Sum` body on
every finite set. Any fixed choice policy gives the same total. -/
theorem partialCount_reference (choice : Data.ChoicePolicy Value.{u}) (g : Graph.{u})
    {s : SetData.{u}} (hs : s.Finite) :
    g.partialCount s = if s = SetData.empty then 0 else
      g.count (choice.choose s.mem) + g.partialCount (s.diff (SetData.enum [choice.choose s.mem])) :=
  BagProofs.partialCount_reference choice g hs

open Classical in
/-- Every solution of the `DSum` recursion on the subsets of a finite domain
has the value `partialCount` on that domain. -/
theorem partialCount_unique (choice : Data.ChoicePolicy Value.{u}) (g : Graph.{u})
    {s : SetData.{u}} (hs : s.Finite) (d : SetData.{u} → Nat)
    (hd : ∀ t, t.subset s → d t = if t = SetData.empty then 0 else
      g.count (choice.choose t.mem) + d (t.diff (SetData.enum [choice.choose t.mem]))) :
    d s = g.partialCount s :=
  BagProofs.partialCount_unique choice g hs d hd

end Graph

namespace Value

variable (invalid : BagPolicy.{u}) {v : Value.{u}}

theorem bagCardinality_function {g : Graph.{u}} {n : Nat} (h : g.bagCardinality = some n) :
    bagCardinality invalid (function g) = integer (Int.ofNat n) := by
  simp [bagCardinality, h]

theorem bagCardinality_undefined {g : Graph.{u}} (h : g.bagCardinality = none) :
    bagCardinality invalid (function g) = invalid .bagCardinality (function g) := by
  simp [bagCardinality, h]

theorem bagCardinality_nonfunction (h : v.asFunction = none) :
    bagCardinality invalid v = invalid .bagCardinality v := by
  simp [bagCardinality, h]

end Value

end Silmaril.Logic.Temporal.TLA.Data.Tagged
