module

public import Silmaril.Logic.Fragments.Thms
public import Mathlib.Data.Finset.Union

/-! # Finite conjunction and disjunction

Lists retain order and repetitions. Finsets identify lists with the same members,
so renaming uses direct image even when atoms collide. Only the operations that
construct finsets need a decision procedure for equality. The bundled maps use
classical equality to work over arbitrary sentence types.
-/

@[expose] public section
namespace Silmaril.Logic.Fragments

universe u
variable {A B : Type u}

/-- Interpret each inner sentence as an atom of the outer fragment. -/
def Fragment.nest (outer inner : Fragment.{u}) : Fragment.{u} where
  Form A := outer.Form (inner.Form A)
  map f := outer.map (inner.map f)
  eval V := outer.eval (inner.eval V)
  map_id p := by rw [show inner.map id = id from funext inner.map_id, outer.map_id]
  map_comp f g p := by
    rw [show inner.map (g ∘ f) = inner.map g ∘ inner.map f from funext (inner.map_comp f g),
      outer.map_comp]
  satisfaction f V p := by
    rw [outer.satisfaction, show inner.eval V ∘ inner.map f = inner.eval (V ∘ f) from
      funext fun q => propext (inner.satisfaction f V q)]

/-- Translate at both levels, interpreting the translated inner formulas as atoms. -/
def Translation.nest {F G H K : Fragment.{u}} (t : Translation F G) (s : Translation H K) :
    Translation (F.nest H) (G.nest K) where
  translate p := t.translate (F.map s.translate p)
  natural f p := by
    change F.Form (H.Form _) at p
    simp only [Fragment.nest, ← t.natural, ← F.map_comp]
    rw [show s.translate ∘ H.map f = K.map f ∘ s.translate from funext (s.natural f)]
  satisfaction V p := by
    change F.Form (H.Form _) at p
    simp only [Fragment.nest, t.satisfaction, F.satisfaction]
    rw [show K.eval V ∘ s.translate = H.eval V from funext fun q => propext (s.satisfaction V q)]

@[simp] theorem all_singleton (V : A → Prop) (a : A) : all V [a] ↔ V a := by simp [all]
@[simp] theorem any_singleton (V : A → Prop) (a : A) : any V [a] ↔ V a := by simp [any]

def atomConjunction : Translation base conjunctions :=
  ⟨fun a => [a], fun _ _ => rfl, all_singleton⟩

def atomDisjunction : Translation base disjunctions :=
  ⟨fun a => [a], fun _ _ => rfl, any_singleton⟩

theorem all_flatten (V : A → Prop) (xss : List (List A)) :
    all V xss.flatten ↔ all (all V) xss := by
  simp only [all, List.mem_flatten]
  exact ⟨fun h s hs a ha => h a ⟨s, hs, ha⟩, fun h a ⟨s, hs, ha⟩ => h s hs a ha⟩

theorem any_flatten (V : A → Prop) (xss : List (List A)) :
    any V xss.flatten ↔ any (any V) xss := by
  simp only [any, List.mem_flatten]
  exact ⟨fun ⟨a, ⟨s, hs, ha⟩, hv⟩ => ⟨s, hs, a, ha, hv⟩,
    fun ⟨s, hs, a, ha, hv⟩ => ⟨a, ⟨s, hs, ha⟩, hv⟩⟩

def flattenConjunction : Translation (conjunctions.nest conjunctions) conjunctions :=
  ⟨List.flatten, fun _ _ => List.map_flatten.symm, all_flatten⟩

def flattenDisjunction : Translation (disjunctions.nest disjunctions) disjunctions :=
  ⟨List.flatten, fun _ _ => List.map_flatten.symm, any_flatten⟩

/-- The other unit and associativity laws are `List.flatten_singleton` and
`List.flatten_flatten`. They apply to both list fragments. -/
theorem flatten_map_singletons (xs : List A) : (xs.map fun a => [a]).flatten = xs := by
  induction xs <;> simp_all

def finsetAll (V : A → Prop) (s : Finset A) : Prop := ∀ a ∈ s, V a
def finsetAny (V : A → Prop) (s : Finset A) : Prop := ∃ a ∈ s, V a

@[simp] theorem finsetAll_empty (V : A → Prop) : finsetAll V ∅ := by simp [finsetAll]
@[simp] theorem finsetAny_empty (V : A → Prop) : ¬ finsetAny V ∅ := by simp [finsetAny]

theorem finsetAll_image [DecidableEq B] (f : A → B) (V : B → Prop) (s : Finset A) :
    finsetAll V (s.image f) ↔ finsetAll (V ∘ f) s := by simp [finsetAll]

theorem finsetAny_image [DecidableEq B] (f : A → B) (V : B → Prop) (s : Finset A) :
    finsetAny V (s.image f) ↔ finsetAny (V ∘ f) s := by simp [finsetAny]

theorem finsetAll_toFinset [DecidableEq A] (V : A → Prop) (xs : List A) :
    finsetAll V xs.toFinset ↔ all V xs := by simp [finsetAll, all]

theorem finsetAny_toFinset [DecidableEq A] (V : A → Prop) (xs : List A) :
    finsetAny V xs.toFinset ↔ any V xs := by simp [finsetAny, any]

/-- Every finset has a positive representative. No natural choice of ordering
is required for this semantic comparison. -/
theorem conjunction_toList (V : A → Prop) (s : Finset A) :
    (conjunction s.toList).eval V ↔ finsetAll V s := by
  simp [conjunction_satisfaction, all, finsetAll]

theorem disjunction_toList (V : A → Prop) (s : Finset A) :
    (disjunction s.toList).eval V ↔ finsetAny V s := by
  simp [disjunction_satisfaction, any, finsetAny]

theorem finsetAll_biUnion [DecidableEq A] (V : A → Prop) (ss : Finset (Finset A)) :
    finsetAll V (ss.biUnion id) ↔ finsetAll (finsetAll V) ss := by
  simp only [finsetAll, Finset.mem_biUnion, id_eq]
  exact ⟨fun h s hs a ha => h a ⟨s, hs, ha⟩, fun h a ⟨s, hs, ha⟩ => h s hs a ha⟩

theorem finsetAny_biUnion [DecidableEq A] (V : A → Prop) (ss : Finset (Finset A)) :
    finsetAny V (ss.biUnion id) ↔ finsetAny (finsetAny V) ss := by
  simp only [finsetAny, Finset.mem_biUnion, id_eq]
  exact ⟨fun ⟨a, ⟨s, hs, ha⟩, hv⟩ => ⟨s, hs, a, ha, hv⟩,
    fun ⟨s, hs, a, ha, hv⟩ => ⟨a, ⟨s, hs, ha⟩, hv⟩⟩

/-- List flattening descends to union when both levels forget order and multiplicity. -/
theorem flatten_toFinset [DecidableEq A] (xss : List (List A)) :
    xss.flatten.toFinset = (xss.map List.toFinset).toFinset.biUnion id := by
  ext a
  simp

noncomputable section
open scoped Classical

def finsetConjunctions : Fragment.{u} :=
  ⟨Finset, Finset.image, finsetAll, fun _ => Finset.image_id,
    fun _ _ _ => Finset.image_comp, finsetAll_image⟩

def finsetDisjunctions : Fragment.{u} :=
  ⟨Finset, Finset.image, finsetAny, fun _ => Finset.image_id,
    fun _ _ _ => Finset.image_comp, finsetAny_image⟩

theorem toFinset_natural [DecidableEq A] [DecidableEq B] (f : A → B) (xs : List A) :
    (xs.map f).toFinset = xs.toFinset.image f := by ext; simp

def conjunctionFinset : Translation conjunctions finsetConjunctions :=
  ⟨List.toFinset, toFinset_natural, finsetAll_toFinset⟩

def disjunctionFinset : Translation disjunctions finsetDisjunctions :=
  ⟨List.toFinset, toFinset_natural, finsetAny_toFinset⟩

def atomFinsetConjunction : Translation base finsetConjunctions :=
  atomConjunction.comp conjunctionFinset

def atomFinsetDisjunction : Translation base finsetDisjunctions :=
  atomDisjunction.comp disjunctionFinset

theorem biUnion_natural [DecidableEq A] [DecidableEq B] [nested : DecidableEq (Finset B)]
    (f : A → B) (ss : Finset (Finset A)) :
    (ss.image (Finset.image f)).biUnion id = (ss.biUnion id).image f := by
  rw [Finset.image_biUnion, Finset.biUnion_image]
  rfl

def flattenFinsetConjunction :
    Translation (finsetConjunctions.nest finsetConjunctions) finsetConjunctions :=
  ⟨fun ss => Finset.biUnion ss id,
    biUnion_natural (nested := Classical.decEq _), finsetAll_biUnion⟩

def flattenFinsetDisjunction :
    Translation (finsetDisjunctions.nest finsetDisjunctions) finsetDisjunctions :=
  ⟨fun ss => Finset.biUnion ss id,
    biUnion_natural (nested := Classical.decEq _), finsetAny_biUnion⟩

/-- Together with `Finset.singleton_biUnion`, both singleton unit laws. -/
theorem biUnion_image_singletons [DecidableEq A] [DecidableEq (Finset A)] (s : Finset A) :
    (s.image fun a => ({a} : Finset A)).biUnion id = s := by
  rw [Finset.image_biUnion]
  exact Finset.biUnion_singleton_eq_self

theorem biUnion_assoc [DecidableEq A] [DecidableEq (Finset A)] (sss : Finset (Finset (Finset A))) :
    (sss.biUnion id).biUnion id = (sss.image fun ss => ss.biUnion id).biUnion id := by
  rw [Finset.biUnion_biUnion, Finset.image_biUnion]
  rfl

end
end Silmaril.Logic.Fragments
