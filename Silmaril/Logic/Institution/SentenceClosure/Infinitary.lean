module

public import Silmaril.Logic.Institution.SentenceClosure.Basic
public import Silmaril.Logic.Institution.SetSentences.Defs
public import Mathlib.Data.Set.Lattice.Image

/-!
# Homogeneous infinitary connectives

Direct image forgets repetitions. Indexed families keep every position and
rename by postcomposition. Taking the range respects renaming even when
different atoms acquire the same name. Reindexing can change the family
itself. Surjections preserve its range and hence both readings.
-/

@[expose] public section
namespace Silmaril.Logic.Institution.SentenceClosure
universe u v w i j k
variable {α : Type u} {β : Type v} {γ : Type w}

def setAll (p : α → Prop) (s : Set α) : Prop := ∀ a ∈ s, p a
def setAny (p : α → Prop) (s : Set α) : Prop := ∃ a ∈ s, p a

theorem setAll_image (f : α → β) (p : β → Prop) (s : Set α) :
    setAll p (f '' s) ↔ setAll (p ∘ f) s := Set.forall_mem_image

theorem setAny_image (f : α → β) (p : β → Prop) (s : Set α) :
    setAny p (f '' s) ↔ setAny (p ∘ f) s := Set.exists_mem_image

@[simp] theorem setAll_empty (p : α → Prop) : setAll p ∅ := by simp [setAll]
@[simp] theorem setAny_empty (p : α → Prop) : ¬ setAny p ∅ := by simp [setAny]

@[simp] theorem setAll_singleton (p : α → Prop) (a : α) : setAll p {a} ↔ p a := by
  simp [setAll]

@[simp] theorem setAny_singleton (p : α → Prop) (a : α) : setAny p {a} ↔ p a := by
  simp [setAny]

theorem setAll_sUnion (p : α → Prop) (s : Set (Set α)) :
    setAll p (⋃₀ s) ↔ setAll (setAll p) s :=
  ⟨fun h t ht a ha => h a ⟨t, ht, ha⟩, fun h a ⟨t, ht, ha⟩ => h t ht a ha⟩

theorem setAny_sUnion (p : α → Prop) (s : Set (Set α)) :
    setAny p (⋃₀ s) ↔ setAny (setAny p) s :=
  ⟨fun ⟨a, ⟨t, ht, ha⟩, hp⟩ => ⟨t, ht, a, ha, hp⟩,
   fun ⟨t, ht, a, ha, hp⟩ => ⟨a, ⟨t, ht, ha⟩, hp⟩⟩

/-- The two levels of set union associate as sets. Naturality and the
outer singleton unit are Mathlib's `Set.image_sUnion` and `Set.sUnion_singleton`. -/
theorem sUnion_assoc (s : Set (Set (Set α))) :
    ⋃₀ (⋃₀ s) = ⋃₀ (Set.sUnion '' s) := by
  ext a
  simp only [Set.mem_sUnion, Set.exists_mem_image]
  aesop

theorem sUnion_singletons (s : Set α) : ⋃₀ ((fun a => {a}) '' s) = s := by
  ext a
  simp

/-- An arbitrary family, with a separate universe for the indexing type. -/
structure Family (α : Type u) : Type (max u (i+1)) where
  Index : Type i
  get : Index → α

namespace Family

def all (p : α → Prop) (x : Family.{u,i} α) : Prop := ∀ n, p (x.get n)
def any (p : α → Prop) (x : Family.{u,i} α) : Prop := ∃ n, p (x.get n)

def map (f : α → β) (x : Family.{u,i} α) : Family.{v,i} β :=
  ⟨x.Index, f ∘ x.get⟩

def reindex (x : Family.{u,i} α) {κ : Type j} (g : κ → x.Index) : Family.{u,j} α :=
  ⟨κ, x.get ∘ g⟩

def range (x : Family.{u,i} α) : Set α := Set.range x.get

/-- Enumerate a set by its subtype. Direct image can shrink that subtype,
so only the range of this representation commutes with arbitrary renamings. -/
def ofSet (s : Set α) : Family.{u,u} α := ⟨s, Subtype.val⟩

@[simp] theorem range_ofSet (s : Set α) : (ofSet s).range = s := by
  ext a
  simp [range, ofSet]

/-- Sending positions to their images is a surjection. It records exactly
how to compare the subtype families when different elements have the same image. -/
def imageIndex (f : α → β) (s : Set α) : s → (f '' s) :=
  fun a => ⟨f a, a, a.property, rfl⟩

theorem imageIndex_surjective (f : α → β) (s : Set α) :
    Function.Surjective (imageIndex f s) := by
  rintro ⟨b, a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

theorem map_ofSet (f : α → β) (s : Set α) :
    map f (ofSet s) = (ofSet (f '' s)).reindex (imageIndex f s) := rfl

def singleton (a : α) : Family.{u,i} α := ⟨PUnit, fun _ => a⟩

@[simp] theorem range_singleton (a : α) :
    (singleton a : Family.{u,i} α).range = {a} := by simp [range, singleton]

@[simp] theorem map_id (x : Family.{u,i} α) : map id x = x := rfl

theorem map_comp (f : α → β) (g : β → γ) (x : Family.{u,i} α) :
    map (g ∘ f) x = map g (map f x) := rfl

theorem all_map (f : α → β) (p : β → Prop) (x : Family.{u,i} α) :
    all p (map f x) ↔ all (p ∘ f) x := Iff.rfl

theorem any_map (f : α → β) (p : β → Prop) (x : Family.{u,i} α) :
    any p (map f x) ↔ any (p ∘ f) x := Iff.rfl

theorem range_map (f : α → β) (x : Family.{u,i} α) :
    (map f x).range = f '' x.range := Set.range_comp f x.get

theorem all_range (p : α → Prop) (x : Family.{u,i} α) :
    setAll p x.range ↔ all p x := Set.forall_mem_range

theorem any_range (p : α → Prop) (x : Family.{u,i} α) :
    setAny p x.range ↔ any p x := by simp [setAny, range, any]

@[simp] theorem all_empty (p : α → Prop) (x : Family.{u,i} α) [IsEmpty x.Index] :
    all p x := fun n => isEmptyElim n

@[simp] theorem any_empty (p : α → Prop) (x : Family.{u,i} α) [IsEmpty x.Index] :
    ¬ any p x := fun ⟨n, _⟩ => isEmptyElim n

variable (x : Family.{u,i} α) {κ : Type j} {η : Type k}

@[simp] theorem reindex_id : x.reindex id = x := rfl

theorem reindex_comp (g : κ → x.Index) (h : η → κ) :
    (x.reindex g).reindex h = x.reindex (g ∘ h) := rfl

theorem map_reindex (f : α → β) (g : κ → x.Index) :
    map f (x.reindex g) = (map f x).reindex g := rfl

theorem range_reindex {g : κ → x.Index} (hg : Function.Surjective g) :
    (x.reindex g).range = x.range := by
  rw [range, reindex, Set.range_comp, hg.range_eq, Set.image_univ, range]

theorem all_reindex (p : α → Prop) {g : κ → x.Index} (hg : Function.Surjective g) :
    all p (x.reindex g) ↔ all p x := by rw [← all_range, range_reindex x hg, all_range]

theorem any_reindex (p : α → Prop) {g : κ → x.Index} (hg : Function.Surjective g) :
    any p (x.reindex g) ↔ any p x := by rw [← any_range, range_reindex x hg, any_range]

/-- Dropping positions preserves universal truth and reflects existential truth. -/
theorem all_reindex_of_all (p : α → Prop) (g : κ → x.Index) (h : all p x) :
    all p (x.reindex g) := fun n => h (g n)

theorem any_of_any_reindex (p : α → Prop) (g : κ → x.Index) (h : any p (x.reindex g)) :
    any p x := h.elim fun n hn => ⟨g n, hn⟩

theorem all_repeat [Nonempty κ] (p : α → Prop) (a : α) :
    all p ⟨κ, fun _ => a⟩ ↔ p a := by simp [all]

theorem any_repeat [Nonempty κ] (p : α → Prop) (a : α) :
    any p ⟨κ, fun _ => a⟩ ↔ p a := by simp [any]

/-- Flatten two homogeneous layers using dependent pairs of positions. -/
def flatten (xs : Family.{_,j} (Family.{u,i} α)) : Family.{u,max i j} α :=
  ⟨Σ n, (xs.get n).Index, fun pos => (xs.get pos.1).get pos.2⟩

variable (xs : Family.{_,j} (Family.{u,i} α))

theorem map_flatten (f : α → β) :
    map f xs.flatten = (map (map f) xs).flatten := rfl

theorem all_flatten (p : α → Prop) : all p xs.flatten ↔ all (all p) xs :=
  ⟨fun h n m => h ⟨n, m⟩, fun h pos => h pos.1 pos.2⟩

theorem any_flatten (p : α → Prop) : any p xs.flatten ↔ any (any p) xs :=
  ⟨fun ⟨pos, h⟩ => ⟨pos.1, pos.2, h⟩, fun ⟨n, m, h⟩ => ⟨⟨n, m⟩, h⟩⟩

theorem range_flatten : xs.flatten.range = ⋃₀ (range '' xs.range) := by
  ext a
  simp only [Set.mem_sUnion, Set.exists_mem_image, range, flatten, Set.mem_range]
  aesop

/-- The singleton laws erase a trivial position. -/
theorem range_flatten_singleton :
    (singleton x : Family.{_,j} _).flatten.range = x.range := by
  rw [range_flatten, range_singleton, Set.image_singleton, Set.sUnion_singleton]

theorem range_flatten_map_singleton :
    (map (singleton : α → Family.{u,j} α) x).flatten.range = x.range := by
  rw [range_flatten, range_map, Set.image_image]
  simp only [range_singleton, sUnion_singletons]

/-- Reassociate the dependent positions before comparing the families.
The two bracketings have different index types. -/
theorem flatten_assoc (xss : Family.{_,k} (Family.{_,j} (Family.{u,i} α))) :
    xss.flatten.flatten =
      (map flatten xss).flatten.reindex
        (fun pos : xss.flatten.flatten.Index => ⟨pos.1.1, pos.1.2, pos.2⟩) := rfl

theorem range_flatten_assoc (xss : Family.{_,k} (Family.{_,j} (Family.{u,i} α))) :
    xss.flatten.flatten.range = (map flatten xss).flatten.range := by
  rw [flatten_assoc]
  refine range_reindex _ ?_
  exact fun pos => ⟨⟨⟨pos.1, pos.2.1⟩, pos.2.2⟩, rfl⟩

end Family

/-! ## Interpreted syntax and comparisons -/

def setConjunctions : Syntax.{u,u} :=
  ⟨Set, Set.image, setAll, Set.image_id, fun f g s => Set.image_comp g f s, setAll_image⟩

def setDisjunctions : Syntax.{u,u} :=
  ⟨Set, Set.image, setAny, Set.image_id, fun f g s => Set.image_comp g f s, setAny_image⟩

/-- The generic lift recovers the existing conjunctive institution. -/
theorem setConjunctions_inst (A : Inst.{v,w,u,i,j}) :
    setConjunctions.inst A = SetSentences.inst A := rfl

def familyConjunctions : Syntax.{u,max u (i+1)} :=
  ⟨Family.{u,i}, Family.map, Family.all, Family.map_id, Family.map_comp, Family.all_map⟩

def familyDisjunctions : Syntax.{u,max u (i+1)} :=
  ⟨Family.{u,i}, Family.map, Family.any, Family.map_id, Family.map_comp, Family.any_map⟩

def atomSetConjunction : Comparison (ofFragment Fragments.base) setConjunctions.{u} :=
  ⟨fun {A} (a : A) => ({a} : Set A), fun _ _ => Set.image_singleton.symm, setAll_singleton⟩

def atomSetDisjunction : Comparison (ofFragment Fragments.base) setDisjunctions.{u} :=
  ⟨fun {A} (a : A) => ({a} : Set A), fun _ _ => Set.image_singleton.symm, setAny_singleton⟩

def atomFamilyConjunction : Comparison (ofFragment Fragments.base) familyConjunctions.{u,i} :=
  ⟨Family.singleton, fun _ _ => rfl, fun p a => Family.all_repeat (κ := PUnit) p a⟩

def atomFamilyDisjunction : Comparison (ofFragment Fragments.base) familyDisjunctions.{u,i} :=
  ⟨Family.singleton, fun _ _ => rfl, fun p a => Family.any_repeat (κ := PUnit) p a⟩

def conjunctionRange : Comparison familyConjunctions.{u,i} setConjunctions :=
  ⟨Family.range, Family.range_map, Family.all_range⟩

def disjunctionRange : Comparison familyDisjunctions.{u,i} setDisjunctions :=
  ⟨Family.range, Family.range_map, Family.any_range⟩

def unionConjunction : Comparison (setConjunctions.comp setConjunctions) setConjunctions.{u} :=
  ⟨Set.sUnion, fun _ _ => Set.image_sUnion.symm, setAll_sUnion⟩

def unionDisjunction : Comparison (setDisjunctions.comp setDisjunctions) setDisjunctions.{u} :=
  ⟨Set.sUnion, fun _ _ => Set.image_sUnion.symm, setAny_sUnion⟩

def flattenConjunction :
    Comparison (familyConjunctions.{u,i}.comp familyConjunctions.{_,j})
      familyConjunctions.{u,max i j} :=
  ⟨Family.flatten, fun _ _ => rfl, fun p xs => Family.all_flatten xs p⟩

def flattenDisjunction :
    Comparison (familyDisjunctions.{u,i}.comp familyDisjunctions.{_,j})
      familyDisjunctions.{u,max i j} :=
  ⟨Family.flatten, fun _ _ => rfl, fun p xs => Family.any_flatten xs p⟩

end Silmaril.Logic.Institution.SentenceClosure
