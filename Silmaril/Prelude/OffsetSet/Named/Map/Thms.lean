module

public import Silmaril.Prelude.OffsetSet.Named.Defs

/-! # Row maps and changes of label -/

@[expose] public section

namespace Silmaril.OffsetSet.Named

variable {L M N : Type*}

theorem listRows_map (f : Row L → Row M) (xs : List (Row L)) :
    listRows (xs.map f) = f '' listRows xs :=
  Set.ext fun _ => List.mem_map

/-- A general row map may change both label and span. -/
def Finite.map (f : Row L → Row M) : Finite L → Finite M :=
  Quot.map (List.map f) fun _ _ h => by rw [listRows_map, listRows_map, h]

@[simp] theorem Finite.map_ofList (f : Row L → Row M) (xs : List (Row L)) :
    (ofList xs).map f = ofList (xs.map f) := rfl

@[simp] theorem Finite.members_map (f : Row L → Row M) (x : Finite L) :
    (x.map f).members = f '' x.members :=
  Quot.inductionOn x (listRows_map f)

theorem Finite.map_id (x : Finite L) : x.map id = x :=
  ext (by rw [members_map, Set.image_id])

theorem Finite.map_comp (f : Row L → Row M) (g : Row M → Row N) (x : Finite L) :
    (x.map f).map g = x.map (g ∘ f) :=
  ext (by rw [members_map, members_map, members_map, Set.image_comp])

theorem Finite.map_injective {f : Row L → Row M} (hf : Function.Injective f) :
    Function.Injective (Finite.map f) := fun _ _ h =>
  ext (Set.image_injective.mpr hf (by simpa only [members_map] using congrArg members h))

/-- An arbitrary transformation of a disjoint layout must certify ownership anew. -/
def Disjoint.map (f : Row L → Row M) (x : Disjoint L) (h : Owns (f '' x.val.members)) :
    Disjoint M :=
  ⟨x.val.map f, (Finite.members_map f x.val).symm ▸ h⟩

def rowMap (f : L → M) (p : Row L) : Row M := (f p.1, p.2)

def relabel (f : L → M) (A : Set (Row L)) : Set (Row M) := rowMap f '' A

theorem relabel_id (A : Set (Row L)) : relabel id A = A := Set.image_id A

theorem relabel_comp (f : L → M) (g : M → N) (A : Set (Row L)) :
    relabel g (relabel f A) = relabel (g ∘ f) A := Set.image_image _ _ _

theorem erase_eq_image (A : Set (Row L)) : erase A = Prod.snd '' A :=
  Set.ext fun _ => ⟨fun ⟨l, h⟩ => ⟨(l, _), h, rfl⟩,
    fun ⟨p, h, e⟩ => ⟨p.1, e ▸ h⟩⟩

@[simp] theorem erase_relabel (f : L → M) (A : Set (Row L)) :
    erase (relabel f A) = erase A := by
  rw [erase_eq_image, erase_eq_image, relabel, Set.image_image]
  rfl

theorem Owns.relabel {A : Set (Row L)} (h : Owns A) (f : L → M) :
    Owns (relabel f A) := by
  rintro _ _ i ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ip iq
  exact congrArg (rowMap f) (h hp hq ip iq)

def Finite.relabel (f : L → M) (x : Finite L) : Finite M := x.map (rowMap f)

@[simp] theorem Finite.members_relabel (f : L → M) (x : Finite L) :
    (x.relabel f).members = Named.relabel f x.members := x.members_map (rowMap f)

@[simp] theorem Finite.sorted_relabel (f : L → M) (x : Finite L) :
    (x.relabel f).sorted = x.sorted :=
  Sorted.ext (by rw [offsets_sorted, offsets_sorted, members_relabel, erase_relabel])

def Disjoint.relabel (f : L → M) (x : Disjoint L) : Disjoint M :=
  x.map (rowMap f) (Owns.relabel x.owns f)

end Silmaril.OffsetSet.Named
