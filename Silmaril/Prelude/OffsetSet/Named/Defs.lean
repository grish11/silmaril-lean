module

public import Silmaril.Prelude.OffsetSet.Thms

/-! # Offset sets with arbitrary labels

A label may be a name, an optional name or either paired with a tag.
Rows remember their whole span, including zero-width markers.
-/

@[expose] public section

namespace Silmaril.OffsetSet.Named

universe u v
variable {L : Type u} {H : Type v}

abbrev Row (L : Type u) := L × Span
abbrev OptionalRow (ι : Type u) := Row (Option ι)
abbrev TaggedRow (ι : Type u) (τ : Type v) := Row (ι × τ)
abbrev OptionalTaggedRow (ι : Type u) (τ : Type v) := Row (Option ι × τ)

def erase (A : Set (Row L)) : Set Span := {s | ∃ l, (l, s) ∈ A}

/-- Each covered byte determines one whole row. Empty spans own no bytes. -/
def Owns (A : Set (Row L)) : Prop :=
  ∀ {p q : Row L} {i : Nat}, p ∈ A → q ∈ A → i ∈ bytes p.2 → i ∈ bytes q.2 → p = q

/-- A separate constraint on names, including names of zero-width fields.
Anonymous rows impose no constraint, even if they carry tags. -/
class UniqueNames {ι : Type v} (name : L → Option ι) (A : Set (Row L)) : Prop where
  unique : ∀ {p q : Row L} {n : ι}, p ∈ A → q ∈ A →
    name p.1 = some n → name q.1 = some n → p = q

/-- The extra condition needed to recover row ownership from disjoint spans. -/
def UniquePositiveLabels (A : Set (Row L)) : Prop :=
  ∀ {l k : L} {s : Span}, (l, s) ∈ A → (k, s) ∈ A → 0 < s.length → l = k

theorem Owns.disjoint {A : Set (Row L)} (h : Owns A) : PairwiseDisjoint (erase A) :=
  ⟨fun ⟨_, hp⟩ ⟨_, hq⟩ i j => congrArg Prod.snd (h hp hq i j)⟩

def listRows (xs : List (Row L)) : Set (Row L) := {p | p ∈ xs}

theorem erase_listRows (xs : List (Row L)) : erase (listRows xs) = offsets (xs.map Prod.snd) :=
  Set.ext fun s => ⟨fun ⟨l, h⟩ => List.mem_map.mpr ⟨(l, s), h, rfl⟩,
    fun h => let ⟨⟨l, _⟩, hp, e⟩ := List.mem_map.mp h
             ⟨l, e ▸ hp⟩⟩

/-- Extensional finite sets. Only the erased spans are compared or sorted. -/
def Finite (L : Type u) := Quot (fun xs ys : List (Row L) => listRows xs = listRows ys)

namespace Finite

def ofList (xs : List (Row L)) : Finite L := Quot.mk _ xs

def members : Finite L → Set (Row L) := Quot.lift listRows fun _ _ e => e

theorem ext {x y : Finite L} (e : x.members = y.members) : x = y := by
  induction x using Quot.inductionOn
  induction y using Quot.inductionOn
  exact Quot.sound e

def sorted : Finite L → Sorted :=
  Quot.lift (fun xs => normalize (xs.map Prod.snd)) fun xs ys e =>
    Sorted.ext (by rw [offsets_normalize, offsets_normalize, ← erase_listRows, ← erase_listRows, e])

theorem offsets_sorted (x : Finite L) : offsets x.sorted = erase x.members :=
  Quot.inductionOn x fun xs => (offsets_normalize _).trans (erase_listRows xs).symm

end Finite

structure Disjoint (L : Type u) where
  val : Finite L
  owns : Owns val.members

def Disjoint.ofList (xs : List (Row L)) (h : Owns (listRows xs)) : Disjoint L :=
  ⟨Finite.ofList xs, h⟩

/-- A carrier selects one label type and one compatible unlabelled interpretation. -/
class HasRows (L : outParam (Type u)) (H : Type v) extends HasOffsets H where
  rows : H → Set (Row L)
  erase_rows : ∀ x, erase (rows x) = offsets x

export HasRows (rows erase_rows)

class HasFiniteRows (L : outParam (Type u)) (H : Type v)
    extends HasFiniteOffsets H, HasRows L H where
  toFinite : H → Finite L
  members_toFinite : ∀ x, (toFinite x).members = rows x

export HasFiniteRows (toFinite members_toFinite)

class HasDisjointRows (L : outParam (Type u)) (H : Type v) extends HasFiniteRows L H where
  owns : ∀ x : H, Owns (rows x)

instance [HasDisjointRows L H] : HasDisjointOffsets H where
  disjoint x := (Owns.disjoint (HasDisjointRows.owns x)).congr (erase_rows x)

def toNamedDisjoint [HasDisjointRows L H] (x : H) : Disjoint L :=
  ⟨toFinite x, (members_toFinite x).symm ▸ HasDisjointRows.owns x⟩

@[instance_reducible] def HasRows.ofFn (f : H → Set (Row L)) : HasRows L H where
  offsets x := erase (f x)
  rows := f
  erase_rows _ := rfl

@[instance_reducible] def HasFiniteRows.ofFn (f : H → Finite L) : HasFiniteRows L H where
  toHasFiniteOffsets := HasFiniteOffsets.ofFn fun x => (f x).sorted
  rows x := (f x).members
  erase_rows x := (Finite.offsets_sorted (f x)).symm
  toFinite := f
  members_toFinite _ := rfl

@[instance_reducible] def HasDisjointRows.ofFn (f : H → Disjoint L) : HasDisjointRows L H where
  toHasFiniteRows := HasFiniteRows.ofFn fun x => (f x).val
  owns x := (f x).owns

/-- Enrich an existing interpretation by proving exact erasure. -/
@[instance_reducible] def HasRows.withOffsets [HasOffsets H] (f : H → Set (Row L))
    (e : ∀ x, erase (f x) = offsets x) : HasRows L H where
  rows := f
  erase_rows := e

@[instance_reducible] def HasFiniteRows.withOffsets [HasFiniteOffsets H] (f : H → Finite L)
    (e : ∀ x, erase (f x).members = offsets x) : HasFiniteRows L H where
  rows x := (f x).members
  erase_rows := e
  toFinite := f
  members_toFinite _ := rfl

@[instance_reducible] def HasDisjointRows.withOffsets [HasFiniteOffsets H] (f : H → Disjoint L)
    (e : ∀ x, erase (f x).val.members = offsets x) : HasDisjointRows L H where
  toHasFiniteRows := HasFiniteRows.withOffsets (fun x => (f x).val) e
  owns x := (f x).owns

instance : HasRows L (Set (Row L)) := HasRows.ofFn id
instance : HasFiniteRows L (Finite L) := HasFiniteRows.ofFn id
instance : HasFiniteRows L (List (Row L)) := HasFiniteRows.ofFn Finite.ofList
instance : HasDisjointRows L (Disjoint L) := HasDisjointRows.ofFn id

/-- Sufficient check requiring no operations on labels. Even a repeated
identical positive row fails the check. The proof constructor accepts it. -/
def separate (a b : Span) : Prop :=
  a.length = 0 ∨ b.length = 0 ∨ a.stop ≤ b.start ∨ b.stop ≤ a.start

instance : DecidableRel separate := fun _ _ => by unfold separate; infer_instance

def checkDisjoint (xs : List (Row L)) : Bool :=
  decide ((xs.map Prod.snd).Pairwise separate)

end Silmaril.OffsetSet.Named
