module

public import Silmaril.Prelude.SQLite.Views.Defs
public import Silmaril.Prelude.SQLite.Thms
public import Silmaril.Prelude.Image.Partial.Thms

/-! # Disjoint SQL projections and the scope of NULL tests -/

@[expose] public section

namespace Silmaril.SQLite

universe u
variable {S : Type u} [SQLite.Image? S] {s : S}

theorem isNull_iff [ValueLike? S] : IsNull s ↔ canon Value? s = none :=
  ⟨fun h => h.only (Silmaril.Canon.image s).mem, fun e => by
    rw [IsNull, ← e]; exact Silmaril.Canon.image s⟩

theorem isNull_iff_noImage [ValueLike? S] [SQLite.Image S] [NullableAgrees S] :
    IsNull s ↔ NoImage Value s :=
  isNull_iff.trans ((NullableAgrees.canon?_eq_none_iff s).trans noImage_iff.symm)

theorem isNull_iff_bare [BareNull S] [UniqueNulls S] :
    IsNull s ↔ s = BareNull.bareNull :=
  ⟨fun h => UniqueNulls.unique h BareNull.isNull, fun e => e.symm ▸ BareNull.isNull⟩

instance : UniqueNulls Number? :=
  ⟨fun h k => (Option.map_eq_none_iff.1 h.mem.symm).trans (Option.map_eq_none_iff.1 k.mem.symm).symm⟩

namespace Kind

theorem select?_eq_some (k : Kind) (v : Value?) (x : k.Payload) :
    k.select? v = some x ↔ v = some (k.tag x) := by
  cases v with
  | none => cases k <;> simp [select?]
  | some v => cases k <;> cases v <;> simp [select?, tag]

instance (k : Kind) [ValueLike? S] : k.Like? S where
  atomic _ := inferInstance
  get? s := k.select? (canon Value? s)
  spec s x := (select?_eq_some k _ x).trans (eq_comm.trans (Silmaril.Canon.spec s _).symm)

instance (k : Kind) [SQLite.Image S] [NullableAgrees S] [k.Image S] : k.OrNull S :=
  ⟨fun s _ h => Image.kind_eq s ((NullableAgrees.some_iff _ _).1 h)⟩

variable {k l : Kind} [k.Like? S] [l.Like? S] {x : k.Payload} {y : l.Payload}

/-- Optional projections cannot both succeed with different tags on an atomic state. -/
theorem kind_eq_of_some (h : k.value? s = some x) (g : l.value? s = some y) :
    k = l := by
  have e := (Like?.atomic (k := k) s).unique ((Like?.spec _ _).1 h) ((Like?.spec _ _).1 g)
  simpa using congrArg Value.kind (Option.some.inj e)

theorem value?_eq_none_of_null (h : IsNull s) : k.value? s = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun x e =>
    Option.some_ne_none _ (h.only ((Like?.spec s x).1 e))

theorem value?_eq_none_iff [ValueLike? S] [k.OrNull S] : k.value? s = none ↔ IsNull s := by
  refine ⟨fun h => isNull_iff.2 (Option.eq_none_iff_forall_ne_some.mpr fun v e => ?_), value?_eq_none_of_null⟩
  have hv := (Silmaril.Canon.spec s _).2 e.symm
  have eq := tag_payload v (OrNull.kind_eq (k := k) s hv)
  exact Option.some_ne_none _ (((Like?.spec s _).2 (eq.symm ▸ hv)).symm.trans h)

theorem value?_eq_some_value [SQLite.Image S] [ValueLike S] [NullableAgrees S] [k.Canon S]
    (s : S) : k.value? s = some (k.value s) :=
  (Like?.spec s _).2 ((NullableAgrees.some_iff _ _).2 (k.canonImage_value s).mem)

end Kind

/-- A canonical nullable state is NULL or one of the four tags succeeds.
`Kind.kind_eq_of_some` excludes a second distinct successful tag. -/
theorem null_or_payload [ValueLike? S] (s : S) :
    IsNull s ∨ ∃ k : Kind, ∃ x : k.Payload, k.value? s = some x := by
  cases e : canon Value? s with
  | none => exact .inl (isNull_iff.2 e)
  | some v => exact .inr ⟨v.kind, v.payload, (Kind.select?_eq_some _ _ _).2
      (e.trans (congrArg some (Kind.tag_payload v rfl).symm))⟩

theorem toNumber?_eq_some (v : Value) (n : Number) :
    v.toNumber? = some n ↔ v = n.toValue := by
  cases v <;> cases n <;> simp [Value.toNumber?, Number.toValue]

theorem number_toValue {T : Type u} [Image T] [ValueLike T] [NumberLike T] (t : T) :
    (number t).toValue = canon Value t :=
  ((toNumber?_eq_some _ _).1 (Option.some_get _).symm).symm

instance [ValueLike? S] [Image S] [ValueLike S] [NullableAgrees S] [NumberLike S] :
    NumberLike? S :=
  ⟨fun s _ h => ((Silmaril.Canon.spec _ _).1 ((NullableAgrees.some_iff _ _).1 h)).symm ▸
    NumberLike.numeric s⟩

theorem number?_eq_some [ValueLike? S] (s : S) (n : Number) :
    number? s = some n ↔ IsImage s (some n.toValue) := by
  rw [Silmaril.Canon.spec, eq_comm (a := some n.toValue), number?]
  unfold canon; cases Silmaril.Canon.value (Val := Value?) s <;> simp [toNumber?_eq_some]

theorem number?_eq_none_iff [ValueLike? S] [NumberLike? S] : number? s = none ↔ IsNull s := by
  rw [isNull_iff, number?]
  cases e : canon Value? s with
  | none => simp
  | some v => simpa [Option.isSome_iff_ne_none] using NumberLike?.numeric s ((Silmaril.Canon.spec _ _).2 e.symm)

theorem number?_eq_integer [ValueLike? S] [IntegerLike? S] (s : S) (i : Int64) :
    number? s = some (.integer i) ↔ Kind.integer.value? s = some i :=
  (number?_eq_some s _).trans (Kind.Like?.spec (k := .integer) s i).symm

theorem number?_eq_real [ValueLike? S] [RealLike? S] (s : S) (r : Real) :
    number? s = some (.real r) ↔ Kind.real.value? s = some r :=
  (number?_eq_some s _).trans (Kind.Like?.spec (k := .real) s r).symm

/-- The optional numeric evaluator specializes to the total one. -/
theorem number?_eq_some_number [ValueLike? S] [Image S] [ValueLike S] [NullableAgrees S]
    [NumberLike S] (s : S) : number? s = some (number s) :=
  (number?_eq_some s _).2 ((NullableAgrees.some_iff _ _).2
    ((Silmaril.Canon.spec _ _).2 (number_toValue s)))

theorem storedBlob?_eq_some [ValueLike? S] (s : S) (b : ByteArray) :
    storedBlob? s = some (Blob.ofBytes b) ↔ IsImage s (some (Value.blob b)) := by
  rw [storedBlob?, Silmaril.Canon.spec, eq_comm (a := some (Value.blob b))]
  simp [Option.map_eq_some_iff, Blob.ofBytes]
  exact Kind.select?_eq_some .blob _ _

end Silmaril.SQLite
