module

public import Silmaril.Logic.PwTInstitution.Sparc.Defs
import Mathlib.Basic.Finite.Sum

public section

namespace Silmaril.Proofs.Logic.PwTInstitution.Sparc

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Logic.PwTInstitution.Sparc
open Pomset

private abbrev Pair (a b : Act PwT.Loc Int) : TPomset PwT.Loc Int :=
  seq (single a) (single b)

private abbrev left {a b} : (Pair a b).E := ⟨.inl .unit, .inl rfl⟩
private abbrev right {a b} : (Pair a b).E := ⟨.inr .unit, .inr (inferInstanceAs (Finite PUnit))⟩

private theorem pair_cases {a b} (e : (Pair a b).E) : e = left ∨ e = right := by
  rcases e with ⟨(_ | _), _⟩
  · exact .inl rfl
  · exact .inr rfl

-- Choosing program order itself for existence does not restrict the converse.
private theorem consistent_self {P : TPomset PwT.Loc Int} {σ}
    (o : AxO P P.lt) (v : AxV P P.lt σ) : TsoConsistent P P.lt σ :=
  ⟨P.lt_irrefl, P.lt_trans, o, v, fun _ _ _ h => h, fun _ _ _ _ h => h,
    fun _ _ _ h k _ => ⟨h, k⟩, fun _ _ _ h k _ => ⟨h, k⟩⟩

private abbrev putOrder (x : PwT.Loc) (i : Int) := Pair .skip (.write x i)

private theorem put_order {x : PwT.Loc} {i : Int} {P : TPomset PwT.Loc Int} :
    P ∈ (Cmd.assign x (.val i)).ppo ↔ P = putOrder x i := by
  simp [Cmd.ppo, VExp.ppo, putOrder, Pair]

theorem put_tso (x : PwT.Loc) (i : UInt8) (v : Int) (σ : PwT.Loc → Option Int) :
    tsoAllows (program (.put ⟨x⟩ i)) σ (writes x v) ↔ v = integer i := by
  constructor
  · rintro ⟨P, hp, _, e, he⟩
    obtain rfl := put_order.mp hp
    rcases pair_cases e with rfl | rfl
    · cases he
    · exact (Act.write.inj he).2.symm
  · rintro rfl
    let P := putOrder x (integer i)
    refine ⟨P, put_order.mpr rfl, ⟨P.lt, consistent_self ?_ ?_⟩, right, rfl⟩
    · intro a b ha hb ne
      rcases pair_cases a with rfl | rfl
      · exact ha.elim
      rcases pair_cases b with rfl | rfl
      · exact hb.elim
      exact (ne rfl).elim
    · intro a y u h
      rcases pair_cases a with rfl | rfl <;> cases h

private abbrev copyOrder (x y : PwT.Loc) (i z : Int) : TPomset PwT.Loc Int :=
  seq (putOrder x i) (Pair (.read x z) (.write y z))

private theorem copy_order {c : PwT.Copy} {i : UInt8} {P : TPomset PwT.Loc Int} :
    P ∈ (program (initialized c i)).ppo ↔ ∃ z, P = copyOrder c.src c.dst (integer i) z := by
  simp [program, initialized, Cmd.ppo, VExp.ppo, seqSet, copyOrder, putOrder, Pair]

section Events

variable {x y : PwT.Loc} {i z : Int}

private theorem put_finite : Finite (putOrder x i).E := by
  unfold putOrder Pair seq induced concat single
  infer_instance

private abbrev delta : (copyOrder x y i z).E := ⟨.inl left, .inl rfl⟩
private abbrev init : (copyOrder x y i z).E := ⟨.inl right, .inl rfl⟩
private abbrev load : (copyOrder x y i z).E := ⟨.inr left, .inr put_finite⟩
private abbrev store : (copyOrder x y i z).E := ⟨.inr right, .inr put_finite⟩

private theorem copy_cases (e : (copyOrder x y i z).E) :
    e = delta ∨ e = init ∨ e = load ∨ e = store := by
  rcases e with ⟨(a | b), _⟩
  · rcases pair_cases a with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · rcases pair_cases b with rfl | rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))

private theorem only_init (h : x ≠ y) {e : (copyOrder x y i z).E}
    (hw : ((copyOrder x y i z).label e).IsWriteTo x) : e = init := by
  rcases copy_cases e with rfl | rfl | rfl | rfl
  · exact hw.elim
  · rfl
  · exact hw.elim
  · exact (h hw.symm).elim

/-- Va and Vb both select the initializer, and Vc is blocked by program order. -/
private theorem value_forced (h : x ≠ y) {T σ} (ht : TsoConsistent (copyOrder x y i z) T σ) :
    z = i := by
  let P := copyOrder x y i z
  have unique (e : P.E) (he : P.label e = .write x z) : z = i := by
    have hw : (P.label e).IsWriteTo x := by rw [he]; rfl
    obtain rfl := only_init h hw
    exact (Act.write.inj he).2.symm
  rcases ht.value load x z rfl with ⟨e, he, _⟩ | ⟨e, he, _⟩ | hc
  · exact unique e he
  · exact unique e he
  · exact (hc.2.1 init rfl (.inr trivial)).elim

private theorem consistent_copy (h : x ≠ y) (σ : PwT.Loc → Option Int) :
    TsoConsistent (copyOrder x y i i) (copyOrder x y i i).lt σ := by
  let P := copyOrder x y i i
  apply consistent_self
  · have casesWrite (e : P.E) (he : (P.label e).IsWrite) : e = init ∨ e = store := by
      rcases copy_cases e with rfl | rfl | rfl | rfl
      · exact he.elim
      · exact .inl rfl
      · exact he.elim
      · exact .inr rfl
    intro a b ha hb ne
    rcases casesWrite a ha with rfl | rfl <;> rcases casesWrite b hb with rfl | rfl
    · exact (ne rfl).elim
    · exact .inl trivial
    · exact .inr trivial
    · exact (ne rfl).elim
  · intro e l u he
    rcases copy_cases e with rfl | rfl | rfl | rfl <;> cases he
    left
    refine ⟨init, rfl, .inr trivial, ?_, ?_⟩
    · intro a ha _
      obtain rfl := only_init h ha
      exact P.lt_irrefl _
    · intro a ha _
      exact .inl (only_init h ha)

end Events

theorem initialized_tso (c : PwT.Copy) (i : UInt8) (h : c.src ≠ c.dst)
    (u v : Int) (σ : PwT.Loc → Option Int) :
    tsoAllows (program (initialized c i)) σ (copies c.src c.dst u v) ↔
      u = integer i ∧ v = integer i := by
  constructor
  · rintro ⟨P, hp, ⟨T, ht⟩, ⟨d, hd⟩, e, he⟩
    obtain ⟨z, rfl⟩ := copy_order.mp hp
    obtain rfl := value_forced h ht
    constructor
    · rcases copy_cases d with rfl | rfl | rfl | rfl <;> cases hd
      rfl
    · rcases copy_cases e with rfl | rfl | rfl | rfl
      · cases he
      · exact (Act.write.inj he).2.symm
      · cases he
      · exact (Act.write.inj he).2.symm
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, copy_order.mpr ⟨_, rfl⟩, ⟨_, consistent_copy h σ⟩, ⟨load, rfl⟩, store, rfl⟩

end Silmaril.Proofs.Logic.PwTInstitution.Sparc
