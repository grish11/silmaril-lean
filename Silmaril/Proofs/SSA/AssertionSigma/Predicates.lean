module

public import Silmaril.SSA.AssertionSigma.Predicates.Defs

/-! Effective projection by dovetailing, and a two-address wand counterexample. -/

public section

namespace Silmaril.SSA.AssertionSigma.Proofs

open Encodable
open Nat.Partrec (Code)

variable {X Y : Type*} [Primcodable X] [Primcodable Y] {P Q : Set X}

private theorem re_and {p q : X → Prop} (h : REPred p) (k : REPred q) :
    REPred (fun x => p x ∧ q x) := by
  have b := Partrec.bind h (Partrec.comp k (Computable.fst (β := Unit))).to₂
  apply b.dom_re.of_eq
  intro x
  simp [Part.bind_dom, Part.assert]

theorem enumerable_inter (h : P ∈ enumerable X) (k : Q ∈ enumerable X) :
    P ∩ Q ∈ enumerable X :=
  re_and h k

theorem enumerable_union (h : P ∈ enumerable X) (k : Q ∈ enumerable X) :
    P ∪ Q ∈ enumerable X := by
  obtain ⟨f, a, b⟩ := Partrec.merge' h k
  apply a.dom_re.of_eq
  intro x
  simpa [Part.assert] using (b x).2

/-- Search over pairs consisting of a candidate witness code and a time
budget. No single failed semidecision can block this search. -/
theorem enumerable_exists {R : Set (X × Y)} (h : R ∈ enumerable (X × Y)) :
    {x | ∃ y, (x, y) ∈ R} ∈ enumerable X := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp h
  let probe (x : X) (n : ℕ) := Code.evaln n.unpair.1 c (encode (x, n.unpair.2))
  have hp : Computable₂ probe := by
    have t : Primrec (fun a : X × ℕ => a.2.unpair) := Primrec.unpair.comp Primrec.snd
    exact (Code.primrec_evaln.comp (((Primrec.fst.comp t).pair (Primrec.const c)).pair
      (Primrec.encode.comp (Primrec.fst.pair (Primrec.snd.comp t))))).to_comp
  apply (Partrec.rfindOpt hp).dom_re.of_eq
  intro x
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, v, k⟩
    have a := Code.evaln_sound k
    rw [hc] at a
    simp [encode_prod_val, decode_prod_val, Part.mem_bind_iff, Part.mem_map_iff] at a
    obtain ⟨y, _, hy, _⟩ := a
    exact ⟨y, hy⟩
  · rintro ⟨y, k⟩
    have a : encode () ∈ c.eval (encode (x, y)) := by
      rw [hc]
      simp [k]
      exact ⟨(), rfl⟩
    obtain ⟨n, hn⟩ := Code.evaln_complete.mp a
    exact ⟨Nat.pair n (encode y), encode (), by simpa [probe] using hn⟩

open _root_.SSA.SepAlg

theorem enumerable_star [SSA.SepAlg X] (j : REPred (fun z : X × X × X => Join z.2.1 z.2.2 z.1))
    (h : P ∈ enumerable X) (k : Q ∈ enumerable X) : star P Q ∈ enumerable X := by
  let R := {z : X × X × X | z.2.1 ∈ P ∧ z.2.2 ∈ Q ∧ Join z.2.1 z.2.2 z.1}
  have hr : R ∈ enumerable _ :=
    re_and (Partrec.comp h (Computable.fst.comp Computable.snd))
      (re_and (Partrec.comp k (Computable.snd.comp Computable.snd)) j)
  apply REPred.of_eq (enumerable_exists hr)
  exact fun _ => ⟨fun ⟨⟨x, y⟩, m⟩ => ⟨x, y, m⟩, fun ⟨x, y, m⟩ => ⟨(x, y), m⟩⟩

open AssertionPowerset TwoCells

variable {V : Type} [Primcodable V]

theorem get_primrec (b : Bool) : Primrec (fun h : Heap Bool V => h.get b) := by
  have h : Primrec (slots V) := Primrec.of_equiv
  cases b
  · exact Primrec.fst.comp h
  · exact Primrec.snd.comp h

theorem join_primrec : PrimrecPred (fun z : Heap Bool V × Heap Bool V × Heap Bool V =>
    Join z.2.1 z.2.2 z.1) := by
  let test (b : Bool) (z : Heap Bool V × Heap Bool V × Heap Bool V) :=
    (z.2.1.get b = none ∧ z.1.get b = z.2.2.get b) ∨
    (z.2.2.get b = none ∧ z.1.get b = z.2.1.get b)
  have t (b : Bool) : PrimrecPred (test b) := by
    have read := get_primrec (V := V) b
    have w := read.comp (Primrec.fst (β := Heap Bool V × Heap Bool V))
    have x := read.comp (Primrec.fst.comp (Primrec.snd (α := Heap Bool V) (β := Heap Bool V × Heap Bool V)))
    have y := read.comp (Primrec.snd.comp (Primrec.snd (α := Heap Bool V) (β := Heap Bool V × Heap Bool V)))
    exact ((Primrec.eq.comp x (Primrec.const none)).and (Primrec.eq.comp w y)).or
      ((Primrec.eq.comp y (Primrec.const none)).and (Primrec.eq.comp w x))
  exact ((t false).and (t true)).of_eq fun _ =>
    ⟨fun h b => by cases b <;> first | exact h.1 | exact h.2, fun h => ⟨h false, h true⟩⟩

theorem initial_primrec : Primrec initial :=
  Primrec.of_equiv_symm.comp (Primrec.option_some.pair (Primrec.const none))

theorem bounded_primrec : PrimrecPred (· ∈ bounded) := by
  have rd (b : Bool) : Primrec (fun h : Heap Bool Code => (h.get b).getD .zero) :=
    Primrec.option_getD.comp (get_primrec b) (Primrec.const Code.zero)
  exact Primrec.eq.comp (Code.primrec_evaln.comp
    (((Primrec.encode.comp (rd true)).pair (rd false)).pair (Primrec.const 0))) (Primrec.const none)

end Silmaril.SSA.AssertionSigma.Proofs
