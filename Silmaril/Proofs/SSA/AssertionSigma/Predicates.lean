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
theorem enumerable_select {R : Set (X × Y)} (h : R ∈ enumerable (X × Y)) :
    ∃ f : X →. Y, Partrec f ∧ (∀ x y, y ∈ f x → (x, y) ∈ R) ∧
      (∀ x, (f x).Dom ↔ ∃ y, (x, y) ∈ R) := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp h
  let probe (x : X) (n : ℕ) := Code.evaln n.unpair.1 c (encode (x, n.unpair.2))
  have hp : Computable₂ probe := by
    have t : Primrec (fun a : X × ℕ => a.2.unpair) := Primrec.unpair.comp Primrec.snd
    exact (Code.primrec_evaln.comp (((Primrec.fst.comp t).pair (Primrec.const c)).pair
      (Primrec.encode.comp (Primrec.fst.pair (Primrec.snd.comp t))))).to_comp
  let test (x : X) (n : ℕ) := (probe x n).bind fun _ => decode (α := Y) n.unpair.2
  have ht : Computable₂ test := Computable.option_bind hp
    (Computable.decode.comp (Computable.snd.comp (Primrec.unpair.to_comp.comp
      (Computable.snd.comp Computable.fst)))).to₂
  have sound (x : X) (y : Y) (n : ℕ) (hy : y ∈ test x n) : (x, y) ∈ R := by
    obtain ⟨v, k, e⟩ := Option.mem_bind_iff.mp hy
    have a := Code.evaln_sound k
    rw [hc] at a
    change decode (α := Y) n.unpair.2 = some y at e
    simp [encode_prod_val, decode_prod_val, Part.mem_map_iff, e] at a
    exact a.1
  refine ⟨fun x => Nat.rfindOpt (test x), Partrec.rfindOpt ht, ?_, ?_⟩
  · intro x y k
    obtain ⟨n, m⟩ := Nat.rfindOpt_spec k
    exact sound x y n m
  · intro x
    rw [Nat.rfindOpt_dom]
    constructor
    · exact fun ⟨n, y, k⟩ => ⟨y, sound x y n k⟩
    · rintro ⟨y, k⟩
      have a : encode () ∈ c.eval (encode (x, y)) := by
        rw [hc]
        simp [k]
        exact ⟨(), rfl⟩
      obtain ⟨n, hn⟩ := Code.evaln_complete.mp a
      refine ⟨Nat.pair n (encode y), y, Option.mem_bind_iff.mpr ⟨encode (), ?_, ?_⟩⟩
      · simpa [probe] using hn
      · simp

theorem enumerable_exists {R : Set (X × Y)} (h : R ∈ enumerable (X × Y)) :
    {x | ∃ y, (x, y) ∈ R} ∈ enumerable X := by
  obtain ⟨_, f, _, k⟩ := enumerable_select h
  exact f.dom_re.of_eq k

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

private theorem never_within (c : Code) : (∀ n, Code.evaln n c 0 = none) ↔ ¬ (c.eval 0).Dom := by
  rw [Part.dom_iff_mem]
  simp only [Code.evaln_complete, not_exists]
  constructor
  · intro h x n
    simp [h n]
  · intro h n
    cases k : Code.evaln n c 0 with
    | none => rfl
    | some v => exact (h v n k).elim

theorem not_enumerable_forall :
    ∃ P : Set (Code × ℕ), PrimrecPred (· ∈ P) ∧ {c | ∀ n, (c, n) ∈ P} ∉ enumerable Code := by
  refine ⟨{z | Code.evaln z.2 z.1 0 = none}, ?_, ?_⟩
  · exact Primrec.eq.comp (Code.primrec_evaln.comp
      ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0))) (Primrec.const none)
  · exact fun h => ComputablePred.halting_problem_not_re 0 (REPred.of_eq h never_within)

theorem wand_iff_nonhalting (c : Code) :
    initial c ∈ wand Set.univ bounded ↔ ¬ (c.eval 0).Dom := by
  rw [← never_within]
  constructor
  · intro h n
    let v := Denumerable.ofNat Code n
    let g := (slots Code).symm (none, some v)
    let w := (slots Code).symm (some c, some v)
    have j : Join (initial c) g w := by
      intro b
      cases b
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
    have a := h g trivial w j
    change Code.evaln (encode v) c 0 = none at a
    simpa [v] using a
  · intro h g _ w j
    have e : w.get false = some c := by
      rcases j false with ⟨k, _⟩ | ⟨_, k⟩
      · cases k
      · exact k
    exact show Code.evaln _ ((w.get false).getD .zero) 0 = none by rw [e]; exact h _

theorem wand_not_enumerable : wand Set.univ bounded ∉ enumerable (Heap Bool Code) := by
  intro h
  have r : REPred (fun c => initial c ∈ wand Set.univ bounded) :=
    Partrec.comp h initial_primrec.to_comp
  exact ComputablePred.halting_problem_not_re 0 (r.of_eq wand_iff_nonhalting)

section Names

open _root_.SSA.Nom
open scoped Pointwise

variable {Atom H : Type*} {S : Set Atom} {P Q : Set H}

theorem supported_sUnion [MulAction (FinPerm Atom) H] {T : Set (Set H)}
    (h : T ⊆ supported S) : ⋃₀ T ∈ supported S := by
  apply SSA.supports_set
  rintro π k x ⟨R, m, a⟩
  exact ⟨R, m, Supports.smul_mem (h m) k a⟩

variable [SSA.NomSepAlg Atom H]

theorem supported_star (h : P ∈ supported S) (k : Q ∈ supported S) :
    star P Q ∈ supported S := by
  apply SSA.supports_set
  rintro π e x ⟨a, b, u, v, j⟩
  exact ⟨π • a, π • b, Supports.smul_mem h e u, Supports.smul_mem k e v, SSA.NomSepAlg.join_smul π j⟩

theorem supported_wand (h : P ∈ supported S) (k : Q ∈ supported S) :
    wand P Q ∈ supported S := by
  apply SSA.supports_set
  intro π e x hx y hy w j
  have j' : Join x (π⁻¹ • y) (π⁻¹ • w) := by simpa using SSA.NomSepAlg.join_smul π⁻¹ j
  have a := Supports.smul_mem h (fun i hi => FinPerm.inv_apply_of_fixes (e i hi)) hy
  simpa using Supports.smul_mem k e (hx _ a _ j')

theorem nominal_separation (p : P ∈ nominal Atom H) (q : Q ∈ nominal Atom H) :
    star P Q ∈ nominal Atom H ∧ wand P Q ∈ nominal Atom H := by
  classical
  obtain ⟨s, h⟩ := p
  obtain ⟨t, k⟩ := q
  have a : P ∈ supported (↑(s ∪ t) : Set Atom) := Supports.mono h (by simp)
  have b : Q ∈ supported (↑(s ∪ t) : Set Atom) := Supports.mono k (by simp)
  exact ⟨⟨s ∪ t, supported_star a b⟩, ⟨s ∪ t, supported_wand a b⟩⟩

end Names

end Silmaril.SSA.AssertionSigma.Proofs
