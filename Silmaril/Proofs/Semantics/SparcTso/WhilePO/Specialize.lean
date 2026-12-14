module

public import Silmaril.Semantics.SparcTso.WhilePO.Defs
public import Silmaril.Semantics.Pomset.While.Thms

/-! # Exact comparison with Kavanagh–Brookes program order -/

public section

namespace Silmaril.Semantics.SparcTso.WhilePO.Proofs

universe v w

variable {X : Type v} {V : Type w}

theorem unroll_eq (b : BExp X V) (C : Set (TPomset X V)) (n : ℕ) :
    Pomset.While.unroll b.ppoAt C n = unrollPo b C n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Pomset.While.unroll, unrollPo, ih]; rfl

/-- Equality of concrete sets, including both loop clauses. -/
theorem program_eq_ppo (c : Cmd X V) : program c = c.ppo := by
  unfold program
  induction c with
  | skip | assign => rfl
  | seq _ _ hc hd | par _ _ hc hd | ite _ _ _ hc hd =>
    rw [denote, hc, hd]; rfl
  | whileDo b c hc =>
    rw [denote, hc, Pomset.While.loop, funext (unroll_eq b c.ppo)]
    rfl

private theorem value_nonempty (e : VExp X V) {p : TPomset X V × V} (h : p ∈ e.ppo) :
    Nonempty p.1.E := by
  induction e generalizing p with
  | val => subst p; exact ⟨⟨⟩⟩
  | var => obtain ⟨_, rfl⟩ := h; exact ⟨⟨⟩⟩
  | bin _ _ _ ih _ =>
    obtain ⟨_, _, _, _, hl, _, rfl⟩ := h
    exact (ih hl).map Sum.inl

/-- Even a literal contributes a skip occurrence. -/
theorem guard_nonempty (b : BExp X V) (t : Bool) (P : TPomset X V) (h : P ∈ b.ppoAt t) :
    Nonempty P.E := by
  induction b generalizing P t with
  | lit =>
    have he : P = Pomset.single .skip := congrArg Prod.fst h
    rw [he]; exact ⟨⟨⟩⟩
  | not _ ih =>
    obtain ⟨Q, v, hq, he⟩ := h
    have : P = Q := congrArg Prod.fst he
    subst P
    exact ih v Q hq
  | rel _ e _ =>
    obtain ⟨Q, v, R, _, hq, _, he⟩ := h
    have : P = Pomset.par Q R := congrArg Prod.fst he
    subst P
    exact (value_nonempty e hq).map Sum.inl
  | conn _ _ _ ih _ =>
    obtain ⟨Q, v, R, _, hq, _, he⟩ := h
    have : P = Pomset.par Q R := congrArg Prod.fst he
    subst P
    exact (ih v Q hq).map Sum.inl

end Silmaril.Semantics.SparcTso.WhilePO.Proofs
