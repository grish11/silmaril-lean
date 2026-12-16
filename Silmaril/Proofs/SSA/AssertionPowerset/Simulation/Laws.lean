module

public import Silmaril.SSA.AssertionPowerset.Simulation.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Proofs

open Silmaril.Relational.UB

universe u
variable {H X Y Z : Type u}
    {I : Post H X} {J : Post H Z} {Q : Post H Y}
    {c c' : X → Beh H (Y ⊕ X)} {d : Z → Beh H (Y ⊕ Z)} {m : X → Beh H Z}

private theorem dagger_sup (d : Z → Beh H (Y ⊕ Z)) : dagger d = ⨆ n, approx d n := by
  funext z h
  simp only [iSup_apply, dagger]

private theorem lift_seq (m : X → Beh H Z) (k : Z → Beh H Y) (v : Y ⊕ X) :
    seq (liftSim m v) (Sum.elim ret k) = Sum.elim ret (fun x => seq (m x) k) v := by
  cases v <;> simp [liftSim, seq_assoc, ret_seq]

variable [SSA.SepAlg H]

theorem triple_dagger (hc : Invariant I c Q) (x : X) : Triple (I x) (dagger c x) Q := by
  have hn (n : Nat) (a : X) : Triple (I a) (approx c n a) Q := by
    induction n generalizing a with
    | zero => exact fun _ _ _ _ _ => Catastrophic.wp_bot
    | succ n ih =>
      apply triple_seq (hc a)
      rintro (y | b)
      · exact triple_ret Q y
      · exact ih b
  intro h hh g w j
  exact (wp_iSup ..).mpr fun n => hn n x hh g w j

theorem agree_dagger (hc : Invariant I c Q) (he : ∀ x, Agree (I x) (c x) (c' x)) (x : X) :
    Agree (I x) (dagger c x) (dagger c' x) := by
  have hn (n : Nat) (a : X) : Agree (I a) (approx c n a) (approx c' n a) := by
    induction n generalizing a with
    | zero => exact fun _ _ _ _ _ => rfl
    | succ n ih =>
      apply agree_seq (hc a) (he a)
      rintro (y | b)
      · exact fun _ _ _ _ _ => rfl
      · exact ih b
  exact fun h hh g w j => iSup_congr fun n => hn n x h hh g w j

theorem equal_dagger (he : ∀ x, Equal (I x) (c x) (c' x) (Sum.elim Q I)) (x : X) :
    Equal (I x) (dagger c x) (dagger c' x) Q :=
  ⟨triple_dagger (fun a => (he a).1) x, triple_dagger (fun a => (he a).2.1) x,
    agree_dagger (fun a => (he a).1) (fun a => (he a).2.2) x⟩

theorem simulation (hc : Invariant I c Q)
    (safe : ∀ x w, w ∈ SSA.SepAlg.star (I x) Set.univ → m x w ≠ ⊤)
    (square : ∀ x, Agree (I x) (seq (c x) (liftSim m)) (seq (m x) d)) (x : X) :
    Agree (I x) (dagger c x) (seq (m x) (dagger d)) := by
  have hn (n : Nat) (a : X) : Agree (I a) (approx c n a) (seq (m a) (approx d n)) := by
    induction n generalizing a with
    | zero =>
      intro h hh g w j
      exact ((seq_bot_iff ..).mpr (safe a w ⟨h, g, hh, trivial, j⟩)).symm
    | succ n ih =>
      let k := Sum.elim ret (approx d n)
      have next (v : Y ⊕ X) : Agree (Sum.elim Q I v)
          (Sum.elim ret (approx c n) v) (seq (liftSim m v) k) := by
        rw [lift_seq]
        cases v with
        | inl => exact fun _ _ _ _ _ => rfl
        | inr b => exact ih b
      intro h hh g w j
      have eq := agree_seq (hc a) (fun _ _ _ _ _ => rfl) next h hh g w j
      calc
        approx c (n + 1) a w = seq (c a) (fun v => seq (liftSim m v) k) w := eq
        _ = seq (seq (c a) (liftSim m)) k w := by rw [seq_assoc]
        _ = seq (seq (m a) d) k w := congrArg (fun b => Catastrophic.bind b (Function.uncurry k))
          (square a h hh g w j)
        _ = seq (m a) (approx d (n + 1)) w := by rw [seq_assoc]; rfl
  intro h hh g w j
  rw [dagger_sup d, seq_iSup_right, iSup_apply]
  exact iSup_congr fun n => hn n x h hh g w j

theorem equal_simulation (hc : Invariant I c Q) (hd : Invariant J d Q)
    (hm : ∀ x, Triple (I x) (m x) J)
    (square : ∀ x, Agree (I x) (seq (c x) (liftSim m)) (seq (m x) d)) (x : X) :
    Equal (I x) (dagger c x) (seq (m x) (dagger d)) Q := by
  refine ⟨triple_dagger hc x, triple_seq (hm x) (triple_dagger hd), simulation hc ?_ square x⟩
  rintro a w ⟨h, g, hh, _, j⟩
  exact ((Catastrophic.wp_iff _).mp (hm a hh g w j)).1

theorem simulation_needs_safety (H : Type u) [SSA.SepAlg H] :
    ∃ (c : PUnit.{u + 1} → Beh H (PUnit.{u + 1} ⊕ PUnit.{u + 1})) (m : PUnit.{u + 1} → Beh H PUnit.{u + 1}),
      Invariant (fun _ => Set.univ) c (fun _ => Set.univ) ∧
      (∀ x, seq (c x) (liftSim m) = seq (m x) c) ∧
      ¬ Agree Set.univ (dagger c .unit) (seq (m .unit) (dagger c)) := by
  let c : PUnit.{u + 1} → Beh H (PUnit.{u + 1} ⊕ PUnit.{u + 1}) := fun x => ret (.inr x)
  let m : PUnit.{u + 1} → Beh H PUnit.{u + 1} := fun _ => ⊤
  refine ⟨c, m, fun x => triple_ret (Sum.elim (fun _ => Set.univ) (fun _ => Set.univ)) (Sum.inr x), ?_, ?_⟩
  · intro x
    rw [show c x = ret (.inr x) from rfl, ret_seq]
    rfl
  · have noExit : dagger c = ⊥ := by
      apply le_bot_iff.mp
      apply dagger_le
      intro x
      rw [show c x = ret (.inr x) from rfl, ret_seq]
      exact le_rfl
    intro eq
    have bad := eq SSA.SepAlg.emp trivial _ _ (SSA.SepAlg.join_emp _)
    rw [noExit] at bad
    exact WithTop.coe_ne_top bad

end Silmaril.SSA.AssertionPowerset.Proofs
