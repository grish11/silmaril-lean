module

public import Silmaril.SSA.AssertionPowerset.Simulation.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Simulation.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

universe u
variable {H X Y Z : Type u}
    {I : Post H X} {J : Post H Z} {Q : Post H Y}
    {c c' : X → Beh H (Y ⊕ X)} {d : Z → Beh H (Y ⊕ Z)} {m : X → Beh H Z}
    [SSA.SepAlg H]

/-- (M5) Liberal correctness of iteration. -/
theorem triple_dagger (hc : Invariant I c Q) (x : X) : Triple (I x) (dagger c x) Q :=
  Proofs.triple_dagger hc x

theorem agree_dagger (hc : Invariant I c Q) (he : ∀ x, Agree (I x) (c x) (c' x)) (x : X) :
    Agree (I x) (dagger c x) (dagger c' x) :=
  Proofs.agree_dagger hc he x

theorem equal_dagger (he : ∀ x, Equal (I x) (c x) (c' x) (Sum.elim Q I)) (x : X) :
    Equal (I x) (dagger c x) (dagger c' x) Q :=
  Proofs.equal_dagger he x

/-- (M6) Agreement needs only safety of the simulation and closure of the first invariant. -/
theorem simulation (hc : Invariant I c Q)
    (safe : ∀ x w, w ∈ SSA.SepAlg.star (I x) Set.univ → m x w ≠ ⊤)
    (square : ∀ x, Agree (I x) (seq (c x) (liftSim m)) (seq (m x) d)) (x : X) :
    Agree (I x) (dagger c x) (seq (m x) (dagger d)) :=
  Proofs.simulation hc safe square x

/-- With both typings, the simulation gives refined equality. -/
theorem equal_simulation (hc : Invariant I c Q) (hd : Invariant J d Q)
    (hm : ∀ x, Triple (I x) (m x) J)
    (square : ∀ x, Agree (I x) (seq (c x) (liftSim m)) (seq (m x) d)) (x : X) :
    Equal (I x) (dagger c x) (seq (m x) (dagger d)) Q :=
  Proofs.equal_simulation hc hd hm square x

/-- An everywhere-faulting simulation commutes with a self-loop but fails to preserve its least solution. -/
theorem simulation_needs_safety (H : Type u) [SSA.SepAlg H] :
    ∃ (c : PUnit.{u + 1} → Beh H (PUnit.{u + 1} ⊕ PUnit.{u + 1})) (m : PUnit.{u + 1} → Beh H PUnit.{u + 1}),
      Invariant (fun _ => Set.univ) c (fun _ => Set.univ) ∧
      (∀ x, seq (c x) (liftSim m) = seq (m x) c) ∧
      ¬ Agree Set.univ (dagger c .unit) (seq (m .unit) (dagger c)) :=
  Proofs.simulation_needs_safety H

end Silmaril.SSA.AssertionPowerset
