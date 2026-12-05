module

public import Silmaril.Logic.Smt.DPLLT.Mixed.Example.Defs
public import Silmaril.Logic.Smt.DPLLT.Arith.Thms
public import Silmaril.Logic.Smt.DPLLT.Mixed.Thms
import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Proofs.Logic.Smt.DPLLT.Mixed.Example
meta import Silmaril.Logic.Smt.DPLLT.Mixed.Example.Defs
meta import Silmaril.Logic.Smt.DPLLT.Arith.Defs
meta import Silmaril.Logic.Smt.DPLLT.Clausification.Defs
meta import Silmaril.Logic.SAT.LRAT.Defs

/-! # The integer lemma example: checked results

`clausal_unsat` is proved by the kernel: it evaluates the strengthened CNF, the lemma's rows,
the Farkas check and the LRAT check from the typed source. The controls show that the lemma is
needed and that altered lemmas and certificates are rejected.

`problem_unsat_of_checks` runs the same lemma through the nonclausal `Clausification.skeleton`
front end. Its two checks are evaluated by compiled code (`#guard`), not by the kernel: the
skeleton is built in Std's hash-consed AIG, whose `mixHash` is opaque to the kernel.
-/

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Mixed.Example

open Uflia (SortCode)

theorem name_eq {s : SortCode Empty} (p : Uflia.Term signature s) {j : Nat}
    (h : name p = some j) :
    ∃ symbol : Symbol 0 Fin.elim0 s, p = .app (.uf symbol) (fun i => i.elim0) ∧ symbol.code = j :=
  Proofs.name_eq p h

theorem name_injective {s : SortCode Empty} {p q : Uflia.Term signature s} {j : Nat}
    (hp : name p = some j) (hq : name q = some j) : p = q :=
  Proofs.name_injective hp hq

theorem sameName_sound {s : SortCode Empty} {p q : Uflia.Term signature s}
    (h : sameName p q = true) : p = q :=
  Proofs.sameName_sound h

/-- Integer constants are arithmetic variables `0` and `1`. -/
def leafKey : Arith.LeafKey signature := ⟨name, name_injective⟩

/-! ## The clausal source, checked by the kernel -/

/-- The recomposed source reads as the three clauses. -/
example : recompose atoms clauses =
    [mkOr below (mkOr flag (Uflia.Term.boolean false)),
      mkOr within (mkOr flag (Uflia.Term.boolean false)),
      mkOr (mkNot flag) (Uflia.Term.boolean false)] := rfl

theorem integral_checks : Arith.checkClause leafKey atoms integral weights = true := by
  decide +kernel

theorem refutation_checks : SAT.LRAT.check clausal.cnf refutation = true := by
  decide +kernel

/-- The clausal source is unsatisfiable from the two accepted certificates. -/
theorem clausal_unsat : clausal.Unsat :=
  Clausal.unsat_of_lrat (Arith.checker leafKey) clausal
    (fun _ hC => ⟨weights, (List.mem_singleton.mp hC) ▸ integral_checks⟩) refutation refutation_checks

/-! ## Controls -/

/-- Both comparisons true and `flag` false. -/
def abstractModel : SAT.Assignment := fun v => v ∈ [1, 3]

theorem erased_sat : erased.cnf.eval abstractModel = true := by
  decide +kernel

/-- Without the lemma, no LRAT proof refutes the erasure. -/
theorem erased_rejects (proof : List SAT.LRAT.Step) : SAT.LRAT.check erased.cnf proof = false :=
  Bool.eq_false_iff.mpr fun h => by simpa [erased_sat] using SAT.LRAT.check_sound h abstractModel

/-- The same hints fail against the unstrengthened CNF. -/
example : SAT.LRAT.check erased.cnf refutation = false := by decide +kernel

/-- Altered weights are rejected. -/
example : Arith.checkClause leafKey atoms integral (.farkas [1, 2]) = false := by decide +kernel
example : Arith.checkClause leafKey atoms integral (.farkas [1]) = false := by decide +kernel
example : Arith.checkClause leafKey atoms integral (.farkas [0, 0]) = false := by decide +kernel

/-- A lemma with an altered sign is rejected with the same weights. -/
example : Arith.checkClause leafKey atoms [⟨belowAtom, false⟩, ⟨withinAtom, true⟩] weights = false := by
  decide +kernel

/-- `¬(x < y)` alone: its negation `x - y ≤ -1` has the integer solution `x = 0, y = 1`, so no
certificate is accepted. -/
theorem weaker_rejects (c : Arith.Certificate) :
    Arith.checkClause leafKey atoms [⟨belowAtom, false⟩] c = false := by
  simp only [Arith.checkClause, show Arith.trailRows leafKey atoms (Arith.negation [⟨belowAtom, false⟩]) =
    some [⟨[(0, 1), (1, -1)], -1⟩] by decide +kernel]
  exact Bool.eq_false_iff.mpr fun h => Arith.Certificate.check_sound h
    (LinArith.Integer.checkAssignment_sound (x := fun j => j) (by decide))

/-- A lemma mentioning the Boolean atom `flag` gets no arithmetic reading. -/
theorem boolean_rejects (c : Arith.Certificate) :
    Arith.checkClause leafKey atoms [⟨belowAtom, false⟩, ⟨flagAtom, false⟩] c = false := by
  simp only [Arith.checkClause, show Arith.trailRows leafKey atoms
    (Arith.negation [⟨belowAtom, false⟩, ⟨flagAtom, false⟩]) = none by decide +kernel]

/-! ## The nonclausal source, checked by compiled code -/

/-- Share the repeated `flag` in the AIG skeleton. -/
def atomTest : Clausification.AtomTest signature := ⟨sameName, sameName_sound⟩

abbrev nonclausal : Clausification.Skeleton signature := Clausification.skeleton problem (some atomTest)

/-- The same lemma in the skeleton's numbering: atoms `1` and `3` are the two comparisons. -/
def skeletonIntegral : Clause nonclausal.atoms := [-1, -3].filterMap nonclausal.theoryLiteral?

def source : Source signature (some atomTest) := ⟨problem, [skeletonIntegral]⟩

/-- Clause 14 is the lemma; the other hints follow the Tseitin definitions. -/
def skeletonRefutation : List SAT.LRAT.Step := [.add 15 [] [13, 10, 11, 7, 8, 3, 6, 14]]

/-- The nonclausal problem is unsatisfiable when both Boolean checks accept. -/
theorem problem_unsat_of_checks
    (lemma_checks : Arith.checkClause leafKey nonclausal.atoms skeletonIntegral weights = true)
    (refutes : SAT.LRAT.check source.cnf skeletonRefutation = true) : problem.Unsat :=
  Source.unsat_of_lrat (Arith.checker leafKey) source
    (fun _ hC => ⟨weights, (List.mem_singleton.mp hC) ▸ lemma_checks⟩) skeletonRefutation refutes

#guard nonclausal.atoms.formulas.size == 3
#guard skeletonIntegral.length == 2
#guard Arith.checkClause leafKey nonclausal.atoms skeletonIntegral weights
#guard SAT.LRAT.check source.cnf skeletonRefutation
#guard nonclausal.cnf.eval fun v => v ∈ [1, 3, 10, 11]
#guard !SAT.LRAT.check nonclausal.cnf skeletonRefutation

end Silmaril.Logic.Smt.DPLLT.Mixed.Example
