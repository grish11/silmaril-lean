module

import Silmaril.Semantics.SQLite.ReadOnly.Thms

namespace Silmaril.SQLite.ReadOnly.Checks

open Fixed
open Silmaril.SQLite.Relational (SqlValue)

-- Only the complete result of this run can be observed as a success.
def observe (o : Outcome (List Nat) (List Nat)) : Relation Unit Unit (List Nat) :=
  completed (fun _ _ out => out = o)

example : observe (.done []) () () [] := rfl
example (r) : ¬ observe .rejected () () r := fun h => nomatch h
example (r) : ¬ observe (.partialRows [1]) () () r := fun h => nomatch h
example (r) : ¬ observe (.aborted [1]) () () r := fun h => nomatch h
example (r) : ¬ observe (.failed [1]) () () r := fun h => nomatch h

-- A row cap removes the answer as a whole. No shorter prefix is substituted.
def oneRow := withLimits (observe (.done [1, 2])) (fun _ _ r (_ : Unit) => r.length)
  (fun _ => some 1)

example : ¬ oneRow () () [1, 2] := fun h => (by decide : ¬ 2 ≤ 1) (h.2 () 1 rfl)
example : ¬ oneRow () () [1] := fun h => nomatch h.1

example : Tighter (fun _ : Unit => some 0) (fun _ => some 1) := by
  intro _ n h
  cases h
  exact ⟨0, rfl, by decide⟩

example : ¬ hasEvidence (fun (_ : Unit) c => c = .integrity) (some .integrity) () :=
  fun h => nomatch h .quick (by decide)

example : ¬ hasEvidence (fun (_ : Unit) c => c ≠ .foreignKeys) (some .foreignKeys) () :=
  fun h => h .foreignKeys (by decide) rfl

-- The same domain with a different meaning does not give inclusion.
example : ¬ Restricts (fun _ : Unit => some 1) (fun _ => some 2) :=
  fun h => nomatch h () 1 rfl

example : core ⟨"length", 2⟩ = none := rfl
example : core ⟨"random", 0⟩ = none := rfl
example : core ⟨"datetime", 1⟩ = none := rfl
example : core ⟨"changes", 0⟩ = none := rfl
example : core ⟨"sqlite_version", 0⟩ = none := rfl
example : core ⟨"readfile", 1⟩ = none := rfl
example : core ⟨"load_extension", 1⟩ = none := rfl
example : core ⟨"other", 1⟩ = none := rfl

example : ifNull [fun _ => some (.integer 7), fun _ => none] = some (.integer 7) := rfl
example : ifNull [fun _ => some .null, fun _ => some .null] = some .null := rfl
example : Fixed.length [fun _ => some (.integer 7)] = none := rfl
example : Fixed.length [fun _ => some (.text (.utf8 "λ\x00z"))] = some (.integer 1) := by decide

-- A single resolved application to NULL, with synthetic audit and costs.
def call (env : Env Signature Meaning) : Relation Unit Signature SqlValue :=
  fun _ k r => (env k).bind (fun fn => fn [fun _ => some .null]) = some r

def audit (_ : Unit) (k : Signature) : Audit :=
  ⟨required, securityCap, [.select, .scalar k]⟩

example : LocalOn (uses audit) call := by
  intro a b f q h r hr
  unfold call at *
  rwa [← h q (by simp [uses, audit])]

def atCap (_ : Unit) (_ : Signature) (_ : SqlValue) := securityCap

example : success call audit atCap (fun _ _ => True) () ⟨"typeof", 1⟩
    (.text (.utf8 "null")) := by
  refine ⟨⟨⟨⟨rfl, ?_⟩, ?_⟩, fun _ _ => trivial⟩, rfl, fun _ => rfl, by decide, by decide⟩
  · simp [uses, audit, core]
  · intro k n h; cases h; exact Nat.le_refl _

example (r) : ¬ success call audit atCap (fun _ _ => True) () ⟨"random", 0⟩ r :=
  denied (k := ⟨"random", 0⟩) (by simp [uses, audit]) rfl

end Silmaril.SQLite.ReadOnly.Checks
