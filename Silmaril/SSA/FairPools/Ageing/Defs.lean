module

public import Silmaril.SSA.FairPools.Thms

/-!
# Enabled-only ageing on Neel Krishnaswami's source pools

The blocking lock table restricts the possible changes of eligibility.
Stage 9, *ssa-v2*, fork plan §4.2.
-/

@[expose] public section
universe u
namespace SSA.FairPools
open Nom
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]

/-- A request at a blocking acquire in the source scheduler. -/
def Requests (s : St A S X) (i : Thr A) (ℓ : A) : Prop :=
  ∃ κ, s.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ)

/-- The enabled-only integer rule, storing a priority for every
present thread, including those unable to take a turn. -/
def Aged (p : ℕ → St A S X × W) (a : ℕ → Thr A) : Prop :=
  ∃ z, Ageing (fun k => (p k).1.threads) (fun k => (p k).1.enabled) a z

/-- A finite prefix of the integer rule, ending before turn `t`.
No assumptions are made about the population after the final reset. -/
def AgePrefix {ι : Type*} [DecidableEq ι] (P E : ℕ → Finset ι) (pick : ℕ → ι) (t : ℕ) : Prop :=
  ∃ z : ℕ → ι → ℤ, (∀ i ∈ P 0, 0 ≤ z 0 i) ∧
    ∀ n, n < t → E n ⊆ P n ∧ pick n ∈ E n ∧ (∀ i ∈ E n, z n (pick n) ≤ z n i) ∧
      ∀ i ∈ P (n+1), if i ∉ P n ∨ i = pick n then 0 ≤ z (n+1) i
        else z (n+1) i = if i ∈ E n then z n i - 1 else z n i

/-- A legal choice by the integer scheduler. -/
def First (s : St A S X) (z : Thr A → ℤ) (i : Thr A) : Prop :=
  i ∈ s.enabled ∧ ∀ j ∈ s.enabled, z i ≤ z j

variable (M : Machine A S W)

/-- A finite sequence of source turns, tracking integer priorities in
the actual population at every turn. -/
inductive AgeHistory : St A S X × W → (Thr A → ℤ) → List (Finset (Thr A) × Thr A) →
    Finset A → St A S X × W → (Thr A → ℤ) → Prop
  | nil (c z) : AgeHistory c z [] ∅ c z
  | cons {c d e i B K xs z z' z''} : Round M c i B d → First c.1 z i →
      (∀ j ∈ d.1.threads, if j ∉ c.1.threads ∨ j = i then 0 ≤ z' j
        else z' j = if j ∈ c.1.enabled then z j - 1 else z j) →
      AgeHistory d z' xs K e z'' → AgeHistory c z ((c.1.enabled,i) :: xs) (B ∪ K) e z''

def AgeReaches (c : St A S X × W) (B : Finset A) (d : St A S X × W) (z' : Thr A → ℤ) : Prop :=
  ∃ z xs, (∀ i ∈ c.1.threads, 0 ≤ z i) ∧ AgeHistory M c z xs B d z'

/-- Check the priority of the final choice, even when it does not return. -/
def AgeSelects (c : St A S X × W) (s : St A S X) (w : W) (i : Thr A) : Prop :=
  ∃ B z, AgeReaches M c B (s,w) z ∧ First s z i

def AgeExits (c : St A S X × W) (B : Finset A) (x : X) (w : W) : Prop :=
  ∃ s z, AgeReaches M c B (s,w) z ∧ s.Done x

def AgeFaults (c : St A S X × W) : Prop :=
  ∃ s w i, AgeSelects M c s w i ∧ M.withSched.Faults (turn s i) w

def AgeDiverges (c : St A S X × W) : Prop :=
  (∃ s w i, AgeSelects M c s w i ∧ M.withSched.Diverges (turn s i) w) ∨
    ∃ p a, Path M c p a ∧ Aged p a

open Classical in
/-- Relational outcome handler with the proposal's enabled-only ageing.
Arbitrary nonnegative initial and reset priorities implement natural choices. -/
noncomputable def runAged (s : St A S X) (w : W) : Option (Set (Option (Res A (X × W)))) :=
  if AgeFaults M (s,w) then none
  else some {v | (∃ B x w', AgeExits M (s,w) B x w' ∧ v = some (Res.mk B (x,w'))) ∨
    (AgeDiverges M (s,w) ∧ v = none)}

end SSA.FairPools
