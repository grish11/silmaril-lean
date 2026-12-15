module

public import Silmaril.Machine.X86.SqliteVarint.Certificate.Defs

public section

namespace Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate

open Silmaril.X86.SqliteVarint.Certificate

abbrev Cell := Nat × Nat × Nat

@[expose] def move (r : Rule) (v : Cell) : Cell := (r.move v.1, v.2)

theorem lookup (r : Rule) (vs : List Cell) (i : Nat) :
    (vs.map (move r)).find? (·.1 == r.move i) =
      (vs.find? (·.1 == i)).map (move r) := by
  rw [List.find?_map]
  have h : (fun v : Cell => v.1 == r.move i) ∘ move r = fun v => v.1 == i := by
    funext v
    simp [move, Rule.move]
  rw [h]

theorem aligned (r : Rule) (i : Nat) : r.move i % 8 = i % 8 := by
  simp [Rule.move, Nat.add_mod]

/-- Move the scratch state through an arbitrary executor continuation. -/
theorem bindMap {ε α β γ : Type} (m : α → β) (e : Except ε α) (k : β → Except ε γ) :
    (e.map m >>= k) = (e >>= fun s => k (m s)) := by
  cases e <;> rfl

variable {ι α : Type} [DecidableEq ι] {edit : Rule → ι → ι}

theorem planned (is : List ι) (plan : ι → Rule) :
    packets edit is (is.map (fun i => edit (plan i) i)) (is.map plan) = true := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [packets, ih]

/-- The first match agrees for any continuation factoring through the packet step. -/
theorem firstHit (pc : ι → Nat) (k : ι → α) (addr : Nat)
    (hp : ∀ r i, pc (edit r i) = pc i) (hk : ∀ r i, k (edit r i) = k i)
    {is js : List ι} {rs : List Rule} (h : packets edit is js rs = true) :
    (js.find? (fun j => pc j == addr)).map k = (is.find? (fun i => pc i == addr)).map k := by
  induction is generalizing js rs with
  | nil => cases js <;> cases rs <;> simp_all [packets]
  | cons i is ih =>
    cases js with
    | nil => simp [packets] at h
    | cons j js =>
      cases rs with
      | nil => simp [packets] at h
      | cons r rs =>
        simp only [packets, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [h.1]
        by_cases ha : pc i = addr <;> simp [hp, ha, hk, ih h.2]

end Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate
