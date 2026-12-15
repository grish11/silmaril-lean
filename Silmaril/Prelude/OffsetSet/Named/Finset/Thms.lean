module

public import Silmaril.Prelude.OffsetSet.Named.Defs

/-! # Lossless finite row sets -/

@[expose] public section

namespace Silmaril.OffsetSet.Named.Finite

variable {L : Type*}

def ofFinset (s : Finset (Row L)) : Finite L :=
  Quotient.liftOn s.val ofList fun _ _ h => Quot.sound (Set.ext fun _ => List.Perm.mem_iff h)

theorem members_ofFinset (s : Finset (Row L)) : (ofFinset s).members = ↑s := by
  obtain ⟨xs, h⟩ := s
  induction xs using Quotient.inductionOn
  rfl

instance : HasFiniteRows L (Finset (Row L)) := HasFiniteRows.ofFn ofFinset

/-- Extract a duplicate-free finset when equality of labels is decidable. -/
def toFinset [DecidableEq L] : Finite L → Finset (Row L) :=
  Quot.lift List.toFinset fun _ _ e =>
    Finset.ext fun p => List.mem_toFinset.trans ((Set.ext_iff.mp e p).trans List.mem_toFinset.symm)

@[simp] theorem coe_toFinset [DecidableEq L] (x : Finite L) :
    (x.toFinset : Set (Row L)) = x.members :=
  Quot.inductionOn x fun _ => Set.ext fun _ => List.mem_toFinset

def finsetEquiv [DecidableEq L] : Finite L ≃ Finset (Row L) where
  toFun := toFinset
  invFun := ofFinset
  left_inv x := ext ((members_ofFinset _).trans (coe_toFinset x))
  right_inv s := Finset.coe_injective ((coe_toFinset _).trans (members_ofFinset s))

theorem members_finite (x : Finite L) : x.members.Finite := by
  classical
  rw [← coe_toFinset x]
  unfold Set.Finite; infer_instance

end Silmaril.OffsetSet.Named.Finite
