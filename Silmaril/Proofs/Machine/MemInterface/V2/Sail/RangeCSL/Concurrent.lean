module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent.Proofs

open _root_.SSA Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {V : Type} (fresh : BitVec 8 → V) (policy : Bulk.Policy)
variable {h f w : Resource V} {c : Bulk.Call}

theorem support_heap (w : Resource V) : supp (𝔸 := Nat) w = ∅ := by
  exact Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)

theorem support_reply (r : Bulk.Outcome) : supp (𝔸 := Nat) r = ∅ := by
  exact Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)

theorem support_result (o : Res Nat (Bulk.Outcome × Resource V)) :
    supp (𝔸 := Nat) o = ∅ := by
  induction o using Res.ind with
  | h B x =>
    have eq : supp (𝔸 := Nat) x = ∅ :=
      Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)
    rw [Res.supp_mk, eq, Finset.empty_sdiff]

theorem w1 : NomSepAlg.W1 Nat (Resource V) := by
  intro h g w _
  simp only [support_heap, Finset.union_self]

theorem noInvent : (machine fresh policy).NoInvent := by
  intro a w O _ o _
  exact (support_result o).symm ▸ Finset.empty_subset _

theorem equivariant : (machine fresh policy).Equivariant := by
  intro π a w
  have eq (o : Res Nat (Bulk.Outcome × Resource V)) : π • o = o :=
    smul_eq_of_fixes_supp (by rw [support_result]; simp)
  have act : π • a = a := by
    obtain ⟨k, v⟩ := a
    cases k <;> rfl
  change (machine fresh policy).step (π • a) w = _
  rw [act]
  cases (machine fresh policy).step a w with
  | none => rfl
  | some O =>
    change some O = some ((fun o : Res Nat (Bulk.Outcome × Resource V) => π • o) '' O)
    simp only [eq]
    exact congrArg some (Set.image_id' O).symm

theorem success (ok : Bulk.Allowed policy c) (owns : OwnsCall w c) :
    (machine fresh policy).step ⟨Action.bulk, c⟩ w =
      some {Res.mk ∅ (Bulk.Outcome.ok c.dst, after fresh c w)} := by
  exact ite_eq_left ⟨ok, owns⟩

theorem domain (c : Bulk.Call) (w : Resource V) :
    (machine fresh policy).step ⟨Action.bulk, c⟩ w ≠ none ↔
      Bulk.Allowed policy c ∧ OwnsCall w c := by
  by_cases o : Bulk.Allowed policy c ∧ OwnsCall w c <;> simp [machine, step, o]
  · exact Option.some_ne_none _
  · rfl

theorem localAct : ∀ a, (machine fresh policy).LocalAct a := by
  rintro ⟨k, c⟩
  cases k with
  | choice => cases c; exact (scheduler fresh policy).localAct
  | bulk =>
    change Bulk.Call at c
    constructor
    · intro h f w enabled j
      obtain ⟨ok, o⟩ := (domain fresh policy c h).mp enabled
      exact (domain fresh policy c w).mpr ⟨ok, owns_join j o⟩
    · intro h f w O B b w' enabled j run mem sub _ _
      obtain ⟨ok, o⟩ := (domain fresh policy c h).mp enabled
      rw [success fresh policy ok (owns_join j o)] at run
      obtain rfl := Option.some.inj run
      obtain ⟨eq, _⟩ := res_eq_empty (Set.mem_singleton_iff.mp mem) sub
      obtain ⟨_, rfl⟩ := Prod.mk.inj eq
      exact ⟨_, after_frame fresh j o⟩
    · intro h f w O B b w' h' g z enabled j run mem sub _ _ j' k _
      obtain ⟨ok, o⟩ := (domain fresh policy c h).mp enabled
      rw [success fresh policy ok (owns_join j o)] at run
      obtain rfl := Option.some.inj run
      obtain ⟨eq, rfl⟩ := res_eq_empty (Set.mem_singleton_iff.mp mem) sub
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain rfl := join_cancel j' (after_frame fresh j o)
      exact ⟨_, _, after_frame fresh k o, success fresh policy ok (owns_join k o), rfl⟩

theorem spec_valid : (spec fresh policy).Valid False := by
  rintro (c : Bulk.Call) (h : Resource V) part ⟨ok, o, e⟩ g w j
  subst part
  refine ⟨_, success fresh policy ok (owns_join j o), Set.singleton_ne_empty _, ?_⟩
  rintro _ rfl
  refine ⟨∅, Bulk.Outcome.ok c.dst, after fresh c h, after fresh c w,
    rfl, Finset.disjoint_empty_left _, after_frame fresh j o, ⟨rfl, rfl⟩, ?_, False.elim⟩
  have eq : supp (𝔸 := Nat) (Bulk.Outcome.ok c.dst, after fresh c h) = ∅ :=
    Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)
  exact eq.symm ▸ Finset.empty_subset _

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent.Proofs
