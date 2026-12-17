module

public import Silmaril.SSA.RoundNames.Receipt.Cache.Defs
import Silmaril.Proofs.SSA.RoundNames.Receipt.Cache.Fit
import Silmaril.Proofs.SSA.RoundNames.Receipt.Cache.Names
import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms
import Silmaril.SSA.Krishnaswami.Std.Specs.Thms

namespace SSA.Pool.RoundNames.Receipt.Cache.Proofs
open _root_.SSA Nom SepAlg Pool PoolTraces.History
open scoped Pointwise ProdAlg

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat

open Designated.SC.Std

private abbrev Safe := machine.SafeDRev Std.Fml.sem (fun _ => Set.univ) stopping (X := PUnit)

variable {D : Finset Nat} {v : Val Nat} {p : Resource}

private theorem write_safe (out : 3 ∈ D) (hv : v.names ⊆ D) :
    Safe D (publish v) (output (.num 0)) := by
  refine Machine.safeD_baseRev (publish_support out hv) ?_
  intro g z j
  have owned : 3 ∈ (output (.num 0)).1.dom := Std.mem_dom_single 3 _
  have here := mem_dom_left j owned
  constructor
  · erw [mt_step, Std.step_writeD16, ite_eq_left here]
    exact Option.some_ne_none _
  · rintro B b z' ⟨O, step, h, sub, _⟩ _
    erw [mt_step] at step
    obtain ⟨_, rfl⟩ := Std.write_memD16 here step h sub
    have write := Heap.join_set j (Heap.not_mem_right j owned) v
    erw [Std.set_single] at write
    exact ⟨_, write, Machine.safeD_stopRev finish_support (allowed v)⟩

private theorem release_safe (one : 1 ∈ D) (out : 3 ∈ D) (hv : v.names ⊆ D)
    (held : Held Std.Fml.sem 1 invariant (cache v) p (output (.num 0))) :
    Safe D (releaseN 1 (publish v)) p := by
  obtain ⟨cl, _, _, hh, eq, split, ok, j, back⟩ := held
  refine Machine.safeD_releaseRev (release_support one out hv) hh (Std.precise _) split
    (eq.symm ▸ ok) j ?_
  intro p' k
  rw [join_func k back]
  exact write_safe out hv

private theorem fetch_safe (one : 1 ∈ D) (two : 2 ∈ D) (out : 3 ∈ D) (hv : v.names ⊆ D)
    (held : Held Std.Fml.sem 1 invariant (cache v) p (output (.num 0))) : Safe D fetch p := by
  refine Machine.safeD_baseRev (fetch_support one two out) ?_
  intro g z j
  obtain ⟨_, cell⟩ := held.sub.fst.trans (Sub.of_join_left j)
  have here := (Std.of_join_single (l := 2) (v := v) cell).1
  constructor
  · erw [mt_step, Std.step_readD16, here]
    exact Option.some_ne_none _
  · rintro B b z' ⟨O, step, h, sub, _⟩ _
    erw [mt_step] at step
    obtain ⟨_, eb, ez⟩ := Std.read_memD16 here step h sub
    subst b; subst z'
    have more : D ⊆ D ∪ supp z ∪ supp (v, z) := Finset.subset_union_left.trans Finset.subset_union_left
    exact ⟨_, j, release_safe (more one) (more out) (hv.trans more) held⟩

private theorem lookup_safe : Safe reserve lookup (output (.num 0)) := by
  refine Machine.safeD_acquireRev (lookup_support (by decide) (by decide) (by decide))
    (cl := LCell.full false invariant) rfl (split (.num 0)) ?_
  rintro _ ⟨v, rfl⟩ p₁ p' j add
  obtain ⟨a, merge, separate⟩ := join_assoc (join_comm j) add
  have held : Held Std.Fml.sem 1 invariant (cache v) p' (output (.num 0)) :=
    ⟨LCell.full true invariant, a, _, rfl, rfl, join_comm separate, ⟨v, rfl⟩, join_comm merge, split _⟩
  have more : reserve ⊆ reserve ∪ supp (cache v) := Finset.subset_union_left
  have hv : v.names ⊆ reserve ∪ supp (cache v) := by
    rw [cache_names]; exact (Finset.subset_insert _ _).trans Finset.subset_union_right
  exact fetch_safe (more (by decide)) (more (by decide)) (more (by decide)) hv held

public theorem source_valid : ValidRuns machine Std.Fml.sem (fun _ => Set.univ) stopping reserve
    (publish (.name 4)) (output (.num 0)) :=
  (write_safe (by decide) (by decide)).validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)

public theorem target_valid : ValidRuns machine Std.Fml.sem (fun _ => Set.univ) stopping reserve
    lookup (output (.num 0)) :=
  lookup_safe.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)

end SSA.Pool.RoundNames.Receipt.Cache.Proofs
