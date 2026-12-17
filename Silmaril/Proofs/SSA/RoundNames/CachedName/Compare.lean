module

public import Silmaril.SSA.RoundNames.CachedName.Defs
import Silmaril.SSA.RoundNames.Receipt.Thms
import Silmaril.Proofs.SSA.RoundNames.CachedName.Fit
import Silmaril.Proofs.SSA.RoundNames.CachedName.Names
import Silmaril.Proofs.SSA.RoundNames.CachedName.Safe
import Silmaril.Proofs.SSA.RoundNames.CachedName.Lookup
import Silmaril.Proofs.SSA.RoundNames.CachedName.Publish

namespace SSA.Pool.RoundNames.Receipt.Cache.Proofs
open _root_.SSA Nom SepAlg Pool PoolTraces.History
open scoped Pointwise ProdAlg

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat

private theorem pers : ∀ a, machine.PersAct a :=
  Designated.Ref.Model.mt_persAct Std.localActD16 Heap.w1

public theorem supported {v : Val Nat} (hv : v.names ⊆ reserve) :
    Start (collect.test reserve) reserve (table v) 0 (output (.num 0)) (some result) (collect.atPos reserve 0) :=
  start hv collector.named (PoolScripts.supports_at (i := 0) collector.initial)

public theorem edit : Patch Std.Fml.sem 4 keys (table (.name 4)) (table (.name 5)) := by
  refine ⟨fun a => ?_, fun _ => .inl rfl⟩
  by_cases eq : a = 1
  · subst a
    right
    exact ⟨invariant, cache (.name 4), cache (.name 5), FMap.val_insert_self _ _ _, FMap.val_insert_self _ _ _,
      by simp [keys], by simp [cache_names], ⟨rfl, rfl⟩, ⟨_, rfl⟩⟩
  · left; simp [table, Tbl.lkIns, eq]

public theorem supplied : Stored 4 (table (.name 4)) :=
  .inr ⟨1, invariant, cache (.name 4), FMap.val_insert_self _ _ _, by simp [cache_names]⟩

public theorem cleared : ¬ Stored 4 (table (.name 5)) := by
  rintro (⟨a, Q, p, hit, hw⟩ | ⟨a, Q, p, hit, hw⟩)
  · by_cases eq : a = 0 <;> simp [table, Tbl.nil, Tbl.lkIns, Tbl.thIns, eq] at hit
  · by_cases eq : a = 1 <;> simp [table, Tbl.nil, Tbl.lkIns, Tbl.thIns, eq] at hit
    obtain ⟨_, rfl⟩ := hit
    simp [cache_names] at hw

/-- The same public read becomes impossible when the cache contains 5. -/
public theorem distinguished :
    ¬ Covers machine Std.Fml.sem (collect.test reserve) reserve (initial (.name 5) lookup)
      (collect.atPos reserve 0) (collect.atPos reserve 1) := by
  rintro ⟨D, σ, path⟩
  have src := (PoolScripts.reach_literal_iff (s := (reserve, initial (.name 5) lookup))
    (t := (D, σ)) collector).mp path
  have prior := leR_source Heap.w1 pers Designated.SC.Std.mt_noInvent (LeR.refl target_valid)
    (Finset.Subset.refl _) (supported (v := .name 5) (by decide)) (fun _ => subset_rfl)
    (fits (.name 5) lookup) (apart _) (by decide) src
  let e := collect.readEvent reserve (fun π => ∀ a ∈ reserve, π a = a) 0
  have given : 4 ∈ e.label.given := by change 4 ∈ supp (output (.name 4)); simp [output_names]
  rcases prior [] e [] rfl given with old | ⟨_, bad, _⟩
  · exact cleared old
  · cases bad

public theorem changed :
    ¬ CoversAt machine Std.Fml.sem reserve
      (initial (.name 5) (publish (.name 4))) (initial (.name 5) lookup) frame := by
  intro cover
  obtain ⟨_, D, σ, path⟩ := collection (.name 5)
  exact distinguished (cover (collect.test reserve) _ _ collector.named
    (supported (v := .name 5) (by decide)).state rfl ⟨D, σ, reach_iff.mpr ⟨_, path.along⟩⟩)

public theorem counterexample :
    CoversAt machine Std.Fml.sem reserve (initial (.name 4) (publish (.name 4))) (initial (.name 4) lookup) frame ∧
    Apart 4 (initial (.name 4) lookup) ∧ Exposed keys 4 (stopped (.name 4)).toTbl frame ∧
    ∃ N D, Logged machine Std.Fml.sem (collect.test reserve) [] (turns (.name 4) N)
      (reserve, initial (.name 4) (publish (.name 4)), collect.atPos reserve 0)
      (D, stopped (.name 4), collect.atPos reserve 0) ∧ ∀ t ∈ turns (.name 4) N, ¬ t.took Std.Fml.sem 4 := by
  obtain ⟨N, D, path, _⟩ := publication (.name 4)
  exact ⟨fixed, apart _, exposed _, N, D, path, no_receipt _ _ _⟩

public theorem not_ordered :
    ¬ LeR machine Std.Fml.sem stopping reserve (publish (.name 4)) lookup (output (.num 0)) := by
  intro ord
  obtain ⟨N, _, path, _⟩ := publication (.name 4)
  obtain ⟨t, ht, took⟩ := leR_took (f := id) pers Designated.SC.Std.mt_noInvent ord
    (Finset.Subset.refl _) (by decide) (supported (v := .name 4) (by decide))
    (fits _ _) (fun _ => subset_rfl) (apart _) path (exposed _) edit cleared
    (supported (v := .name 5) (by decide)) ⟨rfl, rfl⟩ (by simp)
  exact no_receipt _ N 4 t ht took

end SSA.Pool.RoundNames.Receipt.Cache.Proofs
