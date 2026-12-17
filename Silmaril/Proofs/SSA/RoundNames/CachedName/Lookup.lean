module

public import Silmaril.SSA.RoundNames.CachedName.Defs
import Silmaril.SSA.RoundNames.Receipt.Thms
import Silmaril.Proofs.SSA.RoundNames.CachedName.Fit
import Silmaril.Proofs.SSA.RoundNames.CachedName.Names
import Silmaril.Proofs.SSA.RoundNames.CachedName.Safe
import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms
import Silmaril.SSA.Krishnaswami.Std.Specs.Thms

namespace SSA.Pool.RoundNames.Receipt.Cache.Proofs
open _root_.SSA Nom SepAlg Pool PoolTraces.History
open scoped Pointwise ProdAlg

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat

open Designated.SC.Std

variable {E : Env Nat (Heap Nat) Formula PUnit} [MulAction (FinPerm Nat) E.Q] {q : E.Q} {v : Val Nat}

private theorem update {T T' : Tbl Nat (Heap Nat) Formula} {c c' : Code} {p p' : Resource} :
    ((Cfg.one T 0 c p (some result)).withTbl T').setThr 0 c' p' =
      Cfg.one T' 0 c' p' (some result) :=
  one_setThr _ _ _ _ _ _ _ _ _

private noncomputable abbrev inside (v : Val Nat) (c : Code) (p : Resource) :=
  Cfg.one ((table v).lkIns 1 (invariant, .held)) 0 c p (some result)

private theorem beginLookup (hf : Fits Std.Fml.sem (initial v lookup) (E.part q))
    (known : Known E reserve (initial v lookup) q) (hv : v.names ⊆ reserve) :
    ∃ p s, Held Std.Fml.sem 1 invariant (cache v) p (output (.num 0)) ∧
      Logged machine Std.Fml.sem E [] [s] (reserve, initial v lookup, q) (reserve, inside v fetch p, q) ∧
      Fits Std.Fml.sem (inside v fetch p) (E.part q) := by
  obtain ⟨z, fit⟩ := hf
  have hit : (initial v lookup).pool.val 0 = some (lookup, output (.num 0)) := FMap.val_single_self _ _
  have free : (initial v lookup).lk.val 1 = some (invariant, .free (cache v)) := FMap.val_insert_self _ _ _
  obtain ⟨_, _, p, _, _, act⟩ := fit.acquire hit (cm := LCell.full false invariant) rfl (split (.num 0)) free
  obtain ⟨_, held, eq, _⟩ := Held.of_acquire act fit.good
  rw [free] at eq
  cases eq
  have step := Step.acquire (M := machine) (g := E.part q) (κ := fun _ => fetch) hit act
  erw [update] at step
  have path := Logged.step (Logged.refl (reserve, initial v lookup, q)) fit step (Finset.disjoint_empty_left _)
  have hc : supp (cache v) ⊆ reserve := by rw [cache_names]; exact Finset.insert_subset (by decide) hv
  erw [Finset.union_eq_left.mpr hc, Finset.union_eq_left.mpr (Receipt.heap_known known fit)] at path
  exact ⟨p, _, held, path, step.fits ⟨_, fit⟩⟩

private theorem readCache {p : Resource} (hf : Fits Std.Fml.sem (inside v fetch p) (E.part q))
    (known : Known E reserve (inside v fetch p) q) (hv : v.names ⊆ reserve)
    (held : Held Std.Fml.sem 1 invariant (cache v) p (output (.num 0))) :
    EStep machine Std.Fml.sem E.part (reserve, inside v fetch p, q)
      (reserve, inside v (releaseN 1 (publish v)) p, q) ∧
      Fits Std.Fml.sem (inside v (releaseN 1 (publish v)) p) (E.part q) := by
  obtain ⟨z, fit⟩ := hf
  have hit : (inside v fetch p).pool.val 0 = some (fetch, p) := FMap.val_single_self _ _
  obtain ⟨_, rest, j⟩ := fit.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hit))
  rw [Cfg.part_thr_of hit] at j
  obtain ⟨_, part⟩ := held.sub.fst.trans (Sub.of_join_left j.1)
  have here := (Std.of_join_single (l := 2) (v := v) part).1
  have act : machine.ActStep (readA 2) z.1 ∅ v z.1 := by
    refine ⟨{Res.mk ∅ (v, z.1)}, ?_, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    erw [mt_step, Std.step_readD16, here]
    rfl
  have step := Step.base (sem := Std.Fml.sem) (M := machine) (k := .inl Std.SEOpD16.read)
    (v := (2 : Nat)) (κ := fun v => releaseN 1 (publish v)) hit rest j act j.1
  have upd : (inside v fetch p).setThr 0 (releaseN 1 (publish v)) p =
      inside v (releaseN 1 (publish v)) p := update (T := (inside v fetch p).toTbl)
  erw [upd] at step
  have edge := EStep.mk (D := reserve) fit step (Finset.disjoint_empty_left _)
  have hz := Receipt.heap_known known fit
  have sub : supp z.1 ∪ supp (v, z.1) ⊆ reserve := by
    rw [supp_prod, Val.supp_eq]
    exact Finset.union_subset hz (Finset.union_subset hv hz)
  erw [Finset.union_eq_left.mpr sub, Finset.union_eq_left.mpr hz] at edge
  exact ⟨edge, step.fits ⟨_, fit⟩⟩

private theorem endLookup {p : Resource} (hf : Fits Std.Fml.sem (inside v (releaseN 1 (publish v)) p) (E.part q))
    (known : Known E reserve (inside v (releaseN 1 (publish v)) p) q)
    (held : Held Std.Fml.sem 1 invariant (cache v) p (output (.num 0))) :
    EStep machine Std.Fml.sem E.part (reserve, inside v (releaseN 1 (publish v)) p, q)
      (reserve, initial v (publish v), q) := by
  obtain ⟨z, fit⟩ := hf
  let σ := inside v (releaseN 1 (publish v)) p
  have hit : σ.pool.val 0 = some (releaseN 1 (publish v), p) := FMap.val_single_self _ _
  have here : σ.lk.val 1 = some (invariant, .held) := FMap.val_insert_self _ _ _
  have step := Step.release (M := machine) (g := E.part q) (κ := fun _ => publish v) hit (held.release here)
  have back : σ.toTbl.lkIns 1 (invariant, .free (cache v)) = table v := by
    simp only [σ, Cfg.one, table, Tbl.lkIns, FMap.insert_insert]
  erw [back, update] at step
  have edge := EStep.mk (D := reserve) fit step (Finset.disjoint_empty_left _)
  erw [Finset.union_empty, Finset.union_eq_left.mpr (Receipt.heap_known known fit)] at edge
  exact edge

/-- The private prelude restores the whole start, including scheduler knowledge. -/
public theorem prelude (hv : v.names ⊆ reserve) (named : E.Named reserve)
    (state : Supports (↑reserve : Set Nat) q) (eq : E.part q = frame) :
    Along machine Std.Fml.sem E [] (reserve, initial v lookup, q) (reserve, initial v (publish v), q) := by
  have known := (start hv named state).known target_valid.sup
  obtain ⟨_, _, held, first, hf⟩ := beginLookup (eq.symm ▸ fits v lookup) known hv
  have k := Known.reach Heap.w1 (reach_iff.mpr ⟨[], first.along⟩) known
  obtain ⟨second, hf'⟩ := readCache hf k hv held
  have third := endLookup hf' (Known.step Heap.w1 k second) held
  exact .step (.step first.along second) third

public theorem fixed : CoversAt machine Std.Fml.sem reserve
    (initial (.name 4) (publish (.name 4))) (initial (.name 4) lookup) frame := by
  rintro E _ q q' named state eq ⟨D, σ, path⟩
  have before := prelude (v := .name 4) (by decide) named state eq
  exact ⟨D, σ, (reach_iff.mpr ⟨[], before⟩).trans path⟩

end SSA.Pool.RoundNames.Receipt.Cache.Proofs
