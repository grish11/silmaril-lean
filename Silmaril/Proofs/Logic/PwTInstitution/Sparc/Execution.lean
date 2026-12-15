module

public import Silmaril.Logic.PwTInstitution.Sparc.Defs
public import Silmaril.Semantics.SparcTso.Observation.Thms
import Silmaril.Semantics.SparcTso.Execution.Thms
import Silmaril.Semantics.SparcTso.Buffered.Thms
import Silmaril.Semantics.SparcTso.Footprint.Thms

/-! A finite execution with a flush after each assignment. -/

public section

namespace Silmaril.Proofs.Logic.PwTInstitution.Sparc

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Logic.PwTInstitution.Sparc
open Pomset BState

private abbrev State := BState PwT.Loc Int

private theorem slot_zero (x : PwT.Loc) (v : Int) : Zeta (slot x v) := by
  intro y e h
  by_cases hy : y = x <;> simp [slot, union, gl, bf, hy] at h
  exact h.symm

private theorem rhs_exec {a : Act PwT.Loc Int} {σ req : State}
    (hf : σ.Finite) (hz : req.Zeta) (hs : Sub req σ)
    (ha : (req, BState.empty) ∈ a.footprint) : (σ, σ) ∈ Exec (single.{0} a) := by
  have h := Exec.of_chain (P := single.{0} a) [(.unit, [])] (List.cons_ne_nil _ _)
    (List.pairwise_singleton _ _) (fun _ => List.mem_singleton_self _) (by simp)
    (s := (req, BState.empty)) ?_ hz (fun _ _ h => by cases h) hf hs
  · have eq : upd σ BState.empty = σ := by funext l; rw [upd_apply]; rfl
    rwa [eq] at h
  · change (req, BState.empty) ∈ chainFp [(a, [])]
    simpa only [chainFp, envFp, seqFp_unitFp] using ha

private theorem write_fp (x : PwT.Loc) (u v : Int) :
    (slot x u, slot x v) ∈ chainFp [(Act.bufWrite x v, []), (Act.write x v, [])] := by
  let push : Footstep PwT.Loc Int := (bf x .zero, bf x (.succ v 0))
  let flush : Footstep PwT.Loc Int := (union (gl x u) (bf x (.succ v 0)), slot x v)
  simp only [chainFp, envFp, seqFp_unitFp]
  refine ⟨push, ⟨v, 0, rfl⟩, flush, ⟨u, v, 0, rfl⟩, ?_, ?_⟩
  · rintro (y | y) a b ha hb <;> by_cases h : y = x <;>
      simp_all [push, flush, upd, union, BState.sdiff, bf, gl]
  · apply Prod.ext <;> funext l <;> cases l with
    | glob y | buf y =>
      by_cases h : y = x <;> simp [Footstep.seq, push, flush, slot, upd, union, BState.sdiff, bf, gl, h]

private theorem write_exec {σ : State} (x : PwT.Loc) (u v : Int)
    (hf : σ.Finite) (hs : Sub (slot x u) σ) :
    (σ, upd σ (slot x v)) ∈ Exec (seq (single (.bufWrite x v)) (Buf.pomset [(x, v)])) := by
  let P := seq (single (.bufWrite x v)) (Buf.pomset [(x, v)])
  let a : P.E := ⟨.inl .unit, .inl rfl⟩
  let b : P.E := ⟨.inr (0 : Fin 1), .inr (inferInstanceAs (Finite PUnit))⟩
  apply Exec.of_chain (P := P) [(a, []), (b, [])] (List.cons_ne_nil _ _) ?_ ?_ (by simp)
    (s := (slot x u, slot x v)) (write_fp x u v) (slot_zero x u) (slot_zero x v) hf hs
  · simp only [List.map_cons, List.map_nil, List.pairwise_pair]
    trivial
  · rintro ⟨(l | r), h⟩
    · exact List.mem_cons_self
    · have hr : (r : Fin 1) = (0 : Fin 1) := Fin.eq_zero r
      subst r
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

private theorem assign_exec {σ : State} {e : VExp PwT.Loc Int} {a : Act PwT.Loc Int}
    {x : PwT.Loc} {u v : Int} (hs : Sub (slot x u) σ)
    (ha : (single a, v, []) ∈ e.pb []) (he : (σ, σ) ∈ Exec (single.{0} a)) :
    (σ, upd σ (slot x v)) ∈ (Cmd.assign x e).exec := by
  obtain ⟨Q, hQ, ⟨j⟩⟩ := exists_flushAround_of_pb e.pb ha
  let B := single.{0} (Act.bufWrite x v)
  let F := Buf.pomset [(x, v)]
  have hb : (seq Q B, [(x, v)]) ∈ (Cmd.assign x e).pb [] := ⟨Q, v, [], hQ, rfl⟩
  refine ⟨seq (seq (Buf.pomset []) (seq Q B)) F,
    mem_flushAroundCmd.mpr ⟨[], [], _, _, [(x, v)], rfl, hb, rfl, rfl⟩, ?_⟩
  let trim := (seqCongr Buf.pomsetNil (Iso.refl (seq Q B))).trans (emptySeq _)
  rw [Exec.iso (seqCongr trim (Iso.refl F)), Exec.iso (seqAssoc Q B F)]
  exact Exec.seq ((Exec.iso j).symm ▸ he) (write_exec x u v (Exec.finite he).1 hs)

private theorem seq_exec {σ ρ τ : State} {a b : Program}
    (ha : (σ, ρ) ∈ a.exec) (hb : (ρ, τ) ∈ b.exec) : (σ, τ) ∈ (Cmd.seq a b).exec := by
  obtain ⟨P, hp, ep⟩ := ha
  obtain ⟨Q, hq, eq⟩ := hb
  have h : (seq P Q, []) ∈ (Cmd.seq a b).pb [] := ⟨P, [], Q, [], hp, hq, rfl⟩
  obtain ⟨R, hr, ⟨k⟩⟩ := exists_flushAroundCmd_of_pb (Cmd.seq a b).pb h
  exact ⟨R, hr, (Exec.iso k).symm ▸ Exec.seq ep eq⟩

private theorem memory_finite (c : PwT.Copy) (u v : Int) : (memory c u v).Finite := by
  refine Set.Finite.subset (Set.toFinite
    ({.glob c.src, .glob c.dst, .buf c.src, .buf c.dst} : Set (Locs PwT.Loc))) ?_
  rintro (y | y) h <;> by_cases a : y = c.src <;> by_cases b : y = c.dst <;>
    simp_all [dom, memory, slot, union, gl, bf]

private theorem sub_memory (c : PwT.Copy) (h : c.src ≠ c.dst) (u v : Int) :
    Sub (slot c.src u) (memory c u v) ∧ Sub (slot c.dst v) (memory c u v) := by
  constructor <;> rintro (y | y) z hz <;> by_cases a : y = c.src <;> by_cases b : y = c.dst <;>
    simp_all [memory, slot, union, gl, bf]

private theorem update_memory (c : PwT.Copy) (h : c.src ≠ c.dst) (u v z : Int) :
    upd (memory c u v) (slot c.src z) = memory c z v ∧
    upd (memory c u v) (slot c.dst z) = memory c u z := by
  constructor <;> funext l <;> cases l with
  | glob y | buf y =>
    by_cases a : y = c.src <;> by_cases b : y = c.dst <;>
      simp_all [upd_apply, memory, slot, union, gl, bf]

theorem put_exec (c : PwT.Copy) (i : UInt8) (h : c.src ≠ c.dst) (u v : Int) :
    (memory c u v, memory c (integer i) v) ∈ (program (.put ⟨c.src⟩ i)).exec := by
  let z := integer i
  rw [← (update_memory c h u v z).1]
  apply assign_exec (e := .val z) (v := z) (a := .skip) (sub_memory c h u v).1 rfl
  exact rhs_exec (req := BState.empty) (memory_finite c u v)
    (fun _ _ he => by cases he) (fun _ _ he => by cases he) rfl

theorem initialized_exec (c : PwT.Copy) (i : UInt8) (h : c.src ≠ c.dst) (u v : Int) :
    (memory c u v, memory c (integer i) (integer i)) ∈ (program (initialized c i)).exec := by
  let z := integer i
  apply seq_exec (ρ := memory c z v)
  · exact put_exec c i h u v
  · rw [← (update_memory c h z v z).2]
    apply assign_exec (e := .var c.src) (v := z) (a := .read c.src z)
      (sub_memory c h z v).2 ⟨z, .inr rfl, rfl⟩
    exact rhs_exec (memory_finite c z v) (slot_zero c.src z) (sub_memory c h z v).1 (.inl rfl)

end Silmaril.Proofs.Logic.PwTInstitution.Sparc
