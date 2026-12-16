module

public import Silmaril.SSA.ResetReflection.Exit.Defs
import Silmaril.SSA.ExecutionComparison.Names.Thms

/-! Failure of the premise-only reading on an inhabited heap. -/

public section

namespace SSA.ResetReflection.Proofs

open Nom SepAlg Ref SSA.Std Silmaril.SSA.FixIgnores HeapExample Exit ResetSimulation.Spin
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N]

private theorem sound {j : Judg (model N) (HeapTypicality.effects N)}
    (d : Der (Std.specs N) (HeapTypicality.effects N) j) : j.Valid :=
  d.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ e => e.elim)

private theorem no_empty_return {u : RTm (model N) ctx label (.lab label)}
    {γ : (model N).env ctx} {x y : (model N).ty flag}
    (ex : (model N).M.ExitsTo (u.den γ x) (HeapExample.cell (addr γ) 0)
      (Res.mk ∅ (y, HeapExample.cell (addr γ) 0))) :
    ¬ TypLab emptyExit u invariant := by
  intro h
  let w := HeapExample.cell (addr γ) 0
  obtain ⟨B, z, v, run, rep⟩ := ex
  obtain ⟨C, z', h', w', eq, fg, avoid, j, ok⟩ := (h γ x w (start γ x 0) emp w (join_emp w)).2 _ _ _ run
  have other : Avoids ∅ (emptyExit.post γ) :=
    ⟨_, emptyExit.supports_post γ, Finset.disjoint_empty_left _⟩
  obtain ⟨p, jp, hp⟩ := ExecutionComparison.Names.frame_rep (eq.symm.trans rep.symm) avoid other fg
    (Finset.disjoint_empty_left _) j ok
  change p = emp at hp
  have e := congrArg (fun h : Heap N => h.val (addr γ)) ((join_func jp (join_emp p)).trans hp)
  change (HeapExample.cell (addr γ) 0).val (addr γ) = none at e
  simp [HeapExample.cell, Heap.single_val] at e

theorem untyped_handler : ¬ TypLab (emptyExit (N := N)) .stoup invariant := by
  let γ : (model N).env ctx := (.unit, Classical.arbitrary N)
  let x : (model N).ty flag := .inr .unit
  exact no_empty_return (γ := γ) (x := x) (y := x) ⟨_, _, _, .ret _ _, rfl⟩

theorem untyped_loop : ¬ TypLab (emptyExit (N := N)) (.fix .stoup body) invariant :=
  no_empty_return (two_rounds (.unit, Classical.arbitrary N) 0 0)

theorem neither_endpoint :
    ¬ TypLab (emptyExit (N := N)) (.fix .stoup body) invariant ∧
    ¬ TypLab (emptyExit (N := N)) (hv owns (.fix .stoup body)) invariant := by
  have eq := sound (ResourceLaws.cell_premise (Std.specs N))
  exact ⟨untyped_loop, fun h => untyped_loop
    ((endpoint_iff equivariant noInvent Heap.w1 w2 precise eq).mpr h)⟩

theorem premise_alone :
    Der (Std.specs N) (HeapTypicality.effects N)
      (.eqLab (.prod invariant invariant) (onBack owns body) (hv owns (onBack owns body)) invariant) ∧
    ¬ Der (Std.specs N) (HeapTypicality.effects N)
      (.eqLab emptyExit (.fix .stoup body) (hv owns (.fix .stoup body)) invariant) :=
  ⟨ResourceLaws.cell_premise _, fun d => untyped_loop (sound d).1.typ⟩

theorem unused_exit :
    Der (Std.specs N) (HeapTypicality.effects N)
      (.eqLab (.prod invariant invariant) (onBack owns repeatRound) (hv owns (onBack owns repeatRound)) invariant) ∧
    Der (Std.specs N) (HeapTypicality.effects N)
      (.eqLab emptyExit (.fix .stoup repeatRound) (hv owns (.fix .stoup repeatRound)) invariant) :=
  ⟨ResetSimulation.Spin.premise _, silent_stoup (BaseStructure.heapSubst N) precise⟩

end SSA.ResetReflection.Proofs
