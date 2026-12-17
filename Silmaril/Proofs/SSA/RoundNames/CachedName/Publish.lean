module

public import Silmaril.SSA.RoundNames.CachedName.Defs
import Silmaril.SSA.RoundNames.Receipt.Thms
import Silmaril.Proofs.SSA.RoundNames.CachedName.Fit
import Silmaril.Proofs.SSA.RoundNames.CachedName.Names
import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms
import Silmaril.SSA.Krishnaswami.Std.Specs.Thms

namespace SSA.Pool.RoundNames.Receipt.Cache.Proofs
open _root_.SSA Nom SepAlg Pool PoolTraces.History
open scoped Pointwise ProdAlg

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat

open Designated.SC.Std

private theorem no_node {c c' : Code} {l : Lbl Nat (Heap Nat) Formula} {B N}
    (node : NodeOf c l B N c') : publish (.name 4) ≠ c ∧ finish ≠ c := by
  cases node <;> constructor <;> intro act <;> cases congrArg ActSig.Act.kind (Tree.node_act_inj act)

public theorem no_receipt (v : Val Nat) (N : Finset Nat) (w : Nat) :
    ∀ t ∈ turns v N, ¬ t.took Std.Fml.sem w := by
  simp only [turns, List.mem_cons, List.not_mem_nil, or_false]
  rintro t (rfl | rfl) ⟨c, p, l, _, _, _, hit, node, _⟩
  · exact (no_node node).1 (congrArg Prod.fst (Option.some.inj hit))
  · exact (no_node node).2 (congrArg Prod.fst (Option.some.inj hit))

public theorem exposed (v : Val Nat) : Exposed keys 4 (stopped v).toTbl frame := by
  right
  refine ⟨0, result, output (.name 4), FMap.val_insert_self _ _ _, by simp [keys], ?_, ?_⟩
  · simp [frame, hdl]
  · simp [output_names]

public theorem publication (v : Val Nat) : ∃ N D,
    Logged machine Std.Fml.sem (collect.test reserve) [] (turns v N)
      (reserve, initial v (publish (.name 4)), collect.atPos reserve 0)
      (D, stopped v, collect.atPos reserve 0) ∧ Fits Std.Fml.sem (stopped v) frame := by
  let σ := initial v (publish (.name 4))
  let E := collect.test reserve
  let q := collect.atPos reserve 0
  obtain ⟨z, hz⟩ := fits v (publish (.name 4))
  have hit : σ.pool.val 0 = some (publish (.name 4), output (.num 0)) := FMap.val_single_self _ _
  obtain ⟨e, rest, j⟩ := hz.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hit))
  rw [Cfg.part_thr_of hit] at j
  have owned : 3 ∈ (output (.num 0)).1.dom := Std.mem_dom_single _ _
  have act : machine.ActStep (writeA 3 (.name 4)) z.1 ∅ PUnit.unit (z.1.set 3 (.name 4)) := by
    have here := mem_dom_left j.1 owned
    refine ⟨{Res.mk ∅ (PUnit.unit, z.1.set 3 (.name 4))}, ?_, rfl, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩
    erw [mt_step, Std.step_writeD16, ite_eq_left here]
    rfl
  have new := Heap.join_set j.1 (Heap.not_mem_right j.1 owned) (Val.name 4)
  erw [Std.set_single] at new
  have write := Step.base (sem := Std.Fml.sem) (κ := fun _ => finish) hit rest j act new
  have update : σ.setThr 0 finish (output (.name 4)) = written v :=
    one_setThr (table v) (table v) 0 _ _ _ _ _ _
  erw [update] at write
  have first := Logged.step (Logged.refl (E := E) (reserve, σ, q)) hz write (Finset.disjoint_empty_left _)
  obtain ⟨_, hf⟩ := write.fits ⟨z, hz⟩
  have stop : Step machine Std.Fml.sem (written v) frame 0 ∅ ∅ (stopped v) :=
    .stop (κ := fun _ => ⊥) (FMap.val_single_self _ _) (tokOne_val_self 0 (some result))
      (FMap.val_insert_self _ _ _) (allowed _)
  exact ⟨_, _, .step first hf stop (Finset.disjoint_empty_left _), stop.fits ⟨_, hf⟩⟩

/-- A real join, with the same two private steps and one script line. -/
public theorem collection (v : Val Nat) : ∃ N D σ,
    Logged machine Std.Fml.sem (collect.test reserve)
      (collect.history reserve (fun π => ∀ a ∈ reserve, π a = a) 1) (turns v N)
      (reserve, initial v (publish (.name 4)), collect.atPos reserve 0) (D, σ, collect.atPos reserve 1) := by
  obtain ⟨N, _, path, z, fit⟩ := publication v
  have act : TAct Std.Fml.sem (stopped v).toTbl frame (.join 0 (output (.name 4)))
      ((stopped v).toTbl.thDel 0) (output (.name 4)) :=
    .join 0 result _ (join_comm (join_emp _)) (FMap.val_insert_self _ _ _) (join_comm (join_emp _))
  have mv : Move Std.Fml.sem (stopped v) frame (.node (.join 0 (output (.name 4))))
      ((stopped v).withTbl ((stopped v).toTbl.thDel 0)) (output (.name 4)) :=
    .node (.node trivial act) (Finset.disjoint_empty_left _)
  let e := collect.readEvent reserve (fun π => ∀ a ∈ reserve, π a = a) 0
  have rd := PoolScripts.Read.literal (w := collect) (D := reserve) (i := 0)
    (allow := fun π => ∀ a ∈ reserve, π a = a) (fun _ _ => rfl) rfl
  have done := Logged.move e path (.mk fit ⟨rd, rfl⟩ mv (act.fitsAt_env trivial fit)
    (Finset.disjoint_empty_left _))
  exact ⟨N, _, _, done⟩

end SSA.Pool.RoundNames.Receipt.Cache.Proofs
