module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Trees
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Entry
import Silmaril.SSA.MemoryDialects.Typed.Ownership.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped Pointwise ProdAlg
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

open MixedScheduler (Issue site Site)
open InfiniteScheduler (Sig)
open Silmaril.SSA.MemoryDialects.Typed (continuation)
open Silmaril.X86.MemoryModel.Tso (Execution)

-- The tree-update argument follows the MixedScheduler example of
-- Krishnaswami's Std.prog2. Here both writes are enabled before join.
private abbrev Scheduler := RAModelBridge.Scheduler Nat (Val Nat)

private theorem resume {σ : Scheduler} {i : Thr Nat} {k : InfiniteScheduler.Sig.Act}
    {f : InfiniteScheduler.Sig.R k → T} (ht : σ.tree i = some (SSA.Tree.node k f)) (b : InfiniteScheduler.Sig.R k) :
    (σ.setTree i (f b)).tree i = some (f b) :=
  St.tree_setTree_self (St.mem_threads.mpr ⟨_, ht⟩) (continuation ht b)

private structure PairAt (cut : Site (Val Nat)) (t : Nat) (p c : T) : Prop where
  main : cut.pool.tree Thr.main = some p
  child : cut.pool.tree (.inl t) = some c
  dom : cut.pool.thr.dom = {t}
  mode : cut.pool.mode t = some .joinable

variable {cut : Site (Val Nat)} {t a : Nat} {p c : T}

private theorem distinct : Thr.main ≠ Sum.inl t := fun h => nomatch h

private theorem spawn (a : Nat) :
    ∃ cut : Site (Val Nat), Issue 0 (site (source a)) (.sync 0 (.spawn (a + 2))) cut ∧
      PairAt cut (a + 2) (parent a (a + 2)) (worker a) := by
  let t := a + 2
  have fresh : t ∉ (source a).known := by
    change t ∉ insert 0 (supp (heap a))
    simp [heap_names, t]
  obtain ⟨_, _, _, _, rel, _, sub, _⟩ := certified a
  have outside : t ∉ supp (𝔸 := Nat) (source a).pool := fun h => fresh (sub (supp_subset rel.corr.supports h))
  have here := atFork a
  unfold forked at here
  let σ := (source a).pool.setTree Thr.main (parent a t)
  let cut : Site (Val Nat) := ⟨σ.addThr t (worker a), (source a).known ∪ {t}⟩
  refine ⟨cut, .fork (i := Thr.main) (q := site (source a)) (a := t) here outside fresh, ?_, ?_, ?_, ?_⟩
  · exact (St.tree_addThr_of_ne distinct _).trans (resume here (.inl t))
  · exact St.tree_addThr_self _ t (continuation here (.inr .unit))
  · change (σ.addThr t _).thr.dom = {t}
    simp [σ, source, RAModelBridge.start, RAModelBridge.startAt, St.thr_dom_addThr, St.thr_dom_setTree,
      St.thr_init, FMap.empty]
  · exact St.mode_addThr_self _ _ _

private theorem parent_step (h : PairAt cut t (parent a t) c) :
    ∃ cut' : Site (Val Nat), Issue 0 cut (.mem (.store 0 (a + 1) [2])) cut' ∧ PairAt cut' t (wait a t) c := by
  have node := h.main
  unfold parent at node
  let cut' : Site (Val Nat) := ⟨cut.pool.setTree Thr.main (wait a t), cut.known⟩
  exact ⟨cut', .mem (.write (b := 2) node), resume node .unit,
    (St.tree_setTree_of_ne distinct.symm _).trans h.child,
    (St.thr_dom_setTree ..).trans h.dom, (St.mode_setTree ..).trans h.mode⟩

private theorem child_step (h : PairAt cut t p (worker a)) :
    ∃ cut' : Site (Val Nat), Issue 0 cut (.mem (.store t a [1])) cut' ∧ PairAt cut' t p doneChild := by
  have node := h.child
  unfold worker at node
  let cut' : Site (Val Nat) := ⟨cut.pool.setTree (.inl t) doneChild, cut.known⟩
  exact ⟨cut', .mem (.write (b := 1) node), (St.tree_setTree_of_ne distinct _).trans h.main,
    resume node .unit, (St.thr_dom_setTree ..).trans h.dom, (St.mode_setTree ..).trans h.mode⟩

private theorem collect (h : PairAt cut t (wait a t) doneChild) :
    ∃ cut' : Site (Val Nat), Execution (Issue 0) cut [.sync t .finish, .sync 0 (.join t), .mem (.load 0 a [1])] cut' ∧
      cut'.pool.Done (Val.num 1) := by
  have finish : Issue 0 cut (.sync t .finish) cut := .finish h.child (.inr ⟨_, rfl⟩)
  have ready : cut.pool.JoinReady t := St.joinReady_iff.mpr ⟨h.mode, _, h.child, .inr ⟨_, rfl⟩⟩
  let joined : Site (Val Nat) := ⟨(cut.pool.setTree Thr.main (readback a)).dropThr t, cut.known⟩
  have join : Issue 0 cut (.sync 0 (.join t)) joined := .join h.main ready
  have main : joined.pool.tree Thr.main = some (readback a) :=
    (St.tree_dropThr_of_ne distinct).trans (resume h.main .unit)
  let last : Site (Val Nat) := ⟨joined.pool.setTree Thr.main (SSA.Tree.ret (.num 1)), cut.known⟩
  have read : Issue 0 joined (.mem (.load 0 a [1])) last := .mem (.read (b := 1) main)
  have ret : last.pool.tree Thr.main = some (SSA.Tree.ret (.num 1)) := resume main (.num 1)
  have alone : last.pool.thr.dom = ∅ := by
    simp [last, joined, St.thr_dom_setTree, St.thr_dom_dropThr, h.dom]
  refine ⟨last, .cons finish (.cons join (.cons read (.nil _))), Option.some.inj ret, ?_⟩
  intro j _ hj
  have hm := (last.pool.thr.hdom j).mpr (by rw [hj]; exact Option.some_ne_none _)
  simp [alone] at hm

theorem issues (a : Nat) (first : Bool) :
    ∃ cut : Site (Val Nat), Execution (Issue 0) (site (source a)) (word a first) cut ∧ cut.pool.Done (Val.num 1) := by
  obtain ⟨_, fork, pair⟩ := spawn a
  cases first
  · obtain ⟨_, wr, h⟩ := parent_step pair
    obtain ⟨_, wr', h'⟩ := child_step h
    obtain ⟨cut, tail, ret⟩ := collect h'
    exact ⟨cut, .cons fork (.cons wr (.cons wr' tail)), ret⟩
  · obtain ⟨_, wr, h⟩ := child_step pair
    obtain ⟨_, wr', h'⟩ := parent_step h
    obtain ⟨cut, tail, ret⟩ := collect h'
    exact ⟨cut, .cons fork (.cons wr (.cons wr' tail)), ret⟩

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Proofs
