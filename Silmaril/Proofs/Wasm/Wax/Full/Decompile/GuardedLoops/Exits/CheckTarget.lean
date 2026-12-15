module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Targets
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Range
import all Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.TargetCheck

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open Target Validate
open GuardedLoops.Slots (start pair)

section

attribute [local cbv_opaque] ltypes Array.setIfInBounds
set_option maxRecDepth 8192

private theorem blockOK {r ls v ts us}
    (h : checkSeq (tctx r ([] :: ls)) { init := v } ts = .ok { init := v }) :
    checkSeq (tctx r ls) { init := v } (.block () none ts :: us) =
      checkSeq (tctx r ls) { init := v } us := by
  conv at h => lhs; cbv
  cbv
  erw [h]
  cbv

private theorem stepOK (ls : List (List BValType)) (r a : Nat) (b : ls[1]? = some []) (h : a < 2 + r) (v : Array Bool) :
    checkSeq (tctx r ls) { init := v } (updateOnly a) =
      .ok { unr := true, init := v.setIfInBounds a true } := by
  have ga := getTy h
  have gk := getTy (i := 1) (r := r) (by omega)
  conv at ga => lhs; cbv
  conv at gk => lhs; cbv
  conv at b => lhs; cbv
  repeat' (cbv; first | erw [ga] | erw [gk] | erw [b])
  cbv

private theorem branchOK {ls r d ts v} (e : ls[d]? = some []) :
    checkSeq (tctx r ls) { init := v } (.localGet 1 :: .brIf d :: ts) =
      checkSeq (tctx r ls) { init := v } ts := by
  have gk := getTy (i := 1) (r := r) (by omega)
  conv at gk => lhs; cbv
  conv at e => lhs; cbv
  cbv
  erw [gk]
  cbv
  erw [e]
  cbv

private theorem checkTarget {r c n ls t} (p : Tree) (g : Scoped n p) (h : Within r c p.layout)
    (e : Targets t n ls) (b : ls[1]? = some []) (v : Array Bool) :
    ∃ u, checkSeq (tctx r ls) { init := v } (numericAt t c p) = .ok { unr := true, init := u } := by
  induction p generalizing t c n ls v with
  | step => exact ⟨_, stepOK ls r _ b h.active v⟩
  | exit i => exact ⟨_, tail ls r _ _ (e i g) b h.active v⟩
  | before i p ih =>
    obtain ⟨u, hu⟩ := ih g.2.2 h e b v
    exact ⟨u, (branchOK (e i g.1)).trans hu⟩
  | op a p ih =>
    obtain ⟨u, hu⟩ := ih g h.op e b (v.setIfInBounds _ true)
    exact ⟨u, (onePair ls r _ _ h.pair.1 h.pair.2 v _).trans hu⟩
  | nest q p iq ip =>
    obtain ⟨w, hw⟩ := iq g.1 h.inner (wrappedTargets e) rfl v
    obtain ⟨u, hu⟩ := ip g.2 h.rest e b v
    exact ⟨u, (blockOK (child r _ h.active ([] :: ls) v w _ [] hw)).trans hu⟩
  | bare q p iq ip =>
    obtain ⟨w, hw⟩ := iq g.1 h.inner (bareTargets e) rfl v
    obtain ⟨u, hu⟩ := ip g.2 h.rest e b v
    exact ⟨u, (child r _ h.active ls v w _ _ hw).trans hu⟩

end

private theorem scan (t : Trail) (p : Tree) (c : GuardedLoops.Slots.Cursor) :
    uncovered? (numericAt t c p) = none ∧ exprProposals (numericAt t c p) = [] := by
  induction p generalizing t c with
  | step | exit => cbv
  | before i p ih =>
    simp only [numericAt, uncovered?, exprProposals, preorderList, Target.Instr.preorder]
    exact ih _ _
  | op a p ih =>
    simp only [numericAt, pair, List.cons_append, List.nil_append, uncovered?, exprProposals,
      preorderList, Target.Instr.preorder]
    exact ih _ _
  | nest q p iq ip | bare q p iq ip =>
    have a (u : Trail) := (iq u c).1
    have b (u : Trail) := (iq u c).2
    obtain ⟨j, k⟩ := ip t (GuardedLoops.Slots.leave c (finish c q.layout))
    unfold uncovered? at a j
    unfold exprProposals at b k
    simp only [numericAt, enclose, wrap, uncovered?, exprProposals, preorderList, Target.Instr.preorder,
      List.cons_append, List.nil_append, List.append_nil, List.find?_cons, List.find?_append,
      List.flatMap_cons, List.flatMap_append, a, b, j, k]
    cbv
    exact ⟨rfl, trivial⟩

private theorem pre (w : Root) (xs : Tree) :
    uncovered? (codeOf xs w) = none ∧ exprProposals (codeOf xs w) = [] := by
  cases w <;> {
    simp only [codeOf, enclose, wrap, uncovered?, exprProposals, preorderList, Target.Instr.preorder,
      List.cons_append, List.nil_append, List.append_nil]
    obtain ⟨h, g⟩ := scan .base xs start
    unfold uncovered? at h
    unfold exprProposals at g
    simp only [List.find?_cons, List.find?_append, List.flatMap_cons, List.flatMap_append, h, g]
    cbv
    exact ⟨rfl, trivial⟩
  }

attribute [local cbv_opaque] codeOf numericAt Tree.layout uncovered? exprProposals count Array.ofFn
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem checked (w : Root) (xs : Tree) (s : Scoped w.arity xs) : checkModule (payload xs w) false = .ok := by
  obtain ⟨h, g⟩ := pre w xs
  unfold payload
  have p := noprops (count xs.layout)
  have a := allOk (count xs.layout) (moduleCtx (GuardedLoops.target .exit) false)
  conv at p => lhs; cbv
  conv at a => lhs; cbv
  repeat' (cbv; first | erw [h] | erw [g] | erw [p] | erw [a])
  cbv
  have hu (v : Array Bool) := Classical.choose_spec (checkTarget xs s (whole xs.layout) (rootVoids w) rfl v)
  cases w <;> {
    conv at hu => intro v; lhs; cbv
    unfold codeOf
    cbv
    erw [hu]
    cbv
  }

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
