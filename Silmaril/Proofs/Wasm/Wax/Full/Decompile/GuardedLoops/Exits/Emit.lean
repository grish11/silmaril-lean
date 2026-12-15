module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Context
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Text
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Emit
import Silmaril.Wasm.Wax.Full.Compile.Lower.Labels.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open Lower Target
open GuardedLoops.Slots (leave pair ref edge start decls)
open GuardedLoops.Source (LoopSites Site)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (restore restored Matches)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source (store typedGet typedStep)

/-- Production passes its partial scan to the picker. Active names are reserved independently. -/
theorem avoids {s : LState} {ns : List String} (hs : ns ⊆ s.labels) (g b ts l) :
    chosen g b ts l s ∉ ns := by
  let avoid := labelsIn (typedGet "n" l.guard g :: typedStep l.step l.operator b :: ts)
  obtain ⟨j, _, _, pick, unused, _⟩ := Lower.Labels.fresh ⟨{}, {}⟩ s avoid
  change Except.ok (chosen g b ts l s, s) = _ at pick
  rw [(Prod.mk.inj (Except.ok.inj pick)).1]
  exact fun mem => unused (List.mem_append_left _ (hs mem))

private theorem blockEmits {rest : List LowerLane} (st : Stable rest)
    {x i s v info is} (z : Site) (hr : s.retLabel = none)
    (h : Source.emitWhile rest i info (entered s x) = .ok (is, restore (entered s x) v)) :
    Source.emitArm rest (typedBlock x z i) info s = .ok ([.block (some x) none is], restore s v) := by
  obtain ⟨ns, locs, alloc, ret, ll⟩ := s
  change ret = none at hr
  subst ret
  rw [st]
  rw [← st] at h
  conv at h => lhs; cbv
  cbv
  erw [h]
  cbv
  cases is <;> simp

attribute [local cbv_opaque] List.lookup store
private theorem branchEmits {s c} (hs : Matches c s) (hr : s.retLabel = none)
    (name z j rest info) :
    Source.emitArm rest (typedBranch name z j) info s = .ok ([.localGet (.id "k"), .brIf (.id name)], s) := by
  cbv
  erw [hs.k]
  cbv
  conv at hr => lhs; cbv
  erw [hr]
  cbv

theorem emitTree {ns p j b ts} (h : Typed ns p j b ts) (n : Nat) (hi : 3 + b < n)
    {s c} (hs : Matches c s) (hr : s.retLabel = none) (he : ns ⊆ s.labels) (x : String) :
    ∃ chunks v, Matches (finish c p.layout) v ∧ Printed ns c x p (chunks.flatten ++ tailText (finish c p.layout).active x) ∧
      ∀ rest, Stable rest → ∀ info,
        ts.mapM (Source.emitArm rest) ⟨store n, info⟩ s = .ok (chunks, v) := by
  induction h generalizing c s x with
  | step => exact ⟨[], s, hs, .step _ _, fun _ _ _ => rfl⟩
  | @exit ns i name z j v =>
    refine ⟨[[.localGet (.id "k"), .brIf (.id name)]], s, hs, .exit _ _ v, ?_⟩
    intro rest _ info
    simp only [List.mapM_cons, bind, ReaderT.bind, StateT.bind, Except.bind, branchEmits hs hr]
    rfl
  | @before ns i name p j b ts z vis _ ih =>
    obtain ⟨ws, v, hv, text, run⟩ := ih hi hs hr he x
    refine ⟨[.localGet (.id "k"), .brIf (.id name)] :: ws, v, hv, .before vis text, ?_⟩
    intro rest stable info
    simp only [List.mapM_cons, bind, ReaderT.bind, StateT.bind, Except.bind, branchEmits hs hr, run rest stable info]
    rfl
  | @op a z ns p j b ts h ih =>
    have ret : (Slots.advanceState c s a).retLabel = none := by cases a <;> exact hr
    have lab : ns ⊆ (Slots.advanceState c s a).labels := by cases a <;> exact he
    obtain ⟨ws, v, hv, text, run⟩ := ih hi (Slots.nextMatch hs a) ret lab x
    refine ⟨pair (R := .text) ref (edge c a) :: ws, v, hv, ?_, ?_⟩
    · simpa [Tree.layout, finish, List.append_assoc] using Printed.op a text
    intro rest stable info
    simp only [List.mapM_cons, bind, ReaderT.bind, StateT.bind, Except.bind,
      Slots.emitOne (a, z) j rest _ hs, run rest stable info]
    rfl
  | @nest ns q p j a b is ts name z l g f iq ip =>
    let u := entered s name
    let y := chosen (3 + j) a is l u
    have lab : name :: ns ⊆ u.labels := by simp [u, entered, he]
    have ha : 3 + a < n := by have := f.grows; omega
    obtain ⟨ws, v, hv, text, run⟩ := iq ha (enterMatch (enterMatch hs name) y) hr
      (fun _ hm => List.mem_cons_of_mem y (lab hm)) y
    let inner := ws.flatten ++ tailText (finish c q.layout).active y
    have hm := Slots.restores hs hv (validEnd hs.valid q.layout).2
    obtain ⟨zs, w, hw, more, next⟩ := ip hi hm hr he x
    refine ⟨[scopedLoop c.active name y inner] :: zs, w, hw, .nest (avoids lab _ _ _ _) text more, ?_⟩
    intro rest st info
    have sub := emitLoop rest info (3 + j) a n is l (enterMatch hs name) hr hv ha (run rest st info)
    have wrap := blockEmits st z hr sub
    simp only [List.mapM_cons, bind, ReaderT.bind, StateT.bind, Except.bind, wrap, next rest st info]
    rfl
  | @bare ns q p j a b is ts l g f iq ip =>
    let y := chosen (3 + j) a is l s
    have ha : 3 + a < n := by have := f.grows; omega
    obtain ⟨ws, v, hv, text, run⟩ := iq ha (enterMatch hs y) hr
      (fun _ hm => List.mem_cons_of_mem y (he hm)) y
    let inner := ws.flatten ++ tailText (finish c q.layout).active y
    have hm := Slots.restores hs hv (validEnd hs.valid q.layout).2
    obtain ⟨zs, w, hw, more, next⟩ := ip hi hm hr he x
    refine ⟨[around c.active y inner] :: zs, w, hw, .bare (avoids he _ _ _ _) text more, ?_⟩
    intro rest st info
    have sub := emitLoop rest info (3 + j) a n is l hs hr hv ha (run rest st info)
    rw [← st] at sub
    simp only [List.mapM_cons, bind, ReaderT.bind, StateT.bind, Except.bind, sub, next rest st info]
    rfl

theorem outerTree {ns p b ts} (h : Typed ns p 0 b ts) (l : LoopSites) :
    ∃ x is, x ∉ ns ∧ Printed ns start x p is ∧ ∀ rest info, Stable rest →
      Source.emitWhile rest (typedLoop 2 b ts l) ⟨store (3 + (b + 2) + 1), info⟩ (Source.outerScope ns) =
        .ok ([around 0 x is], restored ns (count p.layout)) := by
  let x := chosen 2 b ts l (Source.outerScope ns)
  have hs := Slots.beginMatch ns
  have hi : 3 + b < 3 + (b + 2) + 1 := by omega
  obtain ⟨chunks, v, hv, ht, run⟩ := emitTree h _ hi (enterMatch hs x) rfl (by simp [entered, Source.outerScope]) x
  refine ⟨x, _, avoids (by simp [Source.outerScope]) _ _ _ _, ht, ?_⟩
  intro rest info st
  have sub := emitLoop rest info 2 b _ ts l hs rfl hv hi (run rest st info)
  have alloc : v.allocated = (decls (count p.layout)).reverse := by unfold count; rw [← hv.alloc, List.reverse_reverse]
  have eq : restore (Source.outerScope ns) v = restored ns (count p.layout) := by
    simp [restore, restored, hv.ns, alloc, count]
  rw [eq] at sub
  exact sub

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
