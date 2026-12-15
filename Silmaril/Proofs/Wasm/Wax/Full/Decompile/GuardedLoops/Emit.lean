module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.EmitLoop
import Silmaril.Wasm.Wax.Full.Compile.Lower.Total.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops

section

open Lower Target
open GuardedLoops.Slots (leave pair ref edge)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (restore Matches)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source (store)

def Stable (rest : List LowerLane) := ∀ i, Source.emitArm rest i = Source.emitWhile rest i

theorem stable (L : Lower.GC.LEnv) : Stable (lanesWith L).tail := by
  intro i
  change lowerAt (lanesWith L) _ i = lowerAt (lanesWith L) _ i
  rw [Total.lowerAt_lanesWith, Total.lowerAt_lanesWith]

theorem enterMatch {s c} (h : Matches c s) (x) : Matches c (entered s x) :=
  ⟨h.valid, h.ns, h.alloc, h.n, h.k⟩

attribute [local cbv_opaque] List.lookup store
theorem emit {p j b ts} (h : Aligned p j b ts) (n : Nat) (hi : 3 + b < n)
    {s c} (hs : Matches c s) (hr : s.retLabel = none) (he : "e" ∈ s.labels) (x : String) :
    ∃ chunks v, Matches (finish c p) v ∧ TextArm c x p (chunks.flatten ++ tailText (finish c p).active x) ∧
      ∀ rest, Stable rest → ∀ info,
        ts.mapM (Source.emitArm rest) ⟨store n, info⟩ s = .ok (chunks, v) := by
  induction h generalizing c s x with
  | exit z j =>
    refine ⟨[[.localGet (.id "k"), .brIf (.id "e")]], s, hs, .exit .., ?_⟩
    intro rest _ info
    cbv
    erw [hs.k]
    cbv
    conv at hr => lhs; cbv
    erw [hr]
    cbv
  | @op a z p j b ts h ih =>
    have ret : (Slots.advanceState c s a).retLabel = none := by cases a <;> exact hr
    have lab : "e" ∈ (Slots.advanceState c s a).labels := by cases a <;> exact he
    obtain ⟨ws, v, hv, text, run⟩ := ih hi (Slots.nextMatch hs a) ret lab x
    refine ⟨pair (R := .text) ref (edge c a) :: ws, v, hv, ?_, ?_⟩
    · simpa [finish, List.append_assoc] using TextArm.op a text
    intro rest stable info
    simp only [List.mapM_cons, bind, ReaderT.bind, StateT.bind, Except.bind,
      Slots.emitOne (a, z) j rest _ hs, run rest stable info]
    rfl
  | @child l q p j a b is ts g f iq ip =>
    let y := chosen (3 + j) a is l s
    have ha : 3 + a < n := by have := f.grows; omega
    obtain ⟨ws, v, hv, text, run⟩ := iq ha (enterMatch hs y) hr (by simp [entered, he]) y
    let inner := ws.flatten ++ tailText (finish c q).active y
    have hm := Slots.restores hs hv (validEnd hs.valid q).2
    obtain ⟨zs, u, hu, more, next⟩ := ip hi hm hr he x
    refine ⟨[around c.active y inner] :: zs, u, hu, .child (fresh he _ _ _ _) text more, ?_⟩
    intro rest st info
    have sub := emitLoop rest info (3 + j) a n is l hs hr hv ha (run rest st info)
    rw [← st] at sub
    simp only [List.mapM_cons, bind, ReaderT.bind, StateT.bind, Except.bind, sub, next rest st info]
    rfl

end

open GuardedLoops.Slots (start decls)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (restored restore)
open GuardedLoops.Source (LoopSites)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source (store)
open Lower

theorem outer {p b ts} (h : Aligned p 0 b ts) (l : LoopSites) :
    ∃ x is, x ≠ "e" ∧ TextArm start x p is ∧ ∀ rest info, Stable rest →
      Source.emitWhile rest (typedLoop 2 b ts l) ⟨store (3 + (b + 2) + 1), info⟩ (Source.outerScope ["e"]) =
        .ok ([around 0 x is], restored ["e"] (count p)) := by
  let x := chosen 2 b ts l (Source.outerScope ["e"])
  have hs := Slots.beginMatch ["e"]
  have hi : 3 + b < 3 + (b + 2) + 1 := by omega
  obtain ⟨chunks, v, hv, ht, run⟩ := emit h _ hi (enterMatch hs x) rfl (by simp [entered, Source.outerScope]) x
  refine ⟨x, _, fresh (by simp [Source.outerScope]) _ _ _ _, ht, ?_⟩
  intro rest info st
  have sub := emitLoop rest info 2 b _ ts l hs rfl hv hi (run rest st info)
  have alloc : v.allocated = (decls (count p)).reverse := by unfold count; rw [← hv.alloc, List.reverse_reverse]
  have eq : restore (Source.outerScope ["e"]) v = restored ["e"] (count p) := by
    simp [restore, restored, hv.ns, alloc, count]
  rw [eq] at sub
  exact sub

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
