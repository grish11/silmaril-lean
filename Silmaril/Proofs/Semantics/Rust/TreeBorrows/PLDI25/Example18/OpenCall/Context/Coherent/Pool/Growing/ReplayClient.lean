module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Administrative
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.ReplayClient

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program overwrite seq)
open Example18.OpenCall.Context.Coherent (Trace)
open Example18.OpenCall.Context.Coherent.Pool (Compatible)
open Example18.OpenCall.Context.Coherent.Pool.Growing
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.PhaseScheduler.Peer (Permit)

private def place (i : Nat) : Sparse.Place := ⟨(i, 0), i - 1, 1⟩
private def value (i : Nat) : Sparse.Scalar := .integer (20 + i)
private def result (i : Nat) : Source.Result := .val [.integer i]
private def poison : Source.Result := .val [.poison]
private def done (i : Nat) : Source.Expr := seq poison.toExpr (result i).toExpr
private def forkCode (i : Nat) : Source.Expr := seq (.fork (result (10 + i)).toExpr) (result i).toExpr
private def writeCode (i : Nat) : Source.Expr := seq (Callee.store (place i) (value i)) (forkCode i)

def table : Program := fun _ => none

private def prepared : Sparse.State :=
  Entry.Allocation.withCell (Entry.Allocation.withCell Sparse.empty 1 (.integer 7)) 2 (.integer 8)

private def writeAt (i : Nat) (s : Sparse.State) := overwrite s (place i).location (value i)

private def effects (i : Nat) (t s t' s' : Sparse.State) : Prop :=
  t' = t ∧ (s' = s ∨ s' = writeAt i s)

private theorem unchanged (i : Nat) (t s : Sparse.State) : effects i t s t s :=
  ⟨rfl, .inl rfl⟩

private def slots := Administrative.withEffects (target := table) (source := table) effects unchanged

private theorem compatible : Compatible slots := Administrative.withEffects_compatible effects unchanged

private theorem own_effect (i : Nat) (t s : Sparse.State) : (slots i).effect t s t (writeAt i s) :=
  (Administrative.withEffects_effect effects unchanged).mpr ⟨rfl, .inr rfl⟩

private theorem keeps_permit {i j : Nat} {a b a' b' : Sparse.State} (apart : j ≠ i)
    (effect : (slots j).effect a b a' b') (permit : Permit (place i) b) : Permit (place i) b' := by
  obtain ⟨_, rfl | rfl⟩ := (Administrative.withEffects_effect effects unchanged).mp effect
  · exact permit
  · refine { permit with allocated := ?_ }
    simpa [writeAt, overwrite, place, Ne.symm apart] using permit.allocated

private theorem root_permit {i : Nat} {old : Sparse.Scalar}
    (byte : prepared.heap (place i).location = some old)
    (tree : prepared.blocks i = some [Entry.Allocation.root (i - 1)]) : Permit (place i) prepared := by
  refine ⟨rfl, ⟨old, byte⟩, [Entry.Allocation.root (i - 1)], tree, ?_⟩
  simp [prepared, Entry.Allocation.withCell, Sparse.empty, place, ProtectedWrite.write,
    ProtectedWrite.writeItem, ProtectedWrite.writeAt, Sparse.Place.offsets, Sparse.Item.effective,
    Entry.Allocation.root, Sparse.ItemInfo.path, accessRelation, protectorActive, applyAccessPerm,
    applyAccessPermInner, afterAccessInit, Relation.isLocal]
  funext off
  by_cases zero : off = 0 <;> simp [zero]

private theorem permit_one : Permit (place 1) prepared := root_permit (old := .integer 7) rfl rfl

private theorem permit_two : Permit (place 2) prepared := root_permit (old := .integer 8) rfl rfl

private theorem code_at {size i r : Nat} {t s : Sparse.State} {e : Source.Expr}
    (code : Administrative.Code e) : At slots size i r t s (asThread e) (asThread e) :=
  .ordinary (Administrative.withEffects_code effects unchanged code)

private theorem fork_at (i : Nat) (permit : Permit (place i) prepared) :
    At slots 3 i i prepared prepared (asThread (forkCode i)) (asThread (writeCode i)) :=
  certify_store_fork
    (fun history => preserve_foreign (Inv := fun _ s => Permit (place i) s) history permit keeps_permit)
    (fun _ => own_effect i _ _) (fun _ => code_at (.result (result i)))
    (fun _ => i + 4) (fun _ _ _ => code_at (.result (result (10 + i))))

def initial (target : Bool) : Example18.Pool :=
  ⟨[asThread (done 0), asThread (if target then forkCode 1 else writeCode 1),
    asThread (if target then forkCode 2 else writeCode 2)], prepared⟩

private theorem seed : Related slots id (initial true) (initial false) := by
  refine ⟨rfl, ?_⟩
  intro i a b atT atS
  match i with
  | 0 =>
    cases Option.some.inj atT
    cases Option.some.inj atS
    exact code_at (.discard poison (.result (result 0)))
  | 1 =>
    cases Option.some.inj atT
    cases Option.some.inj atS
    exact fork_at 1 permit_one
  | 2 =>
    cases Option.some.inj atT
    cases Option.some.inj atS
    exact fork_at 2 permit_two
  | _ + 3 => simp [initial] at atT

private def firstT := replaceAndAppend (initial true) 2 (asThread (done 2)) prepared [(result 12).toExpr]
private def secondT := replaceAndAppend firstT 1 (asThread (done 1)) prepared [(result 11).toExpr]

private theorem birth_two : Fork.Step table (initial true) 2 [(result 12).toExpr] firstT :=
  fork_selected rfl

private theorem birth_one : Fork.Step table firstT 1 [(result 11).toExpr] secondT :=
  fork_selected rfl

theorem adequate : Adequacy table table Eq (initial true) (initial false) :=
  Example18.OpenCall.Context.Coherent.Pool.Growing.adequacy compatible seed

/-- Slot 2's source store and discard run before its fork. Slot 1 then
replays on the overwritten heap, and the original slot still runs. -/
theorem checked_execution :
    ∃ ready t s,
      Concurrent.PoolSteps (Entry.Scheduled.Step table) (initial false) [2, 2] ready ∧
      ready.threads.length = 3 ∧
      ready.state.heap (1, 0) = some (.integer 7) ∧ ready.state.heap (2, 0) = some (.integer 22) ∧
      Finite.Steps table (initial true) [2, 1, 0] t ∧
      Finite.Steps table (initial false) [2, 2, 2, 1, 1, 1, 0] s ∧
      t.state.heap (1, 0) = some (.integer 7) ∧ t.state.heap (2, 0) = some (.integer 8) ∧
      s.state.heap (1, 0) = some (.integer 21) ∧ s.state.heap (2, 0) = some (.integer 22) ∧
      s.threads[0]? = some (.inr (.val [.integer 0])) ∧
      s.threads[3]? = some (.inr (.val [.integer 12])) ∧
      s.threads[4]? = some (.inr (.val [.integer 11])) := by
  let afterTwo := writeAt 2 prepared
  let readyTwo := (initial false).replace 2 (.inl (forkCode 2)) afterTwo
  let firstS := replaceAndAppend readyTwo 2 (asThread (done 2)) afterTwo [(result 12).toExpr]
  have prefixTwo : Trace table 2 (writeCode 2, prepared) (forkCode 2, afterTwo) :=
    store_trace permit_two (value 2) (forkCode 2)
  obtain ⟨_, runTwo, out, birth, paired, _, _, _⟩ :=
    replay_and_append (childRank := 6) compatible seed rfl rfl birth_two prefixTwo
      (own_effect 2 _ _) (.discard poison poison (code_at (.result (result 2))))
      (code_at (.result (result 12)))
  obtain ⟨_, eqTwo⟩ := fork_selected_inv (p := readyTwo) (parent := (result 2).toExpr)
    (child := (result 12).toExpr) rfl birth
  change out = firstS at eqTwo
  subst out
  have first := Finite.append (Finite.of_scheduled runTwo) (.cons birth .refl)
  let afterOne := writeAt 1 afterTwo
  let readyOne := firstS.replace 1 (.inl (forkCode 1)) afterOne
  let secondS := replaceAndAppend readyOne 1 (asThread (done 1)) afterOne [(result 11).toExpr]
  have stable : Permit (place 1) afterTwo := keeps_permit (by decide : 2 ≠ 1) (own_effect 2 prepared prepared) permit_one
  have prefixOne : Trace table 2 (writeCode 1, afterTwo) (forkCode 1, afterOne) :=
    store_trace stable (value 1) (forkCode 1)
  obtain ⟨_, runOne, out, birth, _, _, _, _⟩ :=
    replay_and_append (childRank := 5) compatible paired rfl rfl birth_one prefixOne
      (own_effect 1 _ _) (.discard poison poison (code_at (.result (result 1))))
      (code_at (.result (result 11)))
  obtain ⟨_, eqOne⟩ := fork_selected_inv (p := readyOne) (parent := (result 1).toExpr)
    (child := (result 11).toExpr) rfl birth
  change out = secondS at eqOne
  subst out
  have lastT := discard_selected (program := table) (pool := secondT) (i := 0) (result := poison) (tail := (result 0).toExpr) rfl
  have lastS := discard_selected (program := table) (pool := secondS) (i := 0) (result := poison) (tail := (result 0).toExpr) rfl
  exact ⟨readyTwo, _, _, runTwo, rfl, rfl, rfl, .cons birth_two (.cons birth_one (.cons lastT .refl)),
    Finite.append first (Finite.append (Finite.of_scheduled runOne) (.cons birth (.cons lastS .refl))),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.ReplayClient
