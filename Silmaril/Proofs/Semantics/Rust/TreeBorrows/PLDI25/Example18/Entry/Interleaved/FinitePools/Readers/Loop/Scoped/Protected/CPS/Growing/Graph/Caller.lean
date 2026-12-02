module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Replay
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Caller
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.CPS

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry (RootWithAliases OwnersBelow)
open Example18.Entry.Scheduled (initial model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools hiding Caller
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree (Caller CallerFrames EntryPosition)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (Layout Adequacy Loops park)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge (ReplayNoFork caller_of_replay)
open Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (IncomingSite)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS (ScopeSite ScopePrograms Away)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph
open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Separate)

private abbrev Listed (ranks : Ranks) (name : String) := ∃ rank, ranks.lookup name = some rank

private theorem source_code {ranks : Ranks} {reads writes : Sparse.Place → Prop}
    {rel : OpenCall.ScalarRel} {n : Nat} {a b : Source.Expr} {m : Model} {plan : List ScopeSite}
    (body : Body ranks reads writes rel n a b) : Code m plan (Listed ranks) true b := by
  induction body with
  | flat body => exact enable_calls _ (flat_code body)
  | invoke found _ _ =>
    exact ⟨rfl, .inr (.inr (.inr ⟨_, ⟨_, found⟩, rfl, _, rfl⟩))⟩
  | bind _ ih => exact ⟨ih, trivial⟩
  | sequence _ _ ih next => exact ⟨ih, next⟩

theorem phase_replay_no_fork {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {ranks : Ranks} {root : Nat} {t s : Slot}
    (scopes : ScopePrograms m plan reads)
    (tables : Tables m.targetProgram m.sourceProgram ranks reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram ranks root m.argGT m.argGS reads m.allowed m.scalarRel)
    (phase : Phase m plan reads ranks root t s) : ReplayNoFork m.sourceProgram s := by
  have programs : ReplayBodies m plan (Listed ranks) := by
    refine ⟨scopes.f, scopes.helpers, ?_, ?_⟩
    · intro fn found
      obtain ⟨_, _, _, lookup, bodies⟩ := entry
      cases Option.some.inj (found.symm.trans lookup)
      exact source_code bodies
    · intro name fn v member found
      obtain ⟨rank, atRank⟩ := member
      obtain ⟨_, body⟩ := tables.sourceBody atRank found v
      exact source_code body
  apply replay_no_fork programs
  intro e running
  rcases phase with localPhase | tail
  · exact local_code localPhase running
  · refine tail_code_using (fun {a b} pending => ?_) tail running
    cases pending with
    | dispatch => exact call_g_code ..
    | body body => exact source_code body

theorem caller {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {ranks : Ranks} {root : Nat}
    (scopes : ScopePrograms m plan reads)
    (tables : Tables m.targetProgram m.sourceProgram ranks reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram ranks root m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p) (zero : m.scalarRel (.integer 0) (.integer 0)) :
    Caller m (Phase m plan reads ranks root) (Away plan) :=
  caller_of_replay
    (Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.caller_using
      scopes (tail_caller tables entry separate zero))
    (phase_replay_no_fork scopes tables entry)

theorem literal_adequacy {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {plan : List ScopeSite} {ranks : Ranks} {root : Nat}
    {loops : Layout} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {peersT peersS : List Thread}
    (related : StateRel rel heapView owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (incoming : ∀ node ∈ plan, IncomingSite node.borrow heapView owners loc allowed t s)
    (distinct : plan.Pairwise (fun a b => b.block ≠ a.block))
    (bodyF : Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.EntryBodies programT programS argFT argFS plan)
    (helpers : ∀ node ∈ plan, Readers.Loop.Scoped.Protected.Nested.HelperBodies programT programS node.helper node.borrow)
    (bodyG : EntryBodies programT programS ranks root argGT argGS reads allowed rel)
    (helpersG : Tables programT programS ranks reads allowed rel)
    (sites : ReadSites reads heapView owners loc t s) (readApart : ∀ p, reads p → Away plan p)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1) (zero : rel (.integer 0) (.integer 0))
    (peers : Spin.Tree.InitialPeersFor rel none fs plans
      (park loops (pool (initial t loc old argFT argGT true) peersT))
      (park loops (pool (initial s loc old argFS argGS false) peersS)))
    (cycles : Loops loops fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (targetBound : loops.length ≤ peersT.length) (sourceBound : loops.length ≤ peersS.length)
    (publicPeers : ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, fs[j]? = some fp → p ∈ fp →
      p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ Away plan p ∧
        ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1)
    (tables : ∀ {j loop}, loops.at j = some loop →
      programT loop.name = some (loop.fn true) ∧
      programS loop.name = some (loop.fn false) ∧ loop.Certified rel)
    (safe : Finite.Safe programS (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Adequacy m loops (CallerFrames m (EntryPosition m (Phase m plan reads ranks root)) (Away plan)) plans target source := by
  obtain ⟨block, policy, scopes, separate, linked⟩ :=
    Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.CPS.literal_related_using
      (fun m => Pending m reads ranks root)
      related wfT wfS rootT rootS publicByte bounds incoming distinct bodyF helpers sites readApart stores otherBlocks
      peers cycles targetBound sourceBound publicPeers pairwise
  exact ⟨block, Spin.Tree.MultiLoop.caller_adequacy
    (Spin.Tree.caller_with_entry (caller scopes helpersG bodyG separate zero))
    ⟨fun found => (tables found).1, fun found => (tables found).2.1, fun found => (tables found).2.2⟩
    policy linked safe⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph
