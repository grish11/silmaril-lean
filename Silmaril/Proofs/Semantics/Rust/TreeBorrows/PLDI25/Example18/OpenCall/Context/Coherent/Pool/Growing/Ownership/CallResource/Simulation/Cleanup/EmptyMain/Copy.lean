module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.Copy.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain
open Entry.Allocation (cell root withCell)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup (callEntry)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program renaming Resource → ProgramResource
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program (denote)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain (address rootTag protector written)
open Iris Iris.BI

attribute [local instance] lexOrd

/-- Both inclusions of the copy/bind rule are available in the installed runtime.
In particular, the other head rules cannot be alternate copy reductions. -/
private theorem scheduled_bounds (program : OpenCall.Program) : Source.HeadBounds (Entry.Scheduled.Head program) := by
  refine ⟨fun step => Or.inr (Or.inr (.copyBind step)), ?_⟩
  intro e state out next spawned step
  rcases step with entry | suffix | load
  · cases entry with
    | alloc => exact Or.inr (.alloc 1)
    | entry underlying =>
      cases underlying with
      | initCallIS => exact Or.inr .initCall
      | retagIS => exact Or.inr (.retag ..)
      | copyBind copy => exact Or.inl copy
      | openCall call =>
        cases call with
        | write => exact Or.inr (.write ..)
        | pure pureStep =>
          cases pureStep with
          | callPS => exact Or.inr (.call ..)
          | letPS result => exact Or.inl (.bind result)
          | refPS => exact Or.inr (.ref ..)
          | casePS => exact Or.inr (.caseE ..)
  · rcases suffix with pre | closer
    · cases pre with
      | headImpure expr _ =>
        cases expr with
        | writeBS => exact Or.inr (.write ..)
        | deallocBS => exact Or.inr (.free ..)
      | letPS result => exact Or.inl (.bind result)
    · cases closer with
      | headImpure expr _ =>
        cases expr with
        | endCallBS => exact Or.inr (.endCall ..)
      | letPS result => exact Or.inl (.bind result)
  · cases load with
    | copyBind copy => exact Or.inl copy
    | derefPS => exact Or.inr (.deref ..)

private def place : Sparse.Place := cell (written 0) 2

private theorem at_tree : pointerExtension.blocks place.location.1 = some [root place.tag] := by
  simp [pointerExtension, place, cell, withCell, replaceBlock]

private theorem materialized :
    Composite.Copy.Materialized place pointerExtension.calls [root place.tag] := by
  intro item mem off inside
  have same : item = root place.tag := by simpa using mem
  have zero : off = 0 := by simpa [place, cell, Sparse.Place.offsets] using inside
  subst item off
  exact ⟨⟨.initialized, .active⟩, rfl, rfl⟩

def copyMaps : Composite.Maps :=
  { Composite.Maps.empty with
      calls := callEntry protector ∅
      tags := Iris.Std.insert publishedTags (written 0).nextTag .publicTag }

private theorem range_public : Composite.Copy.PublicRange copyMaps pointerExtension place := by
  intro loc _
  simp [copyMaps, Composite.Maps.empty, HeapletView.privateAt, heapletProjection, TagView.viewByte, Iris.Std.get?_empty]

private theorem target_copy : pointerExtension.copy place = some ([.pointer address rootTag], pointerExtension) := by
  apply (Sparse.State.copy_positive_iff _ _ _ _ (by decide)).mpr
  exact ⟨rfl, pointerExtension.blocks, Composite.Copy.read_blocks at_tree (by rfl) materialized, rfl⟩

private theorem through_pointer {program : OpenCall.Program} {v : Sparse.Value}
    (copy : Source.PrimStep (Entry.Scheduled.Head program) (.copy (.place place))
      pointerExtension (.val v) pointerExtension []) :
    Source.Steps (Entry.Scheduled.Head program) 2 pointerCopyCode pointerExtension (.val v) pointerExtension := by
  refine ⟨.copy (.place place), pointerExtension, ?_, .val v, pointerExtension, copy, rfl, rfl⟩
  exact ⟨[.copy], _, _, rfl, rfl, Or.inr (Or.inr .derefPS)⟩

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
local bi (IProp GF)

theorem publication_pointer_copy_trace :
    Source.Steps (Entry.Scheduled.Head (denote (entryTable 0))) 2 pointerCopyCode pointerExtension
        (.val [.pointer address rootTag]) pointerExtension ∧
      Source.Steps (Entry.Scheduled.Head (denote (entryTable 10))) 2 pointerCopyCode pointerExtension
        (.val [.pointer address rootTag]) pointerExtension := by
  have target := (Source.prim_step_copy_iff (scheduled_bounds (denote (entryTable 0))) _ _ _ _ _).mpr
    ⟨_, target_copy, rfl, rfl⟩
  have source : Source.PrimStep (Entry.Scheduled.Head (denote (entryTable 10)))
      (.copy (.place place)) pointerExtension (.val [.pointer address rootTag]) pointerExtension [] := by
    apply (Source.prim_step_copy_iff (scheduled_bounds (denote (entryTable 10))) _ _ _ _ _).mpr
    exact ⟨_, target_copy, rfl, rfl⟩
  exact ⟨through_pointer target, through_pointer source⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain
