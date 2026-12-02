module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Client

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program overwrite seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView (Live)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed (ReservedControl ReservedShape)
open ProtectedWrite (TreeEqual)
open ProtectorEnd (BlockEqual BlocksEqual)

abbrev address : Location := (1, 0)

private def writer : Sparse.Item :=
  ⟨⟨1, [0], some ⟨0, .strong⟩, .reserved false⟩,
    fun off => if off = 0 then some ⟨.initialized, .reserved false⟩ else none⟩

private def cousin (perm : Permission) : Sparse.Item :=
  ⟨⟨2, [0], none, perm⟩, fun _ => none⟩

private def tree (perm : Permission) : Sparse.Tree :=
  [Entry.Allocation.root 0, writer, cousin perm]

private def state (perm : Permission) (calls : List CallId) : Sparse.State :=
  { Entry.Allocation.withCell Sparse.empty 1 (.integer 11) with
    blocks := replaceBlock Sparse.empty.blocks 1 (tree perm)
    calls := calls
    nextTag := 3
    nextCall := 2 }

def source : Sparse.State := state .frozen [0]
def target : Sparse.State := state .active [1, 0]

private theorem shape (perm : Permission) :
    ReservedShape ((tree perm).map (Sparse.Item.project 0)) writer.info.path := by
  intro item mem
  simp only [tree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · rfl
  · rfl
  · exact .inl rfl

private theorem control (perm : Permission) (calls : List CallId) (live : calls.contains 0 = true) :
    ReservedControl (state perm calls) address 1 (.integer 11) :=
  ⟨rfl, tree perm, writer, rfl, rfl, live, shape perm⟩

private theorem protectedAt (perm : Permission) (calls : List CallId) (live : 0 ∈ calls) :
    ProtectedAt (state perm calls) 0 1 address :=
  ⟨live, by change 1 < 3; decide, tree perm, writer, rfl, rfl, rfl, fun _ clash => Permission.noConfusion clash⟩

private theorem related : BlocksEqual source.calls source.blocks target.blocks := by
  intro block
  by_cases atBlock : block = 1
  · subst block
    intro off
    refine ⟨rfl, ?_⟩
    intro a aMem b bMem path
    simp only [tree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at aMem bMem
    rcases aMem with rfl | rfl | rfl <;> rcases bMem with rfl | rfl | rfl
    all_goals first
      | exact ⟨rfl, .refl _⟩
      | exact ⟨rfl, .directional .lazy (.active rfl)⟩
      | change _ = _ at path; cases path
  · simp [source, target, state, Sparse.empty, replaceBlock, atBlock, BlockEqual]

private theorem guards : SelectedGuardsAgree target source 1 := by
  intro st item atBlock mem
  change some (tree .frozen) = some st at atBlock
  cases atBlock
  simp only [tree, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> rfl

private theorem interior : ForeignInteriorAgree target source address 1 := by
  intro st tt sw a b atSource atTarget found aMem bMem path foreign inactive
  change some (tree .frozen) = some st at atSource
  change some (tree .active) = some tt at atTarget
  cases atSource
  cases atTarget
  change some writer = some sw at found
  cases found
  simp only [tree, List.mem_cons, List.not_mem_nil, or_false] at aMem bMem
  rcases aMem with rfl | rfl | rfl <;> rcases bMem with rfl | rfl | rfl
  all_goals first
    | exact Iff.rfl
    | exact ⟨fun h => Permission.noConfusion h, fun h => Permission.noConfusion h⟩

private theorem sourceClear : ForeignClear source address 1 := by
  intro st sw item atBlock found mem foreign
  change some (tree .frozen) = some st at atBlock
  cases atBlock
  change some writer = some sw at found
  cases found
  simp only [tree, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact .inr rfl
  · cases foreign
  · exact .inl rfl

def program : Program := fun _ => none
def tail : Source.Expr := .val [.integer 47]
def store (v : Int) : Source.Expr :=
  seq (.write (.place ⟨address, 1, 1⟩) (.val [.integer v])) tail

/-- A physical protected activation with both unequal permissions and an extra
target call. The Frozen/Active difference is genuinely directional; the
foreign write converges both permissions to Disabled. -/
theorem physical_directional_activation :
    source.blocks 1 ≠ target.blocks 1 ∧ source.calls ≠ target.calls ∧
    ∃ s' t',
      Activation.Step program source (store 19) (.inl (seq (.val [.poison]) tail)) s' ∧
      Activation.Step program target (store 17) (.inl (seq (.val [.poison]) tail)) t' ∧
      s'.heap address = some (.integer 19) ∧ t'.heap address = some (.integer 17) ∧
      BlocksEqual s'.calls s'.blocks t'.blocks := by
  refine ⟨?_, by decide, ?_⟩
  · intro same
    have trees : tree .frozen = tree .active := Option.some.inj same
    have third := congrArg (fun xs : Sparse.Tree => (xs[2]?).map (fun item => item.info.defaultPerm)) trees
    cases third
  · obtain ⟨s', sourceStep⟩ := reserved_step (program := program) (stored := 19) (tail := tail)
      (protectedAt .frozen [0] (by decide)) (control .frozen [0] rfl) sourceClear
    obtain ⟨t', targetStep, after⟩ := match_activation
      (targetProgram := program) (targetValue := 17) (targetTail := tail)
      related guards interior (protectedAt .active [1, 0] (by decide))
      (control .frozen [0] rfl) (control .active [1, 0] rfl) sourceStep
    refine ⟨s', t', sourceStep, targetStep, ?_, ?_, after⟩
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := Activation.literal_store_step_iff.mp sourceStep
      simp [overwrite]
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := Activation.literal_store_step_iff.mp targetStep
      simp [overwrite]

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Client
