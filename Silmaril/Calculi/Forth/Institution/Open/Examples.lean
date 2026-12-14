module

public import Silmaril.Calculi.Forth.Institution.Open.Thms
public import Silmaril.Calculi.Forth.Denotation.Examples.Thms

/-! # Inlining a recursive dictionary and observing a neutral primitive -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Institution.Examples

open CategoryTheory Effects Denotation Elgot

abbrev publicSig : Alphabet := ⟨Bool, Bool, Bool⟩

abbrev polling : System :=
  ⟨⟨Bool, Bool, Unit⟩, Nat, Denotation.Examples.rules, Denotation.Examples.channel⟩

/-- Flip both dictionary addresses and identify the two public request opcodes. -/
abbrev proxy : Model publicSig System.sig :=
  ⟨polling, ⟨id, Bool.not, fun _ => ()⟩⟩

def invoke : List publicSig.Word := [.call false, .lit true]
def expanded : List publicSig.Word := [.prim true, .branch false true, .lit true]

theorem inline_poll : proxy.Sat openTraces (.eq invoke expanded) :=
  proxy.open_eq_append (proxy.open_inline false [.prim true, .branch false true] rfl)
    (q := [.lit true]) (q' := [.lit true]) rfl

theorem inline_paths : proxy.Sat paths (.eq invoke expanded) :=
  proxy.paths_eq_of_open inline_poll

theorem poll_paths :
    (⟨[], 0⟩, .returned (.ok ⟨[true], 2⟩)) ∈ proxy.behavior paths expanded ∧
    (⟨[], 0⟩, .returned (.error .invalidOperand ⟨[false], 3⟩)) ∈ proxy.behavior paths expanded ∧
    (⟨[], 0⟩, .blocked) ∈ proxy.behavior paths expanded ∧
    (⟨[], 0⟩, .diverged) ∈ proxy.behavior paths expanded := by
  rw [← show proxy.behavior paths invoke = _ from inline_paths, proxy.paths_eq_treePaths invoke]
  exact ⟨Denotation.Examples.success, Denotation.Examples.failure,
    Denotation.Examples.mayBlock, Denotation.Examples.mayDiverge⟩

/-- Keep the alphabet and dictionary but let the request return its input. -/
abbrev neutral : Model publicSig System.sig :=
  ⟨{ polling with spec := fun _ s o => o = .ok s }, proxy.names⟩

private theorem neutral_code (s : Store Bool Nat) :
    code polling.rules (relational neutral.target.spec) [.prim ()] s =
      code polling.rules (relational neutral.target.spec) [] s := by
  rw [code_prim]
  exact pure_bind (Reply.ok s) (after (code polling.rules (relational neutral.target.spec) []))

theorem neutral_finite : neutral.Sat finite (.eq [.prim true] []) := by
  rw [← setFinite_eq]
  exact Set.ext fun ⟨s, o⟩ => iff_of_eq (congrArg (fun v => support.returns v o) (neutral_code s))

private theorem visible (s : Store Bool Nat) :
    code polling.rules request [] s ≠ code polling.rules request [.prim ()] s := by
  rw [code_nil, code_prim, request, ITree.vis_bind]
  exact ITree.ret_ne_vis _ _ _

/-- Equality of full finite returns under this specification misses the request. -/
theorem neutral_not_open : ¬ neutral.Sat openTraces (.eq [.prim true] []) :=
  fun h => visible ⟨[], 0⟩ (congrFun ((neutral.open_eq_iff _ _).mp h).symm (.ok ⟨[], 0⟩))

end Silmaril.Calculi.Forth.Institution.Examples
