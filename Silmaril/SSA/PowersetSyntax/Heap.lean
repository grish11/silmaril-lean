module

public import Silmaril.SSA.PowersetSyntax.HeapDefs
import Silmaril.Proofs.SSA.PowersetSyntax.Heap

/-!
# A valid read with two equivalent input formulas

The instruction and heap model are those of Neel Krishnaswami's
`notes/lab-assertions-powerset.md` §§1.1 and 6, as implemented by
`AssertionPowerset.HeapTheory`. See NOTICES/KrishnaswamiSSA.
The finite proof and the nonderivability result are new.
-/

public section

namespace Silmaril.SSA.PowersetSyntax.Heaps

open _root_.SSA AssertionPowerset.HeapTheory

variable (B : Data) {A : Sequents (lang B)}

/-- The fresh parameter is the old cell value. The instruction
uses the unit frame and the continuation jumps on the result. -/
theorem read_owned :
    Normal A (contracts B) (readJump B) (params B) (names B) (owned B) (fun _ => .top) :=
  Proofs.read_owned B A

/-- The extra disjunct defeats every bare proof, even with framing
and existential parameters. The exits may be arbitrary. -/
theorem read_not_padded (Q : Label (lang B) (params B) (.arr (.base B.val))) :
    ¬ Typing (bare (lang B)) (contracts B) (readJump B) (params B) (names B) (padded B) Q :=
  op_exZero_join (fun h => h)

/-- A single extra sequent suffices to recover the example. -/
theorem read_of_zero_empty (e : Entails A (Form.exZero (lang B) (params B)) .bot) :
    Normal A (contracts B) (readJump B) (params B) (names B) (padded B) (fun _ => .top) :=
  (read_owned B).conseq (Entails.join (e.trans (.bot _)) (.refl _))

variable [DecidableEq B.Loc]

/-- Precondition correspondence for all four instructions and every ghost. -/
theorem pre_denote (f : B.sig.EOp) (u : B.spec.impl.ty (B.sig.esrc f))
    (e : Carrier B (contracts B f).ghost) :
    denote B (contractEnv B f u e) (contracts B f).pre =
      (B.spec.contract f u).pre (ghostEquiv B f u e) :=
  Proofs.pre_denote B f u e

/-- Postcondition correspondence, uniformly in the returned value. -/
theorem post_denote (f : B.sig.EOp) (u : B.spec.impl.ty (B.sig.esrc f))
    (e : Carrier B (contracts B f).ghost) (x : B.spec.impl.ty (B.sig.etrg f)) :
    denote B (Env.cons B x (contractEnv B f u e)) (contracts B f).post =
      (B.spec.contract f u).post (ghostEquiv B f u e) x :=
  Proofs.post_denote B f u e x

theorem zero_denote {Δ : List (lang B).Kind} (γ : Env B Δ) :
    denote B γ (Form.exZero _ _) = ∅ := Proofs.zero_denote B γ

theorem padded_input : input B (padded B) = input B (owned B) := Proofs.padded_input B

theorem cell_mem_padded (l : B.Loc) (w : B.Val) :
    AssertionPowerset.Heap.cell l w ∈ input B (padded B) ((), l) .unit := by
  rw [padded_input]
  exact Set.mem_iUnion_of_mem w rfl

/-- Correctness on every extension in the historical heap model. -/
theorem read_correct :
    B.spec.Correct (readJump B) (input B (padded B)) (fun _ _ => Set.univ) :=
  Proofs.read_correct B

/-- The valid-sequent oracle suffices here even with the same finite syntax. -/
theorem read_oracle :
    Normal (oracle B) (contracts B) (readJump B) (params B) (names B) (padded B) (fun _ => .top) :=
  read_of_zero_empty B (.given (fun γ => (zero_denote B γ).subset))

end Silmaril.SSA.PowersetSyntax.Heaps
