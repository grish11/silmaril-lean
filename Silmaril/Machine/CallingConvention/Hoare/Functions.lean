module

public import Silmaril.Machine.CallingConvention.Hoare.Boundary
public import Silmaril.Logic.Hoare.Function.Thms

/-! # Interpreting function syntax at an integer ABI boundary -/

@[expose] public section

namespace Silmaril.Machine.CallingConvention.Hoare

open Silmaril.Logic.Hoare
open Typed

universe u
variable {F P : Program} [Fragment.Algebra P] {K : Sort _} {abi : K}
  {S E : Type u} {R W B : Type*}
  (A : Function.Algebra F P abi)
  (eval : ∀ {i o}, P.Code i o → S → Fragment.Behavior (S ⊕ E))
  (cc : CallingConvention R) (v : View S R W B) (p : Policy S R E)

/-- The fragment states of this adapter have a common machine type.
The fragment and function indices may still vary. -/
abbrev boundary : Function.Boundary A ⟨fun _ => S, E, eval⟩ where
  Args _ := Input cc S W
  Exit _ := Result cc W B ⊕ E
  entry := (representation cc v p).entry
  decode := (representation cc v p).decode

theorem boundary_repr (i : F.Input) (o : F.Output) :
    (boundary A eval cc v p).repr i o = representation cc v p := rfl

/-- Normal and exceptional returns have different ABI obligations. The
original snapshot is available in both branches. -/
def checkExit (s : S) (q : Result cc W B ⊕ E → Prop) : S ⊕ E → Prop
  | .inl t => Return cc v p s t ∧ q (.inl (result cc v t))
  | .inr e => p.escape s e ∧ q (.inr e)

theorem accepts_eq (g : Input cc S W) (q : Result cc W B ⊕ E → Prop) (s : S) :
    (representation cc v p).accepts g q s = checkExit cc v p s q :=
  funext fun z => by cases z <;> first | exact propext normal_iff | exact propext escape_iff

end Silmaril.Machine.CallingConvention.Hoare
