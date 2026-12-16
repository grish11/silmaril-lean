module

public import Silmaril.SSA.AllocationFreshness.Defs

/-!
# A common heap equation for Neel Krishnaswami's C1

The state space, points-to relation, pure instructions and actions may
all vary. See `NOTICES/KrishnaswamiSSA` for the pinned source. These
model classes and the assertion below are new Silmaril constructions.
-/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.Allocation

open _root_.SSA Ref Nom Std
open AssertionCompleteness (Interpretation Language neg)

abbrev Loc : sig.Ty := .base .loc
abbrev Value : sig.Ty := .base .val

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {I : Model N sig W} {Γ : Ctx sig}

/-- An arbitrary equivariant interpretation of points-to. -/
abbrev Cells (I : Model N sig W) := Assn I [Loc, Value]

/-- `{emp} alloc(v) {x. x ↦ v}`. -/
def minimal (C : Cells I) : Spec I .alloc where
  G := .unit
  pre := fun _ _ => {SepAlg.emp}
  post := fun v _ x => C.sat (((), v), x)
  pre_smul := fun π _ _ _ h => h.symm ▸ NomSepAlg.smul_emp π
  post_smul := fun π v _ x w => C.smul_mem π (((), v), x) w

/-- The model hypotheses needed for this one equation. Locations behave
as distinct names. No functionality of points-to or pointer injectivity
is required. -/
structure World where
  interp : Interpretation sig
  cells : Cells interp.model
  nonempty : ∀ x : interp.model.ty Loc, (supp (𝔸 := interp.Names) x).Nonempty
  apart : ∀ x y : interp.model.ty Loc, x ≠ y → Disjoint (supp (𝔸 := interp.Names) x) (supp y)
  equivariant : interp.model.mach.Equivariant
  noInvent : interp.model.mach.NoInvent
  w1 : NomSepAlg.W1 interp.Names interp.State
  alloc : (minimal cells).Valid True

/-- `y ↦ ptr(x) * ⊤` over a common pure context. -/
def refers (C : Cells I) (y x : Tm sig .pure Γ Loc) : Assn I Γ :=
  (((minimal C).postAt (.pop (S := sig) .ptr x) .unit).subst y).star .top

/-- Possible pointer targets at `y` on a state. On finite-map heaps there
is at most one, but the abstract interpretation need not be functional. -/
def targets (C : Cells I) (w : W) (y : I.ty Loc) : Set (I.ty Loc) :=
  {x | w ∈ SepAlg.star (C.sat (((), I.pop .ptr x), y)) Set.univ}

/-- No distinct location names the result as its **unique** pointer
target. Uniqueness makes sense even for nonfunctional interpretations. -/
def remainder (C : Cells I) : Assn I (Loc :: Γ) :=
  let y : Tm sig .pure (Loc :: Loc :: Γ) Loc := .var .z
  let x : Tm sig .pure (Loc :: Loc :: Γ) Loc := .var (.s .z)
  let z : Tm sig .pure (Loc :: Loc :: Loc :: Γ) Loc := .var .z
  let other := (refers C (.var (.s .z)) z).and (neg (.eq z (.var (.s (.s .z)))))
  neg (((neg (.eq y x)).and ((refers C y x).and (neg other.ex))).ex)

/-- A zero-valued cell at the returned location, separated from that remainder. -/
def post (C : Cells I) : Assn I (Loc :: Γ) :=
  ((minimal C).postAt (.pop (S := sig) (.num 0) .unit) .unit).star (remainder C)

/-- A small common language containing the distinguishing contract. -/
inductive Exit : sig.LTy → Type
  | any (l) : Exit l
  | allocated : Exit (.arr Loc)

/-- Any subfamily may impose additional heap laws or value equations. -/
def language {K : Type*} (V : K → World) : Language (fun i => (V i).interp) where
  Pre _ := Unit
  Post _ l := Exit l
  pre _ _ _ := .top
  post i Γ _ q := match q with
    | .any l => AssertionCompleteness.Pointers.unrestricted (V i).interp.model Γ l
    | .allocated => .arr Loc (post (V i).cells) .one

/-- Singleton points-to on the original finite-map heaps. -/
def standardCells (N : Type) [DecidableEq N] [Infinite N] : Cells (model N) :=
  ⟨fun γ => {Heap.single γ.2 γ.1.2}, fun π γ h hh =>
    (allocSpec (𝔸 := N)).post_smul π γ.1.2 () γ.2 h hh⟩

/-- The standard member of the class. -/
def standard (N : Type) [DecidableEq N] [Infinite N] : World where
  interp := ⟨N, Heap N, model N⟩
  cells := standardCells N
  nonempty := fun (x : N) => by rw [supp_name]; exact Finset.singleton_nonempty x
  apart := fun (x y : N) h => by rw [supp_name, supp_name]; exact Finset.disjoint_singleton.mpr h
  equivariant := Std.equivariant
  noInvent := Std.noInvent
  w1 := Heap.w1
  alloc := by
    rw [show minimal (standardCells N) = allocSpec from rfl]
    exact Std.allocSpec_valid

end Silmaril.SSA.MorphismCompleteness.Allocation
