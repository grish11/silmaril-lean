module

public import Silmaril.SSA.RestrictiveExits.ReadOnly.Defs
public import Silmaril.Proofs.SSA.RestrictiveExits.RelatedSteps
public import Silmaril.SSA.Conservativity.Sequential
public import Silmaril.SSA.Krishnaswami.Conc.EqPoolRoCut.Defs

/-! Compare the specification transformer to actual finite runs.
A world relates the concrete and abstract addresses, including dangling ones. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
local notation "T" => thr N
open RestrictiveExits.Proofs.Allocation
local notation "M" => Model.Mt (model N)
variable {X Y : Type} [Nominal N X] [Nominal N Y] {b : Bool}

def Ready (b : Bool) (c : (I).T X) (h : Heap N) :=
  ¬ (M).Faults c h ∧ (b = true → ¬ (M).Diverges c h)

variable {c : (model N).T X} {d : X → (model N).T Y} {h h' : Heap N}
  {A B : Finset N} {x : X}

theorem Ready.left (r : Ready b (Tree.bind c d) h) (hd : FunSupports (↑A : Set N) d) :
    Ready b c h := by
  have e : (M).Equivariant := Model.mt_equivariant equivariant
  exact ⟨Machine.not_faults_of_bind e hd r.1, fun hb k => r.2 hb (k.bind_left e hd)⟩

theorem Ready.right (r : Ready b (Tree.bind c d) h) (hd : FunSupports (↑A : Set N) d)
    (e : (M).Exits c h B x h') (i : Disjoint B A) : Ready b (d x) h' :=
  ⟨fun k => r.1 (Machine.Halts.bind_right hd e i k), fun hb k => r.2 hb (k.bind_right hd e i)⟩

abbrev Rel (N X : Type) [DecidableEq N] := World N → X → X → Prop
abbrev Pre (N X : Type) [DecidableEq N] [Infinite N] := Family (thr N) X → Set (Owned (thr N))

/-- Restrict abstract posts to those matched by a concrete run which
avoids the finite set chosen by the caller. -/
def matched (j : Rel N X) (w : World N) (A : Finset N) (c : (I).T X) (h : Heap N)
    (Q : Family T X) : Family T X := fun y =>
  {g | g ∈ Q y ∧ ∃ u B x h', w ≤ u ∧ j u x y ∧ u.Cells h' g.1.1 ∧
    (M).Exits c h B x h' ∧ Disjoint B A}

def Pull (b : Bool) (j : Rel N X) (w : World N) (c : (I).T X) (p t : Pre N X) :=
  ∀ ⦃h g⦄, w.Cells h g.1.1 → Ready b c h → ∀ A Q R,
    matched j w A c h Q ≤ R → g ∈ p Q → g ∈ t R

variable {j : Rel N X} {i : Rel N Y} {w : World N} {p t : Pre N X} {q v : X → Pre N Y}

theorem Pull.ret {y : X} (a : j w x y) :
    Pull b j w (Tree.ret x) (fun Q => Q y) (fun Q => Q y) :=
  fun ⦃_ _⦄ cells _ _ _ _ k hp => k y ⟨hp, w, ∅, x, _, w.refl, a, cells, .ret _ _, Finset.disjoint_empty_left _⟩

theorem Pull.bind (a : Pull b j w c p t) (hd : FunSupports (↑A : Set N) d)
    (k : ∀ u x y, w ≤ u → j u x y → Pull b i u (d x) (q y) (v y)) :
    Pull b i w (Tree.bind c d) (fun Q => p (fun y => q y Q)) (fun R => t (fun y => v y R)) := by
  intro h g cells ready F Q R m hp
  refine a cells (ready.left hd) (A ∪ F) _ _ ?_ hp
  rintro y g' ⟨hq, u, B, x, h', hu, rel, cells', he, dis⟩
  obtain ⟨ha, hf⟩ := Finset.disjoint_union_right.mp dis
  refine k u x y hu rel cells' (ready.right hd he ha) F Q R ?_ hq
  rintro z a ⟨hh, u', E, z', h'', e, l, s, hs, f⟩
  exact m z ⟨hh, u', B ∪ E, z', h'', World.trans hu e, l, s, he.bind hd ha hs,
    Finset.disjoint_union_left.mpr ⟨hf, f⟩⟩

end Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments
