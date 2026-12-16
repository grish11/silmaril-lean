module

public import Silmaril.SSA.NominalResumptions.Words

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Early
open ResumptionModel

variable {A : Type} [DecidableEq A] [Infinite A] {H : NomSet A}

/-- The last-frame and post-exit tests see just the restricted final
part. This parameter makes explicit the choice of how to test a bound
name against a frame. -/
structure Compatibility (H : NomSet A) where
  fits : H → H → Prop
  after : Res A H → H → Prop

abbrev fault (d : Meta H) := d.val.1
abbrev diverge (d : Meta H) := d.val.2.1
abbrev cover (d : Meta H) := d.val.2.2.1
abbrev endless (d : Meta H) := d.val.2.2.2

def prepend (w : List H.carrier) (v : InfiniteWord H) : InfiniteWord H :=
  fun n => if h : n < w.length then w[n] else v (n - w.length)

def coverage (d : Meta H) (h : H) : Set (Word H ⊕ InfiniteWord H) :=
  {s | Sum.elim (fun w => (h, w) ∈ cover d) (fun v => (h, v) ∈ endless d) s}

variable (R : Compatibility H) (K : Type)

/-- Start and prefix closure of the result-independent data. A fault
has no other observations at that part. -/
structure Metadata (d : Meta H) : Prop where
  finite_ok {h w} : (h, w) ∈ cover d → h ∉ fault d ∧ ∃ g gs, w = g :: gs ∧ R.fits h g
  infinite_ok {h v} : (h, v) ∈ endless d → h ∉ fault d ∧ R.fits h (v 0)
  sub {h w} : (h, w) ∈ diverge d → (h, w) ∈ cover d
  prefixFin (h : H) (u v : List H.carrier) :
    u ≠ [] → (h, u ++ v) ∈ cover d → (h, u) ∈ cover d
  prefixInf (h : H) (u : List H.carrier) (v : InfiniteWord H) :
    u ≠ [] → (h, prepend u v) ∈ endless d → (h, u) ∈ cover d
  startD (h : H) (u w : List H.carrier) :
    (∀ g ∈ u, R.fits h g) → (h, w) ∈ diverge d → (h, u ++ w) ∈ diverge d
  startA (h : H) (u w : List H.carrier) :
    (∀ g ∈ u, R.fits h g) → (h, w) ∈ cover d → (h, u ++ w) ∈ cover d
  startInf (h : H) (u : List H.carrier) (v : InfiniteWord H) :
    (∀ g ∈ u, R.fits h g) → (h, v) ∈ endless d → (h, prepend u v) ∈ endless d
  boundedD (h : H) : Bounded K {w | (h, w) ∈ diverge d}
  boundedA (h : H) : Bounded K (coverage d h)

/-- Fit, sub and infinite end. Finite end is an exit copy and hence
implies finite coverage via sub. -/
def accepts (d : Meta H) (i : Slot H) (p : Res A H) : Prop :=
  i ∈ cover d ∧ (∃ (w : List H.carrier) (g : H), i.2 = w ++ [g] ∧ R.after p g) ∧
    ∀ v : InfiniteWord H, (∀ n, R.after p (v n)) → (i.1, prepend i.2 v) ∈ endless d

/-- Start and finite end, retaining the private names and the result. -/
def copies (i : Slot H) (p : Res A H) (j : Slot H) : Prop :=
  j.1 = i.1 ∧ ∃ w : List H.carrier,
    ((∀ g ∈ w, R.fits i.1 g) ∧ j.2 = w ++ (show List H.carrier from i.2)) ∨
    ((∀ g ∈ w, R.after p g) ∧ j.2 = (show List H.carrier from i.2) ++ w)

/-- The bounded early proposal. True selects individually equivariant
families, false allows a finite set of parameters for the entire family. -/
@[implicit_reducible] def frames (fixed : Bool) : Frames A where
  Part := H
  Slot := nominalSet A (Slot H)
  Meta := nominalSet A (Meta H)
  input := Prod.fst
  K := K
  good := Metadata R K
  accept := accepts R
  copy := copies R
  fixed := fixed

theorem accessible (fixed : Bool) :
    (frames R K fixed).functor.IsAccessible.{0} ∧
      ∀ Fml X, ((frames R K fixed).layer Fml X).IsAccessible.{0} :=
  (frames R K fixed).accessible

theorem final (fixed : Bool) (Fml X : NomSet A) :
    HasTerminal (Endofunctor.Coalgebra ((frames R K fixed).layer Fml X)) :=
  (frames R K fixed).layer_final Fml X

end Early

end Silmaril.SSA.NominalResumptions
