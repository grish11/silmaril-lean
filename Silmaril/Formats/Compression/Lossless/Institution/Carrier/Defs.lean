module

public import Silmaril.Formats.Compression.Lossless.Analysis.Aggregate.Defs
public import Silmaril.Logic.Institution.Basic
public import Mathlib.CategoryTheory.Discrete.Basic

/-! # The measured-carrier institution

The standalone measured institution. A signature is a plaintext **carrier with
a measure**, and models are encoders. This differs from the named variant
(`Inst.mInst`), which fixes the carrier and puts the measure in each sentence.

| component | here |
| --- | --- |
| signatures | `MSig`: a carrier `α` with `size : α → Nat` |
| morphisms | `MSig.Hom`: measure-preserving maps, `size' (f x) = size x` |
| sentences | `Sen A = Law A.Carrier × Nat × Nat`: a finite weighted law `P` and a threshold `p / q` |
| translation | push the law forward, `P.map f`, keeping the threshold |
| models | `PModel`: a partial encoder `α → Option Bytes`; `TModel`: a total encoder `α → Bytes` |
| reduct | pull the encoder back (restrict it), `enc ∘ f` |
| satisfaction | the strict aggregate bound `AggregateBelow enc size P p q`: coverage on positive weights, `0 < q`, positive weighted size, and `q · Σ w|enc x| < p · Σ w size x` |

The satisfaction condition is the weighted-map law (`Analysis.below_map_iff`)
together with measure preservation. The bound is a ratio of expectations, not
an expectation of pointwise ratios. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.CarrierInst

open CategoryTheory
open Silmaril.Formats.Compression.Lossless.Analysis

/-- A measured carrier. -/
structure MSig where
  Carrier : Type
  size : Carrier → Nat

/-- A measure-preserving map. -/
@[ext] structure MSig.Hom (A B : MSig) where
  map : A.Carrier → B.Carrier
  preserves : ∀ x, B.size (map x) = A.size x

instance : Category MSig where
  Hom := MSig.Hom
  id _ := ⟨id, fun _ => rfl⟩
  comp f g := ⟨g.map ∘ f.map, fun x => (g.preserves _).trans (f.preserves x)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Sentences: a finite weighted law `P` and a threshold `p / q`. -/
abbrev Sen (A : MSig) := Law A.Carrier × Nat × Nat

/-- Translation: push the law forward. -/
def Sen.map {A B : MSig} (f : A ⟶ B) (φ : Sen A) : Sen B := (φ.1.map f.map, φ.2)

/-- A partial encoder model. -/
structure PModel (A : MSig) : Type 1 where
  enc : A.Carrier → Option Bytes

/-- A total encoder model. -/
structure TModel (A : MSig) : Type 1 where
  enc : A.Carrier → Bytes

/-- Restrict a partial encoder along a map. -/
def PModel.reduct {A B : MSig} (f : A ⟶ B) (M : PModel B) : PModel A := ⟨M.enc ∘ f.map⟩

/-- Restrict a total encoder along a map. -/
def TModel.reduct {A B : MSig} (f : A ⟶ B) (T : TModel B) : TModel A := ⟨T.enc ∘ f.map⟩

/-- A total encoder as a partial one. -/
def TModel.toPModel {A : MSig} (T : TModel A) : PModel A := ⟨fun x => some (T.enc x)⟩

/-- Satisfaction: the strict aggregate bound. -/
def PSat {A : MSig} (M : PModel A) (φ : Sen A) : Prop := AggregateBelow M.enc A.size φ.1 φ.2.1 φ.2.2

/-- Satisfaction for total encoders. -/
def TSat {A : MSig} (T : TModel A) (φ : Sen A) : Prop := PSat T.toPModel φ

end Silmaril.Formats.Compression.Lossless.CarrierInst
