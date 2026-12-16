module

public import Silmaril.SSA.VectorTypicality.Names.Thms
public import Silmaril.SSA.HeapTypicality.Blocks.Thms

/-!
# Vector replacement in Neel Krishnaswami's standard SSA heap model

New formalization of `notes/lab-assertions.md` §§4.10 and 6.4 of *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. The syntax uses the original region constructors.
-/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- A semantic assertion with an ordered list of location parameters.
Only lists of the chosen arity are inspected by the replacement statement. -/
structure Post (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (A : sig.Ty) where
  sat : (model N).env Γ → List N → (model N).ty A → Set (Heap N)
  perm : ∀ (π : FinPerm N) γ ys a h, h ∈ sat γ ys a →
    π • h ∈ sat (π • γ) (ys.map π) (π • a)

namespace Post

/-- Strict exactness of the existential heap and uniqueness of the result
at fixed parameters. Empty fibers are allowed. -/
def Functional (Q : Post N Γ A) : Prop :=
  ∀ γ ys a b u v, u ∈ Q.sat γ ys a → v ∈ Q.sat γ ys b → (a, u) = (b, v)

/-- Existentially hide a vector of distinct names fresh for the input environment. -/
def hidden (Q : Post N Γ A) (n : ℕ) : Assn (model N) (A :: Γ) where
  sat δ := {u | ∃ ys, Fresh n ys (supp δ.1) ∧ u ∈ Q.sat δ.1 ys δ.2}
  smul_mem π δ u := fun ⟨ys, hy, hu⟩ =>
    ⟨ys.map π, (map_supp π δ.1) ▸ fresh_map π hy, Q.perm π δ.1 ys δ.2 u hu⟩

/-- Ignore the unit returned by exhale. -/
def skip (Q : Post N Γ A) : Post N (.unit :: Γ) A where
  sat δ := Q.sat δ.1
  perm π δ := Q.perm π δ.1

/-- The newest name is the first of the remaining parameters. -/
def next (Q : Post N Γ A) : Post N (.base .loc :: Γ) A where
  sat δ ys := Q.sat δ.1 (δ.2 :: ys)
  perm π δ ys := Q.perm π δ.1 (δ.2 :: ys)

/-- With all parameters in the context the post is an ordinary assertion. -/
def last (Q : Post N Γ A) : Assn (model N) (A :: Γ) where
  sat δ := Q.sat δ.1 [] δ.2
  smul_mem π δ := Q.perm π δ.1 [] δ.2

/-- Outcomes at one fixed fresh vector. The final state includes
the unchanged external frame. -/
def outcomes (Q : Post N Γ A) (γ : (model N).env Γ) (ys : List N) (g : Heap N) :
    Set (Res N ((model N).ty A × Heap N)) :=
  {o | ∃ a u w, u ∈ Q.sat γ ys a ∧ Join u g w ∧ o = Res.mk ys.toFinset (a, w)}

end Post

/-- Generate the vector in order and inhale. Each shift keeps the result
variable in scope and keeps the private names out of the continuation. -/
noncomputable def generateThen {l : sig.LTy} : (n : ℕ) → {Γ : Ctx sig} → Post N Γ A →
    RTm (model N) (A :: Γ) l .reg → RTm (model N) Γ l .reg
  | 0, _, Q, r => .inhale A Q.last r
  | k + 1, _, Q, r => .new (generateThen k Q.next (r.ren Ren.wk.lift))

/-- The right side of §4.10, with a continuation at arbitrary exits. -/
noncomputable def specThen {l : sig.LTy} (n : ℕ) (P : Assn (model N) Γ) (Q : Post N Γ A)
    (r : RTm (model N) (A :: Γ) l .reg) : RTm (model N) Γ l .reg :=
  .exhale .unit P.wk (generateThen n Q.skip (r.ren Ren.wk.lift))

/-- Generate the vector, inhale and return the witness. -/
noncomputable def generate (n : ℕ) (Q : Post N Γ A) : RTm (model N) Γ (.arr A) .reg :=
  generateThen n Q (RTm.exit (.var .z))

/-- The vector specification statement with the identity continuation. -/
noncomputable def spec (n : ℕ) (P : Assn (model N) Γ) (Q : Post N Γ A) : RTm (model N) Γ (.arr A) .reg :=
  specThen n P Q (RTm.exit (.var .z))

/-- At most `k` private names occur in the result and final heap combined.
The second index is the block's allocation bound from `HeapTypicality.LocalPost`. -/
def Live (k n : ℕ) (r : RTm (model N) Γ (.arr A) .reg) (P : Assn (model N) Γ) : Prop :=
  ∀ γ w, w ∈ P.sat γ → ∀ B a u, (model N).M.Exits (r.den γ) w B a u →
    Disjoint B (supp γ) → B.card ≤ n → (B ∩ supp (a, u)).card ≤ k

end SSA.VectorTypicality
