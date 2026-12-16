module

public import Silmaril.SSA.VectorTypicality.Defs

/-!
# Vector replacement in the sequential calculus

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions.md` §4.10.
See `NOTICES/KrishnaswamiSSA`. This is a new rule schema for the public
extension. Its premises are derivations in the original calculus.
-/

@[expose] public section

namespace SSA.VectorTypicality

open Ref SSA.Std HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N]

/-- Exactly the equations produced by the written replacement rule.
The sole constructor asks for total typing of the prefix and partial
typing of the continuation. Neither premise is an equation oracle. -/
inductive Instance : {Γ : Ctx sig} → {l : sig.LTy} → LTyR (model N) Γ l →
    RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Assn (model N) Γ → Prop where
  | replace {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty} {L : LTyR (model N) Γ l}
      {c : RTm (model N) Γ (.arr A) .reg} {r : RTm (model N) (A :: Γ) l .reg}
      {P F : Assn (model N) Γ} {Q : Post N Γ A} {n : ℕ} {ε δ : Fx} :
      Der (specs N) (effects N) (.reg .tot (.arr A (Q.hidden n) .one) c P ε) → ε.nb →
      Exact P → Q.Functional → Der (specs N) (effects N) (.reg .part L.wk r ((Q.hidden n).star F.wk) δ) →
      Instance L (.slet (.lam r) c) (specThen n P Q r) (P.star F)

/-- Retain the standard action table and the pinned `Ref.Der` judgement.
Its region-equation slot admits only the instances above. -/
noncomputable def vectorSpecs (N : Type) [DecidableEq N] [Infinite N] : Specs (model N) :=
  { specs N with ax := Instance }

end SSA.VectorTypicality
