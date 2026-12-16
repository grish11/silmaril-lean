module

public import Silmaril.SSA.MergeRuns.Thms

/-!
# Merging complete actions

Silmaril's sufficient structural hypothesis for Neel Krishnaswami's *ssa-v2*,
`notes/lab-assertions-par.md` §§7.5–7.6. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
universe u
namespace SSA.MergeRuns
open Nom SepAlg Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]

/-- One nonfaulting action with a fixed residual tree and part and no private names.
It can block if the output part does not fit. Every step of the operation preserves
the frame and leads to that residual, and every frame fitting both parts admits the
step. The continuation itself may be nondeterministic, diverge or fault. -/
structure Atom (M : Machine 𝔸 S W) (c : Tree S.R X) (h : W) (e : Tree S.R X) (k : W) : Prop where
  mobile : Mobile M c h ∅ e k
  action : ∃ (a : S.Act) (κ : S.R a → Tree S.R X), c = (Tree.op a).bind κ ∧
    ∀ {g w}, Join h g w → M.step a w ≠ none ∧
      ∀ {B b v}, M.Step (Tree.op a) w B (Tree.ret b) v → B = ∅ ∧ κ b = e ∧ Join k g v

end SSA.MergeRuns
