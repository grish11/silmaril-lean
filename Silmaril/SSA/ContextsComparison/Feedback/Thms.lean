module

public import Silmaril.SSA.ContextsComparison.Derived.Thms
public import Silmaril.SSA.ContextsComparison.Feedback.Defs
import Silmaril.Proofs.SSA.ContextsComparison.Feedback.Variant

/-! # A well-founded repair of concurrent fix-ignores -/

public section

namespace SSA.ContextsComparison.Feedback

open Nom Ref SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {E : EqSem T} {Γ : Ctx S} {l k i : S.LTy}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {A : S.Ty} {J : LTyR T.parts (A :: Γ) i}

/-- If inserting a transformer at recursive calls makes the body absorb
the same transformer on entry, so does the loop with a decreasing
variant. Neither idempotence of the transformer nor a variant for the
modified body is required. -/
theorem ignores_variant (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {s : CTm T Γ l (.lab k)} {f : CTm T Γ (.prod k i) (.lab i)} {z : CTm T Γ i (.lab i)}
    (ρ : T.parts.ty A → T.parts.ty A → Prop)
    (eqv : ∀ (π : FinPerm 𝔸) x y, ρ x y → ρ (π • x) (π • y)) (wf : WellFounded ρ)
    (hs : CValidLab L s K) (hf : CValidLab (.prod K.wk (J.lower ρ eqv)) f.wk J)
    (hz : CValidLab J.ex z J.ex)
    (absorbs : let g := f.ssubst (.pair (.fst .stoup) (z.ssubst (.snd .stoup)))
      CEqLab E (.prod K J.ex) g (z.ssubst g) J.ex) :
    CEqLab E L (.fix s f) (z.ssubst (.fix s f)) J.ex :=
  Proofs.ignores_variant hE hW ρ eqv wf hs hf hz absorbs

end SSA.ContextsComparison.Feedback
