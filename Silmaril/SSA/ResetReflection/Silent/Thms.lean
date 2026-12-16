module

public import Silmaril.SSA.ResourceLaws.Derivation.Thms
import Silmaril.Proofs.SSA.ResetReflection.Silent

/-! A direct use of the second disjunct of Neel Krishnaswami's §4.6 simulation rule. -/

public section

namespace SSA.ResetReflection

open Nom SepAlg Ref BaseStructure Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {𝓔 : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {m : Mode} {P Q : Assn I (A :: Γ)}

variable {a b : S.LTy} {K : LTyR I Γ k} {M : LTyR I Γ a} {N : LTyR I Γ b}
  {s : RTm I Γ l (.lab k)} {u : RTm I Γ b (.lab a)}

/-- Any totally typed change of state is absorbed by silent iteration.
Both loops must be typable and the map must type at the recursive exit. -/
theorem silent_map {η : Fx} (map : Der Sg 𝓔 (.lab .tot (N.set Fx.one) u (M.set η)))
    (edge : Der Sg 𝓔 (.lab .part (.prod K N) (u.ssubst (.snd .stoup)) M))
    (left : Der Sg 𝓔 (.lab .part L (.fix s (.snd .stoup)) M))
    (right : Der Sg 𝓔 (.lab .part L (u.ssubst (.fix s (.snd .stoup))) M)) :
    Der Sg 𝓔 (.eqLab L (.fix s (.snd .stoup)) (u.ssubst (.fix s (.snd .stoup))) M) :=
  Proofs.silent_map map edge left right

variable (g : EffectSubst 𝓔) (hq : Silmaril.SSA.FixIgnores.Precise Q)
include g hq

/-- For a precise reset, only the endpoint typings are needed. -/
theorem silent (K : LTyR I Γ k)
    (left : Der Sg 𝓔 (.lab .part L (.fix s (.snd .stoup)) (inv P Q)))
    (right : Der Sg 𝓔 (.lab .part L (hv Q (.fix s (.snd .stoup))) (inv P Q))) :
    Der Sg 𝓔 (.eqLab L (.fix s (.snd .stoup)) (hv Q (.fix s (.snd .stoup))) (inv P Q)) :=
  Proofs.silent g hq K left right

/-- At an identity exit handler both typings follow. The argument may carry names. -/
theorem silent_stoup :
    Der Sg 𝓔 (.eqLab L (.fix .stoup (.snd .stoup)) (hv Q (.fix .stoup (.snd .stoup))) (inv P Q)) :=
  Proofs.silent_stoup g hq

end SSA.ResetReflection
