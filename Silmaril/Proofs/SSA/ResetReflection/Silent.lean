module

public import Silmaril.SSA.ResourceLaws.Derivation.Thms

/-! A direct use of the second disjunct of Neel Krishnaswami's §4.6 simulation rule. -/

public section

namespace SSA.ResetReflection.Proofs

open Nom SepAlg Ref BaseStructure Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {𝓔 : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {m : Mode} {P Q : Assn I (A :: Γ)}

variable {a b : S.LTy} {K : LTyR I Γ k} {M : LTyR I Γ a} {N : LTyR I Γ b}
  {s : RTm I Γ l (.lab k)} {u : RTm I Γ b (.lab a)}

theorem silent_map {η : Fx} (map : Der Sg 𝓔 (.lab .tot (N.set Fx.one) u (M.set η)))
    (edge : Der Sg 𝓔 (.lab .part (.prod K N) (u.ssubst (.snd .stoup)) M))
    (left : Der Sg 𝓔 (.lab .part L (.fix s (.snd .stoup)) M))
    (right : Der Sg 𝓔 (.lab .part L (u.ssubst (.fix s (.snd .stoup))) M)) :
    Der Sg 𝓔 (.eqLab L (.fix s (.snd .stoup)) (u.ssubst (.fix s (.snd .stoup))) M) := by
  have square := Der.andBeta2 (Der.pair (Der.fst Der.stoup) edge).snd edge
  exact Der.fixSim (φ := .one) (φ' := .one) (K := K) (M' := N) (m₁ := .tot) (m₂ := .tot)
    (Or.inr ⟨trivial, trivial⟩) (.snd .stoup) (.snd .stoup) map left right square

variable (g : EffectSubst 𝓔) (hq : Silmaril.SSA.FixIgnores.Precise Q)
include g hq

theorem silent (K : LTyR I Γ k)
    (left : Der Sg 𝓔 (.lab .part L (.fix s (.snd .stoup)) (inv P Q)))
    (right : Der Sg 𝓔 (.lab .part L (hv Q (.fix s (.snd .stoup))) (inv P Q))) :
    Der Sg 𝓔 (.eqLab L (.fix s (.snd .stoup)) (hv Q (.fix s (.snd .stoup))) (inv P Q)) := by
  let M := inv P Q
  have map : Der Sg 𝓔 (.lab .tot (M.set Fx.one) (entry Q) (M.set Fx.none)) :=
    ResourceLaws.hv_typed g hq ((Der.stoup (L := (M.set Fx.one).wk)).subLab
      (.arr (fun _ _ h => h) (Fx.one_le _)))
  have b : Der Sg 𝓔 (.lab .part (.prod K M) (hv Q (.snd .stoup)) M) :=
    ResourceLaws.hv_typed g hq (.snd .stoup)
  exact silent_map (N := M) map b left right

theorem silent_stoup :
    Der Sg 𝓔 (.eqLab L (.fix .stoup (.snd .stoup)) (hv Q (.fix .stoup (.snd .stoup))) (inv P Q)) :=
  silent g hq L (.fix .stoup (.snd .stoup)) (ResourceLaws.hv_typed g hq (.fix .stoup (.snd .stoup)))

end SSA.ResetReflection.Proofs
