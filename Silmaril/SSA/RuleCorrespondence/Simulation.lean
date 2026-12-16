module

public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaStar.Thms
import Silmaril.Proofs.SSA.RuleCorrespondence.Simulation

/-!
# Simulation by a variant in the base proof system

New derivation for Neel Krishnaswami's *ssa-v2*, theory §1.9.
See `NOTICES/KrishnaswamiSSA`. We distinguish a square expressed by
stoup lets from its contracted form. Only contractions whose endpoints
are typed are used. The semantic result is `variant_sim`.
-/

public section

namespace SSA.RuleCorrespondence

open Ref Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k j j' : S.LTy}
  {L : LTyR I Γ l} {K : LTyR I Γ k} {J : LTyR I Γ j} {J' : LTyR I Γ j'}
  {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k j) (.lab j)}
  {t' : RTm I Γ (.prod k j') (.lab j')} {h : RTm I Γ j' (.lab j)}

/-- With the three contracted typings the ordinary simulation square
and its stoup-let version are interderivable. -/
theorem square_iff (ht : Der Sg E (.lab .part (.prod K J) t J))
    (ht' : Der Sg E (.lab .part (.prod K J') t' J')) (hh : Der Sg E (.lab .part J' h J))
    (hy : Der Sg E (.lab .part (.prod K J') (h.ssubst (.snd .stoup)) J))
    (hx : Der Sg E (.lab .part (.prod K J') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) J))
    (hz : Der Sg E (.lab .part (.prod K J') (h.ssubst t') J)) :
    Der Sg E (.eqLab (.prod K J') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') J) ↔
    Der Sg E (.eqLab (.prod K J') (.slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) t) (.slet t' h) J) :=
  Proofs.square_iff ht ht' hh hy hx hz

/-- Partial simulation from a decreasing first body. No effect predicates
or total typings are required. The three explicit substituted typings
discharge β premises without invoking unrestricted stoup substitution. -/
theorem derive_variant {O : S.Ty} {N : LTyR I (O :: Γ) j}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (wf : WellFounded ρ) (smaller : Der Sg E (.lab .part (.prod K.wk (N.lower ρ hρ)) t.wk N))
    (hs : Der Sg E (.lab .part L s K))
    (ht' : Der Sg E (.lab .part (.prod K J') t' J')) (hh : Der Sg E (.lab .part J' h N.ex))
    (unfold' : Der Sg E (.lab .part L (t'.ssubst (.pair s (.fix s t'))) J'))
    (hu : Der Sg E (.lab .part L (h.ssubst (.fix s t')) N.ex))
    (plug : Der Sg E (.lab .part L (t.ssubst (.pair s (h.ssubst (.fix s t')))) N.ex))
    (square : Der Sg E (.eqLab (.prod K J')
      (.slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) t) (.slet t' h) N.ex)) :
    Der Sg E (.eqLab L (.fix s t) (h.ssubst (.fix s t')) N.ex) :=
  Proofs.derive_variant ρ hρ wf smaller hs ht' hh unfold' hu plug square

end SSA.RuleCorrespondence
