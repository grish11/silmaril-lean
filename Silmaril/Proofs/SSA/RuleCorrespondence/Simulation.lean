module

public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaStar.Thms

/-!
# Simulation by a variant in the base proof system

New derivation for Neel Krishnaswami's *ssa-v2*, theory §1.9.
See `NOTICES/KrishnaswamiSSA`. We distinguish a square expressed by
stoup lets from its contracted form. Only contractions whose endpoints
are typed are used. The semantic result is `variant_sim`.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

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
    Der Sg E (.eqLab (.prod K J') (.slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) t) (.slet t' h) J) := by
  have right := Der.stoupBetaLab (.sletLab ht' hh) hz
  have second := Der.stoupBetaLab (.sletLab (.snd .stoup) hh) hy
  have whole := Der.congSletLab (.congPair (.reflLab (.fst .stoup)) second) (.reflLab ht)
  have left := whole.transLab (.stoupBetaLab (.sletLab (.pair (.fst .stoup) hy) ht) hx)
  exact ⟨fun e => left.transLab (e.transLab right.symmLab), fun e => left.symmLab.transLab (e.transLab right)⟩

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
    Der Sg E (.eqLab L (.fix s t) (h.ssubst (.fix s t')) N.ex) := by
  have ht : Der Sg E (.lab .part (.prod K N.ex) t N.ex) :=
    .exLab (.narrowLab smaller (.prod (.refl _) (.ex_wk_lower ρ hρ N)))
  have loop := Der.fix hs ht'
  have q := Der.pair hs loop
  have lifted := Der.congSletLab (.reflLab q) square
  have left : Der Sg E (.lab .part (.prod K J')
      (.slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) t) N.ex) :=
    .sletLab (.pair (.fst .stoup) (.sletLab (.snd .stoup) hh)) ht
  have b := Der.stoupBetaLab (.sletLab q left) (.sletLab (.pair q.fst (.sletLab q.snd hh)) ht)
  have c := Der.stoupBetaLab (.sletLab q (.sletLab ht' hh)) (.sletLab unfold' hh)
  have e := b.symmLab.transLab (lifted.transLab c)
  have changeEntry := Der.stoupBetaLab (.sletLab loop hh) hu
  have back := (Der.congSletLab (.andBeta2 q.snd loop) (.reflLab hh)).transLab changeEntry
  have l := (Der.congSletLab (.congPair (.andBeta1 q.fst hs) back) (.reflLab ht)).transLab
    (.stoupBetaLab (.sletLab (.pair hs hu) ht) plug)
  have r := (Der.congSletLab (Der.fixBeta loop unfold').symmLab (.reflLab hh)).transLab changeEntry
  have fixed := r.symmLab.transLab (e.symmLab.transLab l)
  exact (Der.fixUnique ρ hρ wf smaller (.fix hs ht) fixed).symmLab

end SSA.RuleCorrespondence.Proofs
