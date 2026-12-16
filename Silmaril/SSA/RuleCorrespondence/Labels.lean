module

public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
import Silmaril.Proofs.SSA.RuleCorrespondence.Labels

/-!
# Base equations on records and under a change of stoup

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions.md`
§§4.9, 4.11 and theory §1.9. See `NOTICES/KrishnaswamiSSA`.
The semantic statements permit partial terms and arbitrary grades.
-/

public section

namespace SSA.RuleCorrespondence

open Ref Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {k l j : S.LTy} {K : LTyR I Γ k} {L : LTyR I Γ l}
  {u v : RTm I Γ l (.lab k)}

/-- A meet takes a union of the entry domains, including for nested records. -/
theorem label_meet_iff {M : LTyR I Γ k} :
    EqLab L u v (K.meet M) ↔ EqLab L u v K ∧ EqLab L u v M :=
  Proofs.label_meet_iff (L := L)

/-- Equality under an existential entry is equality after weakening the
terms, with the witness visible in the refined entry type. -/
theorem label_ex_iff {A : S.Ty} {M : LTyR I (A :: Γ) k} :
    EqLab L u v M.ex ↔ EqLab L.wk u.wk v.wk M :=
  Proofs.label_ex_iff (L := L)

variable {P : Assn I Γ} {M : LTyR I Γ j} {r s : RTm I Γ k .reg} {a b : RTm I Γ k (.lab j)}
  {η : RTm I Γ k (.lab k)} (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W)

include he hi hw

/-- Semantic up-to introduction. The continuation can change the stoup type. -/
theorem region_intro (hu : TypLab L u K) (eq : EqReg K r s P) :
    EqReg L (r.ssubst u) (s.ssubst u) P :=
  Proofs.region_intro he hi hw hu eq

/-- Up-to introduction at all entries of a label. -/
theorem label_intro (hu : TypLab L u K) (eq : EqLab K a b M) :
    EqLab L (a.ssubst u) (b.ssubst u) M :=
  Proofs.label_intro he hi hw hu eq

/-- Up-to elimination when the actual continuation absorbs the reset.
No syntactic stoup-substitution lemma is assumed. -/
theorem region_use (hr : TypReg K r P) (hs : TypReg K s P)
    (eq : EqReg K (r.ssubst η) (s.ssubst η) P) (ignores : EqLab L u (η.ssubst u) K) :
    EqReg L (.slet u r) (.slet u s) P :=
  Proofs.region_use he hi hw hr hs eq ignores

/-- Up-to elimination for the label judgement with the same entry record. -/
theorem label_use (ha : TypLab K a M) (hb : TypLab K b M)
    (eq : EqLab K (a.ssubst η) (b.ssubst η) M) (ignores : EqLab L u (η.ssubst u) K) :
    EqLab L (.slet u a) (.slet u b) M :=
  Proofs.label_use he hi hw ha hb eq ignores

/-- Simulation with a variant on the first body. The other loop and the
change of entry need only partial typings. Neither determinism nor
nonblocking nor transitivity of the variant relation is required. -/
theorem variant_sim {O : S.Ty} {j' : S.LTy} {N : LTyR I (O :: Γ) j} {N' : LTyR I Γ j'}
    {t : RTm I Γ (.prod k j) (.lab j)} {t' : RTm I Γ (.prod k j') (.lab j')}
    {h : RTm I Γ j' (.lab j)}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (wf : WellFounded ρ) (smaller : TypLab (.prod K.wk (N.lower ρ hρ)) t.wk N)
    (hs : TypLab L u K) (ht : TypLab (.prod K N') t' N') (hh : TypLab N' h N.ex)
    (square : EqLab (.prod K N') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') N.ex) :
    EqLab L (.fix u t) (h.ssubst (.fix u t')) N.ex :=
  Proofs.variant_sim he hi hw ρ hρ wf smaller hs ht hh square

end SSA.RuleCorrespondence
