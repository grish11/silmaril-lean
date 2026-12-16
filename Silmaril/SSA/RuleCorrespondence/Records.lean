module

public import Silmaril.SSA.RuleCorrespondence.Control
import Silmaril.Proofs.SSA.RuleCorrespondence.Records

/-!
# Syntactic equations for refined records

New derivations for Neel Krishnaswami's *ssa-v2*, theory §1.9.
See `NOTICES/KrishnaswamiSSA`. Extensionality introduces an arbitrary
variable. We exclude replacement in the premises used across the binder.
-/

public section

namespace SSA.RuleCorrespondence

open Ref BaseStructure

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {k l j : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}
  (g : EffectSubst E)

include g

/-- Derive equality at the meet from the two equations, with partial
typings at the meet (these also follow by the typing rule for meet). -/
theorem record_meet (ht : On Sg E NoReplace (.lab .part L t (M.meet N)))
    (hu : On Sg E NoReplace (.lab .part L u (M.meet N)))
    (h : On Sg E NoReplace (.eqLab L t u M)) (h' : On Sg E NoReplace (.eqLab L t u N)) :
    Der Sg E (.eqLab L t u (M.meet N)) :=
  Proofs.record_meet g ht hu h h'

/-- Derive an existential equation for any record. The witness can appear
in the entry assertions but not in either term or the stoup type. -/
theorem record_ex {A : S.Ty} {B : LTyR I (A :: Γ) k}
    (ht : On Sg E NoReplace (.lab .part L t B.ex)) (hu : On Sg E NoReplace (.lab .part L u B.ex))
    (h : On Sg E NoReplace (.eqLab L.wk t.wk u.wk B)) :
    Der Sg E (.eqLab L t u B.ex) :=
  Proofs.record_ex g ht hu h

end SSA.RuleCorrespondence
