module

public import Silmaril.SSA.BaseRecordEquality.Argument.Defs
import Silmaril.Proofs.SSA.BaseRecordEquality.Argument

/-!
# Recovering a label argument by functional observation

New derivations for Neel Krishnaswami's *ssa-v2*, base §§4.1 and 4.11.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRecordEquality

open Ref Nom SepAlg BaseStructure BaseRuleRepair

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}
  {A B : S.Ty} {T : LTyR I (B :: Γ) k}

/-- Hide any witness if each argument can be recovered after the witness
is hidden. No proof under an argument binder is required. -/
theorem ex_recoverable (g : EffectSubst E) {ε : E.E Γ} (ro : E.pred .ro ε)
    (f : Recoverable T.ex) (d : TypedEquation Sg E L.wk t.wk u.wk T) :
    TypedEquation Sg E L t u T.ex :=
  Proofs.ex_recoverable g ro f d

/-- A second route to meet. The argument must be recoverable on the
union. The two sides need not be distinguishable there. -/
theorem meet_recoverable (g : EffectSubst E) {ε : E.E Γ} (ro : E.pred .ro ε)
    (f : Recoverable (M.meet N))
    (d : TypedEquation Sg E L t u M) (e : TypedEquation Sg E L t u N) :
    TypedEquation Sg E L t u (M.meet N) :=
  Proofs.meet_recoverable g ro f d e

end SSA.BaseRecordEquality
