module

public import Silmaril.SSA.Krishnaswami.Conc.MetaRen.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Eq.Thms
public import Silmaril.SSA.ContextsComparison.Calculus.Defs
import Silmaril.Proofs.SSA.ContextsComparison.Calculus.Branch
import Silmaril.Proofs.SSA.ContextsComparison.Calculus.Labels

/-! # Derivations in Neel Krishnaswami’s pinned concurrent calculus -/

public section

namespace SSA.ContextsComparison.Calculus

open Nom Ref SepAlg
open scoped ProdAlg

section Branch

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k m : S.LTy} {L : LTyR T.parts Γ l} {b : Bool}
  {A B : S.Ty} {P : CAssn T Γ} {ε : 𝓔.E Γ}

local notation "D" => CDer Sg 𝓔 Ax

variable (cl : CLaw.SubstClosed 𝓔 Ax)
include cl

/-- A forced left branch needs only the live arm's ordinary case
typing. The other arm is arbitrary. -/
theorem branch {v : Tm S .pure Γ (.sum A B)} {u : Tm S .pure Γ A}
    {r : CTm T (A :: Γ) l .reg} (s : CTm T (B :: Γ) l .reg)
    (eq : ∀ γ, (P.sat γ).Nonempty → I.val v γ = .inl (I.val u γ))
    (live : D (.reg .part L.wk r (P.wk.and (Assn.inlTop v)) (𝓔.wk ε))) :
    D (.eqReg b L (.case v r s) (r.subst₁ u) P) :=
  Proofs.branch cl s eq live

end Branch

section Labels

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k m : S.LTy} {L : LTyR T.parts Γ l} {b : Bool}
  {A B : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}

local notation "D" => CDer Sg 𝓔 Ax

variable (cl : CLaw.SubstClosed 𝓔 Ax)
include cl

/-- Neither η typing has to be supplied. Weaken both effects before
using η and restore the annotation on the equation. -/
theorem extensional {t u : CTm T Γ l (.lab (.arr A))} {ψ δ : Fx}
    (ht : D (.lab .part L t (.arr A P ψ))) (hu : D (.lab .part L u (.arr A P δ)))
    (eq : D (.eqReg b L.wk (.app t.wk (.var .z)) (.app u.wk (.var .z)) P)) :
    D (.eqLab b L t u (.arr A P φ)) :=
  Proofs.extensional cl ht hu eq

/-- The meet uses region disjunction at each arrow. Endpoint typings
at the meet can be obtained with CDer.meet. -/
theorem meet {M N : LTyR T.parts Γ k} {t u : CTm T Γ l (.lab k)}
    (ht : D (.lab .part L t (M.meet N))) (hu : D (.lab .part L u (M.meet N)))
    (e : D (.eqLab b L t u M)) (f : D (.eqLab b L t u N)) :
    D (.eqLab b L t u (M.meet N)) :=
  Proofs.meet cl ht hu e f

/-- Exchange the fresh argument and the existential witness. The terms
and stoup are weakenings, so neither can depend on the witness. -/
theorem exists_label {M : LTyR T.parts (B :: Γ) k} {t u : CTm T Γ l (.lab k)}
    (ht : D (.lab .part L t M.ex)) (hu : D (.lab .part L u M.ex))
    (e : D (.eqLab b L.wk t.wk u.wk M)) :
    D (.eqLab b L t u M.ex) :=
  Proofs.exists_label cl ht hu e

/-- With an empty entry domain every pair of labels is equated.
Their bodies need no typing premises. -/
theorem empty_labels {N : LTyR T.parts Γ m} (h : ∀ γ x, N.at γ x = ∅)
    (t u : CTm T Γ l (.lab m)) : D (.eqLab b L t u N) :=
  Proofs.empty_labels cl h t u

/-- Replace an unreachable block of arbitrary shape beside a typed
live label. This gives a derivation at either equation flag. -/
theorem dead_block {M : LTyR T.parts Γ k} {N : LTyR T.parts Γ m} {P : CAssn T Γ}
    {r : CTm T Γ (.prod k m) .reg} {t : CTm T Γ l (.lab k)} {ε : 𝓔.E Γ}
    (hr : D (.reg .part (.prod M N) r P ε)) (ht : D (.lab .part L t M))
    (h : ∀ γ x, N.at γ x = ∅) (u v : CTm T Γ l (.lab m)) :
    D (.eqReg b L (.slet (.pair t u) r) (.slet (.pair t v) r) P) :=
  Proofs.dead_block cl hr ht h u v

end Labels

end SSA.ContextsComparison.Calculus
