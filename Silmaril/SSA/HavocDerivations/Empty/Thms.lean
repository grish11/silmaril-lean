module

public import Silmaril.SSA.HavocDerivations.Response.Thms
import Silmaril.Proofs.SSA.HavocDerivations.Empty

/-! # A footprint that owns no cells can be erased around any action -/

public section

namespace SSA.HavocDerivations

open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {s : CTm (thr 𝔸) Γ k .reg} {ε : Fx}

/-- A pure restriction of emp has an inert reset on a typed entry.
The predicate may be false on other environments. -/
theorem erase_empty (empty : Q.Entails .emp) (h : D (.reg .part L s ((liftA T Q).star F) ε)) :
    D (.eqReg b L (CTm.havoc Q s) s ((liftA T Q).star F)) :=
  Proofs.erase_empty empty h

/-- Availability of the unit refill of a precise standard-heap predicate
is equivalent to being emp at every environment. -/
theorem available_iff_emp (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    (Q.wk (A := .unit)).Avail ↔ Q = .emp :=
  Proofs.available_iff_emp hd

/-- Any two placements agree for a predicate owning no cells,
including when the primitive frees or allocates. -/
theorem empty_placement {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)} {e : Tm sig .pure Γ (spec f).G}
    {r : CTm T (sig.etrg f :: Γ) k .reg} (p t : Placement) (empty : Q.Entails .emp)
    (h : D (.reg .part L.wk r (input Q.wk ((spec f).postAt v e) F.wk) ε)) :
    D (.eqReg b L (p.region Q f v r) (t.region Q f v r) (input Q ((spec f).preAt v e) F)) :=
  Proofs.empty_placement p t empty h

end SSA.HavocDerivations
