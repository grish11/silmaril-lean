module

public import Silmaril.SSA.TypedCompleteness.Defs
import Silmaril.Proofs.SSA.TypedCompleteness.Reduction

/-!
# One exit suffices for Neel Krishnaswami's typed C2

New Silmaril proofs over the original sequential calculus. See
[the guide](README.md) and `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.TypedCompleteness

open Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {Sg : Specs (model N)} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}
  {P : Assn (model N) Γ} {r s : Reg sig Γ l} {ε δ : Fx} {m : Mode}

/-- Tabulation gives each leaf the effect of the body and its own input assertion. -/
theorem typed_tab {t : Reg sig (k.erase :: Γ) l}
    (h : Der Sg (effects N) (.reg m L.wk (realize (model N) t) (packed K) ε)) :
    Der Sg (effects N) (.lab m L (realize (model N) (LTm.tab k t)) (K.set ε)) :=
  Proofs.typed_tab h

/-- Tabulation respects derived equations, including those using replacement. -/
theorem tab_cong {t u : Reg sig (k.erase :: Γ) l}
    (h : Der Sg (effects N) (.eqReg L.wk (realize (model N) t) (realize (model N) u) (packed K))) :
    Der Sg (effects N)
      (.eqLab L (realize (model N) (LTm.tab k t)) (realize (model N) (LTm.tab k u)) K) :=
  Proofs.tab_cong h

theorem typed_pack (L : LTyR (model N) Γ l) :
    Der Sg (effects N) (.lab m (L.set .one) (realize (model N) (LTm.pack l .stoup)) (tagged L)) :=
  Proofs.typed_pack L

theorem typed_unpack (L : LTyR (model N) Γ l) :
    Der Sg (effects N) (.lab m (tagged L) (realize (model N) (LTm.unpack l .stoup)) (L.set .one)) :=
  Proofs.typed_unpack L

/-- A refined counterpart of the pinned `LEqv.unpack_pack` at the stoup. -/
theorem unpack_pack (L : LTyR (model N) Γ l) :
    Der Sg (effects N) (.eqLab L (realize (model N) (LTm.unpack l (LTm.pack l .stoup))) .stoup L) :=
  .effEqLab (Proofs.unpack_pack L).2 (LTyR.set_set _ _ _) (LTyR.set_set _ _ _)

theorem encode_straight (h : heapStraight r) : heapStraight (encode r) :=
  Proofs.encode_straight h

theorem decode_straight {u : Reg sig Γ (.arr l.erase)} (h : heapStraight u) :
    heapStraight (decode l u) :=
  Proofs.decode_straight h

/-- Encoding preserves the entire computation tree, including the exit index. -/
theorem encode_den (r : Reg sig Γ l) (γ : (model N).env Γ) :
    (realize (model N) (encode r)).den γ = (realize (model N) r).den γ :=
  Proofs.encode_den r γ

theorem encode_valid (L : LTyR (model N) Γ l) (r s : Reg sig Γ l) (P : Assn (model N) Γ) :
    EqReg (tagged L) (realize (model N) (encode r)) (realize (model N) (encode s)) P ↔
      EqReg L (realize (model N) r) (realize (model N) s) P :=
  Proofs.encode_valid L r s P

/-- Encoding keeps the typing mode, precondition and region effect. -/
theorem encode_typing (h : Der Sg (effects N) (.reg m L (realize (model N) r) P ε)) :
    Der Sg (effects N) (.reg m (tagged L) (realize (model N) (encode r)) P ε) :=
  Proofs.encode_typing h

/-- The retraction is an equation of the given program at the original contract.
No restriction on the proof of its typing is required. -/
theorem decode_encode (h : Der Sg (effects N) (.reg .part L (realize (model N) r) P ε)) :
    Der Sg (effects N) (.eqReg L (realize (model N) (decode l (encode r))) (realize (model N) r) P) :=
  Proofs.decode_encode h

/-- The forward map on equations needs no separate typing derivations. -/
theorem encode_equation (h : Der Sg (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P)) :
    Der Sg (effects N)
      (.eqReg (tagged L) (realize (model N) (encode r)) (realize (model N) (encode s)) P) :=
  Proofs.encode_equation h

/-- At typed endpoints, encoding also reflects derivability. -/
theorem encode_iff
    (hr : Der Sg (effects N) (.reg .part L (realize (model N) r) P ε))
    (hs : Der Sg (effects N) (.reg .part L (realize (model N) s) P δ)) :
    Der Sg (effects N)
      (.eqReg (tagged L) (realize (model N) (encode r)) (realize (model N) (encode s)) P) ↔
    Der Sg (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) :=
  Proofs.encode_iff hr hs

/-- Only the single tagged contract at the *same* input is needed. -/
theorem of_tagged (h : CompleteAt (tagged L) P) : CompleteAt L P :=
  Proofs.of_tagged h

/-- Exact reduction for the pinned rule table and standard sequential effects.
The single-exit problem still permits internal labels and stoup lets. -/
theorem typedC2_iff_singleExit : TypedC2 N ↔ SingleExit N :=
  ⟨fun h _ _ U P => h (.arr _ U .one) P, fun h _ _ L P => of_tagged (h (packed L) P)⟩

end SSA.TypedCompleteness
