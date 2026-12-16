module

public import Silmaril.SSA.BasePreservation.Live.Thms

/-!
# Obtaining a live name by explicit generation

New syntactic results for Neel Krishnaswami's *ssa-v2*, base S2
and §4.10. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BasePreservation.Generation

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N]

/-- Turn selected empty-heap location inhales into `new`. Recurse
along the region spine. Unchanged subterms are unrestricted. -/
inductive Generate : {Γ : Ctx sig} → {l : sig.LTy} →
    RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | same {Γ l} (r : RTm (model N) Γ l .reg) : Generate r r
  | pick {Γ l} {r t : RTm (model N) (Addr :: Γ) l .reg} :
      Generate r t → Generate (.inhale Addr .emp r) (.new t)
  | slet {Γ l k} (x : RTm (model N) Γ l (.lab k)) {r t : RTm (model N) Γ k .reg} :
      Generate r t → Generate (.slet x r) (.slet x t)
  | let_ {Γ l A} (v : Tm sig .pure Γ A) {r t : RTm (model N) (A :: Γ) l .reg} :
      Generate r t → Generate (.let_ v r) (.let_ v t)
  | letpair {Γ l A B} (v : Tm sig .pure Γ (.prod A B)) {r t : RTm (model N) (B :: A :: Γ) l .reg} :
      Generate r t → Generate (.letpair v r) (.letpair v t)
  | case {Γ l A B} (v : Tm sig .pure Γ (.sum A B)) {r t : RTm (model N) (A :: Γ) l .reg}
      {s u : RTm (model N) (B :: Γ) l .reg} :
      Generate r t → Generate s u → Generate (.case v r s) (.case v t u)
  | op {Γ l f} (v : Tm sig .pure Γ (sig.esrc f)) {r t : RTm (model N) (sig.etrg f :: Γ) l .reg} :
      f ≠ .alloc → Generate r t → Generate (.op f v r) (.op f v t)
  | inhale {Γ l A} (P : Assn (model N) (A :: Γ)) {r t : RTm (model N) (A :: Γ) l .reg} :
      Generate r t → Generate (.inhale A P r) (.inhale A P t)
  | exhale {Γ l A} (P : Assn (model N) (A :: Γ)) {r t : RTm (model N) (A :: Γ) l .reg} :
      Generate r t → Generate (.exhale A P r) (.exhale A P t)
  | observe {Γ l A} (P : Assn (model N) (A :: Γ)) {r t : RTm (model N) (A :: Γ) l .reg} :
      Generate r t → Generate (.observe A P r) (.observe A P t)
  | new {Γ l} {r t : RTm (model N) (Addr :: Γ) l .reg} :
      Generate r t → Generate (.new r) (.new t)

end SSA.BasePreservation.Generation
