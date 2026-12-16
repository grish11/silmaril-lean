module

public import Silmaril.SSA.VectorTypicality.Replacement.Thms
import Silmaril.Proofs.SSA.VectorTypicality.Continuation

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- The nested syntax of the note runs exactly the intended continuation. -/
theorem den_specThen {l : sig.LTy} (n : ℕ) (P : Assn (model N) Γ) (Q : Post N Γ A)
    (r : RTm (model N) (A :: Γ) l .reg) (γ : (model N).env Γ) :
    (specThen n P Q r).den γ = Tree.bind ((spec n P Q).den γ) (fun a => r.den (γ, a)) :=
  Proofs.den_specThen n P Q r γ

/-- Framed agreement at arbitrary exits. The continuation can diverge. -/
theorem agree_then {l : sig.LTy} {P F : Assn (model N) Γ} {Q : Post N Γ A} {n : ℕ}
    {c : RTm (model N) Γ (.arr A) .reg} {ε : Fx} (hp : Exact P) (hq : Q.Functional)
    (hc : ValidReg .tot (.arr A (Q.hidden n) .one) c P ε) (hnb : ε.nb)
    (r : RTm (model N) (A :: Γ) l .reg) :
    AgreeReg (.slet (.lam r) c) (specThen n P Q r) (P.star F) :=
  Proofs.agree_then hp hq hc hnb r

/-- The typed vector replacement of §4.10, from just the continuation
typing in the notes. No independent typing of the composite sides is assumed. -/
theorem replace_then {l : sig.LTy} {L : LTyR (model N) Γ l}
    {P F : Assn (model N) Γ} {Q : Post N Γ A} {n : ℕ}
    {c : RTm (model N) Γ (.arr A) .reg} {ε : Fx} (hp : Exact P) (hq : Q.Functional)
    (hc : ValidReg .tot (.arr A (Q.hidden n) .one) c P ε) (hnb : ε.nb)
    {r : RTm (model N) (A :: Γ) l .reg} (hr : TypReg L.wk r ((Q.hidden n).star F.wk)) :
    EqReg L (.slet (.lam r) c) (specThen n P Q r) (P.star F) :=
  Proofs.replace_then hp hq hc hnb hr

end SSA.VectorTypicality
