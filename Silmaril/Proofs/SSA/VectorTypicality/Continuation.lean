module

public import Silmaril.SSA.VectorTypicality.Replacement.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

private theorem shifted {l : sig.LTy} {B : sig.Ty} (r : RTm (model N) (A :: Γ) l .reg)
    (γ : (model N).env Γ) (b : (model N).ty B) (a : (model N).ty A) :
    (r.ren (Ren.wk (A := B)).lift).den ((γ, b), a) = r.den (γ, a) := by
  rw [RTm.den_ren, Model.renEnv_lift, Model.renEnv_wk]

private theorem den_generate {l : sig.LTy} (n : ℕ) (Q : Post N Γ A)
    (r : RTm (model N) (A :: Γ) l .reg) (γ : (model N).env Γ) :
    (generateThen n Q r).den γ = Tree.bind ((generate n Q).den γ) (fun a => r.den (γ, a)) := by
  induction n generalizing Γ with
  | zero =>
    change Tree.bind _ _ = Tree.bind (Tree.bind _ (fun x => Tree.ret ((model N).val (.var .z) (γ, x)))) _
    simp only [Model.val, Model.var, Tree.bind_ret]
  | succ n ih =>
    change Tree.bind (model N).new (fun y : N => (generateThen n Q.next (r.ren Ren.wk.lift)).den (γ, y)) =
      Tree.bind (Tree.bind (model N).new (fun y : N => (generate n Q.next).den (γ, y))) _
    rw [Tree.bind_assoc]
    congr 1
    funext y
    rw [ih]
    congr 1
    funext a
    exact shifted r γ (B := .base .loc) y a

/-- The nested syntax of the note runs exactly the intended continuation. -/
theorem Proofs.den_specThen {l : sig.LTy} (n : ℕ) (P : Assn (model N) Γ) (Q : Post N Γ A)
    (r : RTm (model N) (A :: Γ) l .reg) (γ : (model N).env Γ) :
    (specThen n P Q r).den γ = Tree.bind ((spec n P Q).den γ) (fun a => r.den (γ, a)) := by
  change Tree.bind _ (fun u => (generateThen n Q.skip (r.ren Ren.wk.lift)).den (γ, u)) =
    Tree.bind (Tree.bind _ (fun u => (generate n Q.skip).den (γ, u))) _
  rw [Tree.bind_assoc]
  congr 1
  funext u
  rw [den_generate]
  congr 1
  funext a
  exact shifted r γ (B := .unit) u a

/-- Framed agreement at arbitrary exits. The continuation can diverge. -/
theorem Proofs.agree_then {l : sig.LTy} {P F : Assn (model N) Γ} {Q : Post N Γ A} {n : ℕ}
    {c : RTm (model N) Γ (.arr A) .reg} {ε : Fx} (hp : Exact P) (hq : Q.Functional)
    (hc : ValidReg .tot (.arr A (Q.hidden n) .one) c P ε) (hnb : ε.nb)
    (r : RTm (model N) (A :: Γ) l .reg) :
    AgreeReg (.slet (.lam r) c) (specThen n P Q r) (P.star F) := by
  intro γ
  rw [Proofs.den_specThen]
  exact Machine.Agree.prefix (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) (c.supports_den γ) ((spec n P Q).supports_den γ)
    (funSupports_cont r γ id fun _ _ => rfl) ((replace hp hq hc hnb).frame F γ)

/-- The typed vector replacement of §4.10, from just the continuation
typing in the notes. No independent typing of the composite sides is assumed. -/
theorem Proofs.replace_then {l : sig.LTy} {L : LTyR (model N) Γ l}
    {P F : Assn (model N) Γ} {Q : Post N Γ A} {n : ℕ}
    {c : RTm (model N) Γ (.arr A) .reg} {ε : Fx} (hp : Exact P) (hq : Q.Functional)
    (hc : ValidReg .tot (.arr A (Q.hidden n) .one) c P ε) (hnb : ε.nb)
    {r : RTm (model N) (A :: Γ) l .reg} (hr : TypReg L.wk r ((Q.hidden n).star F.wk)) :
    EqReg L (.slet (.lam r) c) (specThen n P Q r) (P.star F) := by
  have ht : ValidReg .part (.arr A (Q.hidden n) .none) c P Fx.none :=
    validReg_none_iff.mpr (fun γ => (hc γ).1.1)
  have hu := ValidReg.slet equivariant noInvent Heap.w1 (ValidLab.lam (validReg_none_iff.mpr hr))
    (ht.frame Heap.w1 F)
  have ha := Proofs.agree_then (F := F) hp hq hc hnb r
  exact ⟨hu, validReg_none_iff.mpr (fun γ => (hu.typ γ).of_agree (ha γ)), ha⟩

end SSA.VectorTypicality
