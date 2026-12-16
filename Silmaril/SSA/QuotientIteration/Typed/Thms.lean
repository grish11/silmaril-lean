module

public import Silmaril.SSA.QuotientIteration.Typed.Defs
import Silmaril.Proofs.SSA.QuotientIteration.Typed

/-! # Sequencing and iteration at a resource precondition -/

@[expose] public section

namespace Silmaril.SSA.QuotientIteration.Typed

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {s : Finset 𝔸} {P : Finset 𝔸 → Set (X × Part 𝔸 W F)}
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W F)} {R : Finset 𝔸 → Set (Z × Part 𝔸 W F)}

variable (H : Hypotheses M sem)

/-- The existing classes at legal entries determine the family class. -/
theorem eval_injective : Function.Injective (eval (M := M) (sem := sem) (s := s) (P := P) (Q := Q)) :=
  Proofs.eval_injective

@[simp] theorem eval_proj (f : Family M sem s P Q) (e : Entry s P) :
    eval f.proj e = f.eval e := rfl

theorem Family.proj_eq_iff {f g : Family M sem s P Q} :
    f.proj = g.proj ↔ ∀ e : Entry s P, f.eval e = g.eval e :=
  ⟨fun h e => congrFun (Quotient.exact h) e, fun h => Quotient.sound (funext h)⟩

include H in
theorem Family.proj_eq_of_toPool {f g : Family M sem s P Q}
    (h : ∀ e : Entry s P, toPool M sem (f.tree e.input) = toPool M sem (g.tree e.input)) :
    f.proj = g.proj :=
  Proofs.proj_eq_of_toPool H h

theorem Family.proj_eq_of_toRes {f g : Family M sem s P Q}
    (h : ∀ e : Entry s P,
      (M.toRes F H.equivariant H.noInvent H.w1).app (f.tree e.input) =
        (M.toRes F H.equivariant H.noInvent H.w1).app (g.tree e.input)) :
    f.proj = g.proj :=
  Proofs.proj_eq_of_toRes H h

include H in
theorem seq_congr (mono : Monotone Q) {f f' : Family M sem s P Q} {g g' : Family M sem s Q R}
    (hf : f.eval = f'.eval) (hg : g.eval = g'.eval) : (f.seq g).eval = (f'.seq g').eval :=
  Proofs.seq_congr H mono hf hg

include H in
theorem dagger_congr (mono : Monotone P) {f g : Family M sem s P (Round Q P)}
    (h : f.eval = g.eval) : f.dagger.eval = g.dagger.eval :=
  Proofs.dagger_congr H mono h

/-- The intermediate assertion must be preserved when more names are known. -/
noncomputable def seq (mono : Monotone Q) :
    Class M sem s P Q → Class M sem s Q R → Class M sem s P R :=
  Quotient.map₂ Family.seq (fun _ _ hf _ _ hg => seq_congr H mono hf hg)

/-- The invariant must grow with the known names. The exit postcondition
is arbitrary and is retained in the result. -/
noncomputable def dagger (mono : Monotone P) :
    Class M sem s P (Round Q P) → Class M sem s P Q :=
  Quotient.map Family.dagger (fun _ _ h => dagger_congr H mono h)

@[simp] theorem seq_proj (mono : Monotone Q) (f : Family M sem s P Q) (g : Family M sem s Q R) :
    seq H mono f.proj g.proj = (f.seq g).proj := rfl

@[simp] theorem dagger_proj (mono : Monotone P) (f : Family M sem s P (Round Q P)) :
    dagger H mono f.proj = f.dagger.proj := rfl

end Silmaril.SSA.QuotientIteration.Typed
