module

public import Silmaril.SSA.HeapLocal.Elgot.Thms

/-! # Separating tensor on Kleisli arrows, Neel Krishnaswami's heap note §4.4 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA HeapSlice
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  {X X' Y Y' Z : Family A H} {b : Bool}

noncomputable def rctx (f : Arr b X X') (Y : Family A H) : Arr b (tensor X Y) (tensor X' Y) :=
  (tensorMap f (Hom.id Y)).comp (costrength b X' Y)

noncomputable def ktensor (f : Arr b X X') (g : Arr b Y Y') : Arr b (tensor X Y) (tensor X' Y') :=
  (tensorMap f g).comp (parallel b X' Y')

theorem ret_ret (f : Hom X Y) (g : Hom Y Z) : kc (ret b f) (ret b g) = ret b (f.comp g) :=
  ret_kc _ _

theorem ctx_ret (X : Family A H) (g : Hom Y Y') : ctx X (ret b g) = ret b (tensorMap (Hom.id X) g) :=
  congrArg (tensorMap (Hom.id X) g).comp (strength_unit b X Y')

theorem rctx_swap (f : Arr b X X') (Y : Family A H) :
    rctx f Y = kc (ret b (swap X Y)) (kc (ctx Y f) (ret b (swap Y X'))) := by
  rw [ret_kc]; rfl

theorem cancel_swap (X Y : Family A H) : kc (ret b (swap X Y)) (ret b (swap Y X)) = HeapLocal.unit b (tensor X Y) := by
  rw [ret_ret]; rfl

theorem rctx_ret (f : Hom X X') (Y : Family A H) : rctx (ret b f) Y = ret b (tensorMap f (Hom.id Y)) := by
  rw [rctx_swap, ctx_ret, ret_ret, ret_ret]; rfl

theorem rctx_unit (X Y : Family A H) : rctx (HeapLocal.unit b X) Y = HeapLocal.unit b (tensor X Y) :=
  rctx_ret (Hom.id X) Y

end Silmaril.SSA.HeapLocal
