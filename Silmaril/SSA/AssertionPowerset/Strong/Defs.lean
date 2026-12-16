module

public import Silmaril.SSA.AssertionPowerset.Iteration.Thms
public import Silmaril.SSA.Krishnaswami.Cat.ElgotMonad.Thms

/-! # Strength for Krishnaswami's assertion powersets (M1) -/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u
variable (H : Type u)

@[reducible] noncomputable def stateMonad : CategoryTheory.Monad (Type u) where
  obj := Beh H
  map f := ↾fun c => seq c (fun x => ret (f x))
  map_id _ := ConcreteCategory.hom_ext (C := Type u) _ _ fun c => seq_ret c
  map_comp f g := by
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun c => ?_
    change seq c (fun x => ret (g (f x))) = seq (seq c (fun x => ret (f x))) (fun y => ret (g y))
    simp only [seq_assoc, ret_seq]
  η :=
    { app _ := ↾ret
      naturality _ _ f := ConcreteCategory.hom_ext (C := Type u) _ _ fun x => (ret_seq x _).symm }
  μ :=
    { app _ := ↾fun c => seq c id
      naturality _ _ f := by
        refine ConcreteCategory.hom_ext (C := Type u) _ _ fun c => ?_
        change seq (seq c (fun t => ret (seq t (fun x => ret (f x))))) id = seq (seq c id) (fun x => ret (f x))
        simp only [seq_assoc, ret_seq, id_eq] }
  assoc _ := by
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun c => ?_
    change seq (seq c (fun t => ret (seq t id))) id = seq (seq c id) id
    simp only [seq_assoc, ret_seq, id_eq]
  left_unit _ := ConcreteCategory.hom_ext (C := Type u) _ _ fun c => ret_seq c id
  right_unit _ := by
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun c => ?_
    change seq (seq c (fun x => ret (ret x))) id = c
    simp only [seq_assoc, ret_seq, id_eq, seq_ret]

/-- The parameter is carried unchanged on every successful branch. -/
@[reducible] noncomputable def strongMonad : SSA.StrongMonad (Type u) where
  toMonad := stateMonad H
  str _ _ := ↾fun p => seq p.2 (fun x => ret (p.1, x))
  str_naturality u f := by
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun p => ?_
    change seq (seq p.2 (fun x => ret (f x))) (fun x => ret (u p.1, x)) =
      seq (seq p.2 (fun x => ret (p.1, x))) (fun q => ret (u q.1, f q.2))
    simp only [seq_assoc, ret_seq]
  str_leftUnitor _ := by
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun p => ?_
    change seq (seq p.2 (fun x => ret (p.1, x))) (fun q => ret q.2) = p.2
    simp only [seq_assoc, ret_seq]; exact seq_ret _
  str_associator _ _ _ := by
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun p => ?_
    change seq (seq p.2 (fun x => ret (p.1, x))) (fun q => ret (q.1.1, q.1.2, q.2)) =
      seq (seq p.2 (fun x => ret (p.1.2, x))) (fun q => ret (p.1.1, q))
    simp only [seq_assoc, ret_seq]
  str_eta _ _ := ConcreteCategory.hom_ext (C := Type u) _ _ fun p => ret_seq p.2 (fun x => ret (p.1, x))
  str_mu _ _ := by
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun p => ?_
    change seq (seq p.2 id) (fun x => ret (p.1, x)) =
      seq (seq (seq p.2 (fun x => ret (p.1, x))) (fun q => ret (seq q.2 fun x => ret (q.1, x)))) id
    simp only [seq_assoc, ret_seq, id_eq]

end Silmaril.SSA.AssertionPowerset
