module

public import Silmaril.SSA.HeapLocal.Predicate.Defs

import Silmaril.Proofs.SSA.HeapLocal.Predicate

public section

namespace Silmaril.SSA.HeapLocal.Predicate

open _root_.SSA _root_.SSA.SepAlg
variable {W U V Z : Type}

theorem ret_bind (x : U) (f : U → Prog W V) : bind (ret x) f = f x :=
  Proofs.ret_bind x f

theorem bind_ret (c : Prog W U) : bind c ret = c :=
  Proofs.bind_ret c

theorem bind_assoc (c : Prog W U) (f : U → Prog W V) (g : V → Prog W Z) :
    bind (bind c f) g = bind c (fun x => bind (f x) g) :=
  Proofs.bind_assoc c f g

theorem keep_ret (x : U) (y : V) : keep x (ret y : Prog W V) = ret (x, y) :=
  Proofs.keep_ret x y

theorem keep_bind (x : U) (c : Prog W V) (g : V → Prog W Z) :
    keep x (bind c g) = bind (keep x c) (fun p => keep p.1 (g p.2)) :=
  Proofs.keep_bind x c g

variable [SepAlg W]

theorem wp_ret (P : U → Set W) (x : U) : P x ⊆ wp (ret x) P :=
  Proofs.wp_ret P x

theorem wp_bind (c : Prog W U) (f : U → Prog W V) (P : U → Set W) (Q : V → Set W)
    (hf : ∀ x, P x ⊆ wp (f x) Q) : wp c P ⊆ wp (bind c f) Q :=
  Proofs.wp_bind c f P Q hf

theorem wp_frame (c : Prog W U) (P : U → Set W) (F : Set W) :
    star (wp c P) F ⊆ wp c (fun x => star (P x) F) :=
  Proofs.wp_frame c P F

theorem wp_keep (d : Prog W V) (P : U → Set W) (Q : V → Set W) (x : U) :
    star (P x) (wp d Q) ⊆ wp (keep x d) (post P Q) :=
  Proofs.wp_keep d P Q x

theorem wp_forward (c : Prog W U) (d : Prog W V) (P : U → Set W) (Q : V → Set W) :
    star (wp c P) (wp d Q) ⊆ wp (forward c d) (post P Q) :=
  Proofs.wp_forward c d P Q

theorem wp_backward (c : Prog W U) (d : Prog W V) (P : U → Set W) (Q : V → Set W) :
    star (wp c P) (wp d Q) ⊆ wp (backward c d) (post P Q) :=
  Proofs.wp_backward c d P Q

end Silmaril.SSA.HeapLocal.Predicate
