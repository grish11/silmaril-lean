module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStageRounds

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageRounds
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.Tree

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Tree
open _root_.SSA.Tree (dagF dagger go rounds)

section

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

theorem dagF_rounds_succ (c : X → Tree R (Y ⊕ X)) (k : ℕ) (f : X → Tree R Y) :
    dagF (rounds c (k + 1)) f = dagF c (dagF (rounds c k) f) :=
  proof_dagF_rounds_succ c k f

theorem dagF_rounds_zero (c : X → Tree R (Y ⊕ X)) (f : X → Tree R Y) :
    dagF (rounds c 0) f = f :=
  proof_dagF_rounds_zero c f

theorem dagF_mono (c : X → Tree R (Y ⊕ X)) {f g : X → Tree R Y} (h : ∀ x, f x ≤ g x) (x : X) :
    dagF c f x ≤ dagF c g x :=
  proof_dagF_mono c h x

theorem dagF_rounds_comm (c : X → Tree R (Y ⊕ X)) (k : ℕ) (f : X → Tree R Y) :
    dagF (rounds c k) (dagF c f) = dagF c (dagF (rounds c k) f) :=
  proof_dagF_rounds_comm c k f

theorem dagger_rounds_eq (c : X → Tree R (Y ⊕ X)) (n : ℕ) (x : X) :
    dagger (rounds c (n + 1)) x = dagger c x :=
  proof_dagger_rounds_eq c n x

theorem go_rounds (c : X → Tree R (Y ⊕ X)) (n : ℕ) : go (rounds c (n + 1)) = go c :=
  proof_go_rounds c n

end

end SSA.V76b54c82.Tree
