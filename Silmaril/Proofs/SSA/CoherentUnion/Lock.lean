module

public import Silmaril.SSA.CoherentUnion.Progress.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawReleaseR.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms


/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §4 (O1)(c) at
`95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.CoherentUnion.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {m : WithTop ℕ} {O : Finset ℕ}

variable {Q : PostT A W F X} {ℓ : A} {R : F}

/-- Acquiring and releasing any unheld share protecting the empty part
restores the part and lockset when the level test passes. -/
theorem cycle_total {cl : LCell F} {x : X} (hh : cl.held = false)
    (empty : sem cl.fml = {emp}) (key : ℓ ∈ D)
    (hx : Supports (↑D : Set A) (Tree.ret x : Tree (thrSigF A F S).R X))
    (below : Below (lvl cl.fml) m O) (post : (x, cell W ℓ cl) ∈ Q O D) :
    M.SafeDTotRev True sem lvl Q (fun _ _ => ∅) D
      (acquireN ℓ (releaseN ℓ (Tree.ret x))) (cell W ℓ cl) m O := by
  have prec : Precise sem cl.fml := fun _ _ _ h h' _ _ => by
    rw [empty] at h h'
    exact h.trans h'.symm
  have notIn : lvl cl.fml ∉ O := fun h => lt_irrefl _ (below.2 _ h)
  have hr := supports_releaseN (s := (↑D : Set A)) key hx
  refine Machine.safeDTot_acquireRev (cl := cl) (supports_acquireN key hr) hh
    (join_comm (join_emp _)) (fun _ => below) ?_
  intro r mem a b ja jb
  rw [empty] at mem
  obtain rfl : r = emp := mem
  obtain rfl := join_func ja (join_comm (join_emp _))
  obtain rfl := join_func jb (join_emp _)
  rw [NomSepAlg.supp_emp, Finset.union_empty]
  refine Machine.safeDTot_releaseRev (cl := cl.setHeld true) hr rfl prec (join_comm (join_emp _))
    (show emp ∈ sem cl.fml by rw [empty]; rfl) (join_emp emp) (fun _ => noHeld_emp) ?_
  intro u ju
  have restore : (cl.setHeld true).setHeld false = cl := by
    cases cl
    cases hh
    rfl
  rw [restore] at ju
  obtain rfl := join_func ju (join_comm (join_emp _))
  change M.SafeDTotRev True sem lvl Q _ D (Tree.ret x) _ m ((insert (lvl cl.fml) O).erase (lvl cl.fml))
  rw [Finset.erase_insert notIn]
  exact Machine.safeDTot_retRev hx post

/-- No upper tree for an immediate acquire at a half share can be
total with ceiling zero at the whole lock, regardless of its post. -/
theorem acquire_obstruction (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (he : M.Equivariant) (hi : M.NoInvent) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hs : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    (prec : Precise sem R) {b : Tree (thrSigF A F S).R X}
    (le : LeRet M sem D (acquireN ℓ c) b (cell W ℓ (halfCell false R))) :
    ¬ M.SafeDTotRev True sem lvl Q (fun _ _ => ∅) D b (cell W ℓ (LCell.full false R)) 0 O := by
  intro total
  have cmp := beforeReturn_mono hw hm he hi hs le
  let E := Env.still X (cell W ℓ (halfCell true R))
  let K := D ∪ insert ℓ (supp R)
  have key : ℓ ∈ K := Finset.mem_union_right _ (Finset.mem_insert_self ..)
  have starts := start_held (X := X) (W := W) key key
    ((Finset.subset_insert ℓ (supp R)).trans Finset.subset_union_right)
  have stuck : StuckAt M sem E K
      (Cfg.one (heldTbl ℓ R) ℓ (beforeReturn (acquireN ℓ c)) (cell W ℓ (halfCell false R)) none)
      PUnit.unit PUnit.unit := by
    rw [beforeReturn, acquireN, Tree.bind_node]
    exact stuckAt_acquire_held (R := R) (FMap.val_single_self ..) (fun _ _ _ _ _ h => h)
  have compat : ∀ q r, (∃ w, Join r (E.part q) w) → ∃ w, Join r (cell W ℓ (halfCell false R)) w := by
    rintro q r ⟨w, j⟩
    change Join r (cell W ℓ (halfCell true R)) w at j
    obtain ⟨_, atKey, _⟩ := cell_sub (Sub.of_join_right j)
    have held := (cell_sub_fml (Sub.of_join_right j) atKey).2 rfl
    exact ⟨_, cell_flip_part j atKey held.symm false⟩
  have upper := cmp.stuck E K PUnit.unit ℓ (heldTbl ℓ R) none Finset.subset_union_left starts
    (stopOk_empty none) ⟨_, fitsAt_held prec _⟩ PUnit.unit stuck
  exact progress h0 total (join_cell (cjoin_half_free R)) rfl compat cmp.valid'
    Finset.subset_union_left starts ⟨_, fitsAt_held prec _⟩ upper

end SSA.Pool.CoherentUnion.Proofs
