module

public import Silmaril.SSA.SpawnLaws.OpenExits.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

attribute [local instance] Machine.instNominalPUnit

variable {c : Tree S.R (X × Th 𝔸 S)} {d : Tree S.R X} {P : Set W} {Q : Set ((X × Th 𝔸 S) × W)}

-- The condition is invariant under changing the private names of an exit.
omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem done_perm (π : FinPerm 𝔸) (t : Th 𝔸 S) (h : t.1 = Tree.ret PUnit.unit) :
    (π • t).1 = Tree.ret PUnit.unit := by
  change π • t.1 = _
  rw [h, Tree.smul_ret]

private theorem done_res {x y : (X × Th 𝔸 S) × W} {B B' : Finset 𝔸}
    (eq : Res.mk B x = Res.mk B' y) (hx : x.1.2.1 = Tree.ret PUnit.unit) :
    y.1.2.1 = Tree.ret PUnit.unit := by
  obtain ⟨π, rfl, _⟩ := Res.exists_perm_of_mk_eq eq ∅ (Finset.disjoint_empty_right _)
    (Finset.disjoint_empty_right _)
  exact done_perm π _ hx

theorem lift_finished (hE : M.Equivariant) (hd : Tree.FinSupp 𝔸 d) :
    FinishedExits M (Sched.lift 𝔸 d) P := by
  intro _ _ _ w _ B p w' ex
  obtain ⟨_, hd⟩ := hd
  obtain ⟨_, x, _, _, y, _, _, ret, _, eq⟩ := ex.of_bind hE hd ∅
  obtain ⟨_, rfl, _⟩ := M.exits_ret_iff.mp ret
  exact done_res eq.symm fs_ret_val

theorem finished_of_agree {c' : Tree S.R (X × Th 𝔸 S)} (hc : M.Triple c P Q)
    (a : M.Agree c c' P) (h : FinishedExits M c' P) : FinishedExits M c P := by
  intro v hv g w j B p w' ex
  have nf := (hc v hv g w j).1
  have ha := ((out_eq_iff.mp (a v hv g w j)).2 nf).1
  obtain ⟨B', p', v', ex', eq⟩ := (ha _).mp ⟨B, p, w', ex, rfl⟩
  exact done_res eq.symm (h v hv g w j B' p' v' ex')

private def finishedPost (𝔸 : Type*) (S : ActSig.{u})
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] (X W : Type u) :
    Set ((X × Th 𝔸 S) × W) := {z | z.1.2.1 = Tree.ret PUnit.unit}

omit [Infinite 𝔸] in
private theorem post_supp : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (finishedPost 𝔸 S X W) := by
  apply supports_set
  exact fun π _ _ h => done_perm π _ h

private theorem post_triple (hc : M.Triple c P Q) (h : FinishedExits M c P) :
    M.Triple c P (finishedPost 𝔸 S X W) := by
  intro v hv g w j
  obtain ⟨nf, post⟩ := hc v hv g w j
  refine ⟨nf, fun B p w' ex => ?_⟩
  obtain ⟨B', p', v', z, eq, apart, _, split, _⟩ := post _ _ _ ex
  exact ⟨B', p', v', z, eq, apart, ⟨∅, post_supp, Finset.disjoint_empty_right _⟩, split,
    done_res (y := (p', z)) eq (h v hv g w j B p w' ex)⟩


private noncomputable def relift (p : X × Th 𝔸 S) : Tree S.R (X × Th 𝔸 S) :=
  Sched.lift 𝔸 (Sched.close (Tree.ret p))

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] in
private theorem relift_done {p : X × Th 𝔸 S} (h : p.2.1 = Tree.ret PUnit.unit) :
    relift p = Tree.ret p := by
  have t : p.2 = Tree.fs 𝔸 (Tree.ret PUnit.unit) := Subtype.ext (h.trans fs_ret_val.symm)
  unfold relift Sched.lift Sched.close
  rw [Tree.ret_bind, h, Tree.ret_bind, Tree.ret_bind, ← t]

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] in
private theorem relift_eq (c : Tree S.R (X × Th 𝔸 S)) :
    Sched.lift 𝔸 (Sched.close c) = c.bind relift := by
  unfold relift Sched.lift Sched.close
  simp only [Tree.ret_bind, Tree.bind_assoc]

variable (hE : M.Equivariant) (hI : M.NoInvent) (sc : Tree.FinSupp 𝔸 c) (sd : Tree.FinSupp 𝔸 d)

include hE hI sc in
theorem finished_agree (hc : M.Triple c P Q) (h : FinishedExits M c P) :
    M.Agree c (Sched.lift 𝔸 (Sched.close c)) P := by
  obtain ⟨D, sc⟩ := sc
  have ret : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (Tree.ret : X × Th 𝔸 S → Tree S.R (X × Th 𝔸 S)) := fun π _ x => Tree.smul_ret π x
  have relift_s : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (relift : X × Th 𝔸 S → Tree S.R (X × Th 𝔸 S)) := by
    intro π _ p
    simp only [relift, Sched.smul_lift, Sched.smul_close, Tree.smul_ret]
  have ha := Agree.bind hE hI sc sc ret relift_s post_supp (post_triple hc h) (Agree.refl _ _)
    (fun p _ hp _ _ _ => by rw [relift_done hp])
  rwa [Tree.bind_ret, ← relift_eq] at ha

include hE hI sc sd in
theorem open_iff (hc : M.Triple c P Q) :
    M.Agree c (Sched.lift 𝔸 d) P ↔ M.Agree (Sched.close c) d P ∧ FinishedExits M c P := by
  obtain ⟨D, sc'⟩ := sc
  obtain ⟨F, sd'⟩ := sd
  have ss : Supports (↑D : Set 𝔸) (Sched.close c) := fun π h => by rw [Sched.smul_close, sc' π h]
  have sl : Supports (↑F : Set 𝔸) (Sched.lift 𝔸 d) := fun π h => by rw [Sched.smul_lift, sd' π h]
  constructor
  · intro a
    have sk : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
        (fun p : X × Th 𝔸 S => p.2.1.bind fun _ => (Tree.ret p.1 : Tree S.R X)) := by
      intro π _ p
      simpa only [Sched.close, Tree.ret_bind, Tree.smul_ret] using
        Sched.smul_close π (Tree.ret p : Tree S.R (X × Th 𝔸 S))
    have closed : M.Agree (Sched.close c) (Sched.close (Sched.lift 𝔸 d)) P :=
      a.prefix hE hI sc' sl sk
    rw [Sched.close_lift] at closed
    exact ⟨closed, finished_of_agree hc a (lift_finished hE ⟨F, sd'⟩)⟩
  · rintro ⟨a, f⟩
    exact (finished_agree hE hI ⟨D, sc'⟩ hc f).trans (a.prefix hE hI ss sd' funSupports_liftRet)

end Silmaril.SSA.SpawnLaws.Proofs
