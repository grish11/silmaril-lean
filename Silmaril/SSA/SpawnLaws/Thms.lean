module

public import Silmaril.SSA.SpawnLaws.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Fault
import Silmaril.Proofs.SSA.SpawnLaws.Close
import Silmaril.Proofs.SSA.SpawnLaws.Rename

/-! # Additional laws for Neel Krishnaswami's parallel and spawn calculi -/

public section

namespace Silmaril.SSA.SpawnLaws

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] Machine.instNominalPUnit

variable (s : M.Sched) {D B : Finset 𝔸} {c : Tree S.R X} {d : Tree S.R Y} {w w' : W}

omit [Nominal 𝔸 Y] in
/-- Resuming the residual thread recovers the interleaving as an equality of trees. -/
theorem finish_race (c : Tree S.R X) (d : Tree S.R Y) (hc : Tree.FinSupp 𝔸 c) :
    (s.race c d).bind finish = s.inter c d :=
  Proofs.finish_race s c d hc

omit [Nominal 𝔸 Y] in
/-- One closed spawn retains exactly the main result of the interleaving. -/
theorem close_spawn_inter (t : Tree S.R PUnit.{u+1}) (d : Tree S.R Y)
    (ht : Tree.FinSupp 𝔸 t) :
    Sched.close (s.seqS (Sched.spawnR 𝔸 t) fun _ => Sched.lift 𝔸 d) =
      (s.inter t d).bind (fun p => Tree.ret p.2) :=
  Proofs.close_spawn_inter s t d ht

/-- Starting a thread is read-only on the whole state, independently of the child. -/
theorem spawn_ro (t : Tree S.R PUnit.{u+1}) (P : Set W) : M.Ro (Sched.spawnR 𝔸 t) P :=
  Proofs.spawn_ro t P

/-- Either side can fault, including after its peer has returned. -/
theorem faults_inter_iff (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c d w) :
    M.Faults (s.inter c d) w ↔ PoolFault M false D c d w :=
  Proofs.faults_inter_iff s hE hI g

/-- Only faults strictly before the main thread returns count. -/
theorem faults_race_iff (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c d w) :
    M.Faults (s.race c d) w ↔ PoolFault M true D c d w :=
  Proofs.faults_race_iff s hE hI g

/-- Closing the program restores faults of the residual child. -/
theorem faults_close_spawn_iff (hE : M.Equivariant) (hI : M.NoInvent) {D : Finset 𝔸}
    {t : Tree S.R PUnit.{u+1}} {d : Tree S.R Y} {w : W} (g : Known D t d w) :
    M.Faults (Sched.close (s.seqS (Sched.spawnR 𝔸 t) fun _ => Sched.lift 𝔸 d)) w ↔
      PoolFault M false D t d w :=
  Proofs.faults_close_spawn_iff s hE hI g

include s in
/-- Make names globally apart, preserving the nominal outcome of the whole pool. -/
theorem rename_exit (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c d w)
    {x : X} {y : Y} (run : JointExit M c d w B x y w') :
    M.PExitsTo D c d w (Res.mk B ((x, y), w')) :=
  Proofs.rename_exit s hE hI g run

/-- An apart run is fresh for each live pool configuration. -/
theorem joint_of_apart (hI : M.NoInvent) (g : Known D c d w)
    {x : X} {y : Y} (run : M.PExits D c d w B x y w') : JointExit M c d w B x y w' :=
  Proofs.joint_of_apart hI g run

include s in
/-- Global avoidance does not change possible divergence. -/
theorem rename_div_iff (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c d w) :
    JointDiv M c d w ↔ M.PDiv D c d w :=
  Proofs.rename_div_iff s hE hI g

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- The conjecture in §10.4 fails in the tree order, in both arguments. -/
theorem inter_not_monotone (x : X) (y : Y) :
    ¬ Monotone (fun t : Tree S.R X => s.inter t (⊥ : Tree S.R Y)) ∧
    ¬ Monotone (fun t : Tree S.R Y => s.inter (⊥ : Tree S.R X) t) :=
  Proofs.inter_not_monotone s x y

/-- Apart names preserve the residual child, main result and state together. -/
theorem exitsTo_race_iff (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c d w)
    (o : Res 𝔸 ((Y × FsTree 𝔸 S X) × W)) :
    M.ExitsTo (s.race c d) w o ↔ ∃ B t y v,
      M.PUntil D c d w B t y v ∧ Res.mk B ((y, Tree.fs 𝔸 t), v) = o :=
  Proofs.exitsTo_race_iff s hE hI g o

/-- The child must finish for a closed spawn to exit. -/
theorem exitsTo_close_spawn_iff (hE : M.Equivariant) (hI : M.NoInvent)
    {t : Tree S.R PUnit.{u+1}} (g : Known D t d w) (o : Res 𝔸 (Y × W)) :
    M.ExitsTo (Sched.close (s.seqS (Sched.spawnR 𝔸 t) fun _ => Sched.lift 𝔸 d)) w o ↔
      ∃ B y v, M.PExits D t d w B PUnit.unit y v ∧ Res.mk B (y, v) = o :=
  Proofs.exitsTo_close_spawn_iff s hE hI g o

end Silmaril.SSA.SpawnLaws
