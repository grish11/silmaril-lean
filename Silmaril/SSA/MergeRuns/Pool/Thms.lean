module

public import Silmaril.SSA.MergeRuns.Atomic.Thms
public import Silmaril.SSA.MergeRuns.Observations.Thms
public import Silmaril.SSA.SpawnLaws.Thms
import Silmaril.Proofs.SSA.MergeRuns.Projection
import Silmaril.Proofs.SSA.MergeRuns.Pools

/-!
# Merging steps of an actual two-thread pool

Silmaril extension of Neel Krishnaswami's *ssa-v2*, §§7.5–7.6.
See `NOTICES/KrishnaswamiSSA`. `PoolFault M false` counts faults of
either thread, including after the other returns.
-/

public section
universe u
namespace SSA.MergeRuns
open Nom SepAlg Machine
open Silmaril.SSA.SpawnLaws (PoolFault)

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {c d e x : Tree S.R X} {t t' : Tree S.R Y} {L : Tree S.R Y → W → Prop}
  {h i j k p g u v w : W} {D B : Finset 𝔸}

variable {r : (M.threadEnv u Y).Q} {N : Finset 𝔸}

/-- Read a finite pool prefix as a trace. On the left only the frame field
of a persistent invariant is needed. Safety on the left is unnecessary. -/
theorem trace_of_pool {J : Tree S.R X → W → Prop} (hW : NomSepAlg.W1 𝔸 W)
    (frame : ∀ {c h g w B d v}, J c h → Join h g w → M.Step c w B d v →
      ∃ i, Join i g v ∧ J d i)
    (hL : M.PersInv L) (run : M.PReaches D c t w e t' v)
    (hc : J c h) (ht : L t p) (hp : Join p u g) (hw : Join h g w) :
    ∃ k p' g' B N hs qs ms, J e k ∧ L t' p' ∧ Join p' u g' ∧ Join k g' v ∧
      Trace M (M.threadEnv u Y) D c h (t, p, g) B N e k (t', p', g') (h :: hs)
        ((t, p, g) :: qs) ms :=
  Proofs.trace_of_pool hW frame hL run hc ht hp hw

/-- Reassemble a trace, in particular the result of `Trace.drop` or `Trace.insert`,
as a run of the pool to the specified residual world. -/
theorem Trace.pool {hs qs ms}
    (run : Trace M (M.threadEnv u Y) D c h (t, p, g) B N e k r hs qs ms)
    (hW : NomSepAlg.W1 𝔸 W) (hL : M.PersInv L) (ht : L t p)
    (hp : Join p u g) (hw : Join h g w) (hv : Join k r.2.2 v) :
    M.PReaches D c t w e r.1 v :=
  Proofs.trace_pool run hW hL ht hp hw hv

/-- Reassemble an along-frame fault as a reachable fault of the pool. -/
theorem FaultAt.pool (hf : FaultAt M (M.threadEnv u Y) D c h (t, p, g) r)
    (hW : NomSepAlg.W1 𝔸 W) (hL : M.PersInv L) (ht : L t p)
    (hp : Join p u g) (hw : Join h g w) : PoolFault M false D c t w :=
  Proofs.fault_pool hf hW hL ht hp hw

/-- Exact fault correspondence for a frame-preserving thread and a persistent peer. -/
theorem poolFault_iff {J : Tree S.R X → W → Prop} (hW : NomSepAlg.W1 𝔸 W)
    (frame : ∀ {c h g w B d v}, J c h → Join h g w → M.Step c w B d v →
      ∃ i, Join i g v ∧ J d i)
    (hL : M.PersInv L) (hc : J c h) (ht : L t p) (hp : Join p u g) (hw : Join h g w) :
    PoolFault M false D c t w ↔ ∃ r, FaultAt M (M.threadEnv u Y) D c h (t, p, g) r :=
  Proofs.poolFault_iff hW frame hL hc ht hp hw

/-- Project and reassemble a raw exit, retaining the name set, both return
values and the final world. Other runs may fault. -/
theorem poolExits_iff {J : Tree S.R X → W → Prop} (hW : NomSepAlg.W1 𝔸 W)
    (frame : ∀ {c h g w B d v}, J c h → Join h g w → M.Step c w B d v →
      ∃ i, Join i g v ∧ J d i)
    (hL : M.PersInv L) (hc : J c h) (ht : L t p) (hp : Join p u g) (hw : Join h g w)
    {y : X} {z : Y} :
    M.PExits D c t w B y z v ↔ ∃ B₁ N k p' g' hs qs ms,
      Trace M (M.threadEnv u Y) D c h (t, p, g) B₁ N (Tree.ret y) k (Tree.ret z, p', g')
        (h :: hs) ((t, p, g) :: qs) ms ∧ Join k g' v ∧ B = B₁ ∪ N :=
  Proofs.poolExits_iff hW frame hL hc ht hp hw

/-- A divergent pool admits finite interference followed by thread divergence,
a finite prefix reaching peer bottom, or infinitely many peer moves. Apply
`divAt_iff`, `covers_iff` and `infs_iff` for the respective trace criteria. -/
theorem poolDiv_iff {J : Tree S.R X → W → Prop} (hW : NomSepAlg.W1 𝔸 W)
    (frame : ∀ {c h g w B d v}, J c h → Join h g w → M.Step c w B d v →
      ∃ i, Join i g v ∧ J d i)
    (hL : M.PersInv L) (hc : J c h) (ht : L t p) (hp : Join p u g) (hw : Join h g w) :
    M.PDiv D c t w ↔
      (∃ r, M.ADivAt (M.threadEnv u Y) D c h (t, p, g) r) ∨
      (∃ r, M.ACovers (M.threadEnv u Y) D c h (t, p, g) r ∧ r.1 = ⊥) ∨
      M.AInfs (M.threadEnv u Y) D c h (t, p, g) :=
  Proofs.poolDiv_iff hW frame hL hc ht hp hw

/-- The same raw exits, faults and may-divergence beside any persistent peer.
There is no invariant or safety premise on the common continuation. -/
theorem Atom.pool (a : Atom M c h x i) (b : Atom M x i e k) (s : Atom M d h e k)
    (le : room i ⊆ room h ∨ room i ⊆ room k) (ge : room h ∩ room k ⊆ room i)
    (hW : NomSepAlg.W1 𝔸 W) (hL : M.PersInv L) (hh : supp h ⊆ D) (hk : supp k ⊆ D)
    (ht : L t p) (hp : Join p u g) (hw : Join h g w) :
    (∀ B y z v, M.PExits D c t w B y z v ↔ M.PExits D d t w B y z v) ∧
      (PoolFault M false D c t w ↔ PoolFault M false D d t w) ∧
      (M.PDiv D c t w ↔ M.PDiv D d t w) :=
  Proofs.atom_pool a b s le ge hW hL hh hk ht hp hw

/-- Scheduler equality in both orders, including the case where a fault masks
all other observations in `Machine.out`. -/
theorem Atom.inter (a : Atom M c h x i) (b : Atom M x i e k) (s : Atom M d h e k)
    (le : room i ⊆ room h ∨ room i ⊆ room k) (ge : room h ∩ room k ⊆ room i)
    (hW : NomSepAlg.W1 𝔸 W) (hL : M.PersInv L) (hh : supp h ⊆ D) (hk : supp k ⊆ D)
    (ht : L t p) (hp : Join p u g) (hw : Join h g w)
    (𝒮 : M.Sched) (hE : M.Equivariant) (hI : M.NoInvent) (gc : Known D c t w)
    (gd : Known D d t w) :
    M.out (𝒮.inter c t) w = M.out (𝒮.inter d t) w ∧
      M.out (𝒮.inter t c) w = M.out (𝒮.inter t d) w :=
  Proofs.atom_inter a b s le ge hW hL hh hk ht hp hw 𝒮 hE hI gc gd

end SSA.MergeRuns
