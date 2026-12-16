module

public import Silmaril.SSA.MergeRuns.Pool.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms
import Silmaril.Proofs.SSA.MergeRuns.Standard

/-!
# Merging a write and a free in the standard heap

New Silmaril proofs for Neel Krishnaswami's *ssa-v2*, §7.6.
For the original moving-frame law, see `SSA.Std.agreeNom_write_free`.
Here the thread owns the cell and we compare actual pools, even when the
shared suffix can fault. See `NOTICES/KrishnaswamiSSA`.
-/

public section
namespace SSA.MergeRuns
open Nom SepAlg Machine SSA.Std
open Silmaril.SSA.SpawnLaws (PoolFault)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {D : Finset 𝔸} {l : 𝔸} {h g p u w : Heap 𝔸} {e : (model 𝔸).T X}
  {t : (model 𝔸).T Y} {L : (model 𝔸).T Y → Heap 𝔸 → Prop}

/-- A write to an owned cell leaves its room unchanged. -/
theorem write_atom (hl : l ∈ h.dom) (v : Val 𝔸) (se : Supports (↑D : Set 𝔸) e) :
    Atom (model 𝔸).Mt ((writeT l v).bind fun _ => e) h e (h.set l v) :=
  Proofs.write_atom hl v se

/-- Freeing an owned cell makes more room. -/
theorem free_atom (hl : l ∈ h.dom) (se : Supports (↑D : Set 𝔸) e) :
    Atom (model 𝔸).Mt ((freeT l).bind fun _ => e) h e (h.erase l) :=
  Proofs.free_atom hl se

/-- Omit the write immediately preceding the free of the same cell.
The continuation has finite support but need not be safe. -/
theorem write_free_pool (hl : l ∈ h.dom) (v : Val 𝔸) (hh : supp h ⊆ D)
    (se : Supports (↑D : Set 𝔸) e) (hL : (model 𝔸).Mt.PersInv L) (ht : L t p)
    (hp : Join p u g) (hw : Join h g w) :
    let M := (model 𝔸).Mt
    let d := (freeT l).bind fun _ => e
    let c := (writeT l v).bind fun _ => d
    (∀ B y z w', M.PExits D c t w B y z w' ↔ M.PExits D d t w B y z w') ∧
      (PoolFault M false D c t w ↔ PoolFault M false D d t w) ∧ (M.PDiv D c t w ↔ M.PDiv D d t w) :=
  Proofs.write_free_pool hl v hh se hL ht hp hw

/-- Choose another free as the suffix. Both versions actually reach a fault,
for every peer, by scheduling the left thread first. -/
theorem double_free (hl : l ∈ w.dom) (v : Val 𝔸) (D : Finset 𝔸) (t : (model 𝔸).T Y) :
    let d := (freeT l).bind fun _ => freeT l
    PoolFault (model 𝔸).Mt false D ((writeT l v).bind fun _ => d) t w ∧
      PoolFault (model 𝔸).Mt false D d t w :=
  Proofs.double_free hl v D t

end SSA.MergeRuns
