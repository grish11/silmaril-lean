module

public import Silmaril.SSA.HeapInterference.Defs

import Silmaril.Proofs.SSA.HeapInterference.Runs

/-! # Two threads contending for the same cell
New proofs for Neel Krishnaswami’s *ssa-v2* §4.13. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.HeapInterference

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Both exhale predicates determine the residual heap and unit witness. -/
theorem determinate (l : 𝔸) (p : Option ℕ) : (family l p).Determinate :=
  Proofs.determinate l p

/-- The competitor makes no fresh names and takes the cell by a marked move. -/
theorem take_cell (l : 𝔸) : (opponent 𝔸).move (waiting l) ∅ true (holding l) :=
  Proofs.take_cell l

/-- Exhale followed by the competitor’s inhale reaches the continuation with an empty part. -/
theorem interference (l : 𝔸) (p : Option ℕ) (h : Heap 𝔸) (k : Code 𝔸)
    (D : Finset 𝔸) (hh : h ∈ (family l p).sat .unit) (hk : Supports (↑D : Set 𝔸) k) :
    (model 𝔸).Mt.ARuns (opponent 𝔸) D (giveUp l p k) h (waiting l) ∅ ∅ k emp (holding l) :=
  Proofs.interference l p h k D hh hk

/-- An occupied address prevents every refill step, even with an unspecified value. -/
theorem inhale_blocked (l : 𝔸) (q : Option ℕ) (k : Code 𝔸) (w : Heap 𝔸) (hl : l ∈ w.dom)
    (B : Finset 𝔸) (c : Code 𝔸) (w' : Heap 𝔸) :
    ¬ (model 𝔸).Mt.Step (takeBack l q k) w B c w' :=
  Proofs.inhale_blocked l q k w hl B c w'

/-- Returning without releasing the cell cannot expose the holding state. -/
theorem return_excludes (l : 𝔸) (h : Heap 𝔸) (hl : l ∈ h.dom) (D : Finset 𝔸) :
    ¬ (model 𝔸).Mt.ACovers (opponent 𝔸) D (Tree.ret PUnit.unit) h (waiting l) (holding l) :=
  Proofs.return_excludes l h hl D

/-- Neither before nor after the write can the competitor take the cell. -/
theorem store_excludes (l : 𝔸) (n : ℕ) (h : Heap 𝔸) (hl : l ∈ h.dom) (D : Finset 𝔸) :
    ¬ (model 𝔸).Mt.ACovers (opponent 𝔸) D (store l n) h (waiting l) (holding l) :=
  Proofs.store_excludes l n h hl D

end SSA.HeapInterference
