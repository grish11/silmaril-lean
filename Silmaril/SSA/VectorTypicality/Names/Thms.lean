module

public import Silmaril.SSA.VectorTypicality.Names.Defs
import Silmaril.Proofs.SSA.VectorTypicality.Names

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom

variable {N : Type} [DecidableEq N]

theorem names_map (π : FinPerm N) (ys : List N) :
    (ys.map π).toFinset = ys.toFinset.map π.toEmbedding :=
  Proofs.names_map π ys

theorem fresh_map (π : FinPerm N) {n : ℕ} {ys : List N} {D : Finset N}
    (hy : Fresh n ys D) : Fresh n (ys.map π) (D.map π.toEmbedding) :=
  Proofs.fresh_map π hy

theorem fresh_cons (n : ℕ) (y : N) (ys : List N) (D : Finset N) :
    Fresh (n + 1) (y :: ys) D ↔ y ∉ D ∧ Fresh n ys (insert y D) :=
  Proofs.fresh_cons n y ys D

/-- Equality modulo restriction preserves the number of live bound names. -/
theorem live_card [Infinite N] {X : Type} [Nominal N X] {x y : X} {B C : Finset N}
    (eq : Res.mk B x = Res.mk C y) : (B ∩ supp x).card = (C ∩ supp y).card :=
  Proofs.live_card eq

/-- Omit dead binders and pad with irrelevant fresh names without
changing the value or its nominal outcome. -/
theorem representative [Infinite N] {X : Type} [Nominal N X] (x : X)
    {B D : Finset N} {n : ℕ} (hd : Disjoint B D) (hb : (B ∩ supp x).card ≤ n) :
    ∃ ys, Fresh n ys D ∧ Res.mk ys.toFinset x = Res.mk B x :=
  Proofs.representative x hd hb

end SSA.VectorTypicality
