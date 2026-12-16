module

public import Silmaril.SSA.HeapLocal.Monad.Defs
public import Silmaril.Semantics.Calco2019.KleisliTriple

/-! # The local heap monad, Neel Krishnaswami's (K1)–(K3) -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  {X Y Z : Family A H} {b : Bool}

theorem extend_ok (f : Hom X (T b Y)) {c : T b X} {B : Finset A} {x : X}
    (e : c.run = Out.ok B x) : (extend f c).run = Out.hide B (f x).run := by
  change Out.bind c.run _ = _
  rw [e, Out.equivariant_bind_ok (run_smul f)]

theorem extend_fail (f : Hom X (T b Y)) {c : T b X} (e : c.run = Out.fail) :
    (extend f c).run = Out.fail := by
  change Out.bind c.run _ = _
  rw [e, Out.fail_bind]

theorem map_ok (f : Hom X Y) {c : T b X} {B : Finset A} {x : X} (e : c.run = Out.ok B x) :
    (map b f c).run = Out.ok B (f x) := by
  rw [map, extend_ok _ e]
  exact (Out.hide_ok B ∅ _).trans (by rw [Finset.union_empty])

theorem map_fail (f : Hom X Y) {c : T b X} (e : c.run = Out.fail) :
    (map b f c).run = Out.fail := extend_fail _ e

theorem extend_unit (b : Bool) (X : Family A H) : extend (unit b X) = Hom.id (T b X) :=
  Hom.ext fun c => Local.ext rfl (Out.bind_pure c.run)

theorem unit_extend (f : Hom X (T b Y)) : (unit b X).comp (extend f) = f :=
  Hom.ext fun x => Local.ext (f.map_fp x).symm (Out.pure_bind (run_supported f) x)

theorem extend_comp (f : Hom X (T b Y)) (g : Hom Y (T b Z)) :
    (extend f).comp (extend g) = extend (f.comp (extend g)) :=
  Hom.ext fun c => Local.ext rfl (Out.bind_assoc (run_supported f) (run_supported g) c.run)

noncomputable def tripleOver (A H : Type) [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] (b : Bool) :
    Calco2019.KleisliTriple (Family A H) where
  obj := T b
  unit := unit b
  extend := extend
  unit_extend := unit_extend
  extend_unit := extend_unit b
  extend_comp := extend_comp

/-- A categorical monad on the existing nominal heap slice. -/
noncomputable abbrev monadOver (A H : Type) [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] (b : Bool) :
    CategoryTheory.Monad (Family A H) := (tripleOver A H b).monad

noncomputable abbrev triple (A : Type) [DecidableEq A] [Infinite A] (b : Bool) :=
  tripleOver A (Heap A) b

noncomputable abbrev monad (A : Type) [DecidableEq A] [Infinite A] (b : Bool) :=
  monadOver A (Heap A) b

end Silmaril.SSA.HeapLocal
