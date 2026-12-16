module

public import Silmaril.SSA.HeapLocal.Strength.Defs
import Silmaril.Proofs.SSA.HeapLocal.Strength

/-! # The separating strength and its opposite -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  {X Y : Family A H} {b : Bool}

theorem fresh_sep {g : H} {c : T b Y} {B : Finset A} {y : Y}
    (h : Disjoint (domain A g) (domain A c.heap)) (he : c.run = Out.ok B y) (hf : Disjoint B (domain A g)) :
    Disjoint (domain A g) (domain A (Y.fp y)) :=
  Proofs.fresh_sep h he hf

theorem carry_valid (p : tensor X (T b Y)) : Outcome b (tensor X Y) p.fp (carry p) :=
  Proofs.carry_valid p

theorem carry_smul (π : FinPerm A) (p : tensor X (T b Y)) : carry (π • p) = π • carry p :=
  Proofs.carry_smul π p

/-- The morphism from §4.3. It commutes with renaming and preserves the joint heap. -/
noncomputable def strength (b : Bool) (X Y : Family A H) : Hom (tensor X (T b Y)) (T b (tensor X Y)) where
  toFun p := ⟨p.fp, carry p, carry_valid p⟩
  map_smul π p := Local.ext rfl (carry_smul π p)
  map_fp _ := rfl

noncomputable def costrength (b : Bool) (X Y : Family A H) : Hom (tensor (T b X) Y) (T b (tensor X Y)) :=
  ((swap (T b X) Y).comp (strength b Y X)).comp (map b (swap Y X))

theorem strength_ok (p : tensor X (T b Y)) {B : Finset A} {y : Y}
    (e : p.snd.run = Out.ok B y) (h : Disjoint B (supp (𝔸 := A) p.fst)) :
    (strength b X Y p).run =
      Out.ok B (joint p.fst y (fresh_sep (separate_inputs p) e (h.mono_right (dom_support X p.fst)))) :=
  Proofs.carry_ok p e h _

theorem strength_fail (p : tensor X (T b Y)) (e : p.snd.run = Out.fail) :
    (strength b X Y p).run = Out.fail := by
  change Out.bind p.snd.run _ = _
  rw [e, Out.fail_bind]

theorem costrength_ok (p : tensor (T b X) Y) {B : Finset A} {x : X}
    (e : p.fst.run = Out.ok B x) (h : Disjoint B (supp (𝔸 := A) p.snd)) :
    (costrength b X Y p).run =
      Out.ok B (joint x p.snd (fresh_sep (separate_inputs p).symm e (h.mono_right (dom_support Y p.snd))).symm) :=
  (map_ok (swap Y X) (strength_ok (swap _ _ p) e h)).trans
    (congrArg (Out.ok B) (Split.Pair.ext rfl rfl))

theorem costrength_fail (p : tensor (T b X) Y) (e : p.fst.run = Out.fail) :
    (costrength b X Y p).run = Out.fail :=
  map_fail _ (strength_fail (swap _ _ p) e)

end Silmaril.SSA.HeapLocal
