module

public import Silmaril.SSA.NominalResumptions.Unrestricted

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

open Early ResumptionModel
open scoped Pointwise
variable {A : Type} [DecidableEq A] [Infinite A] {H X : NomSet A} {fit : Compatibility H}
  {p : H} (hp : Neutral fit p)

theorem legal_allCodes (K : Type) (fixed : Bool) {s : (frames fit K fixed).Data X}
    (h : (frames fit K fixed).Legal s) : (frames fit (AllCodes H X) fixed).Legal s := by
  refine ⟨h.named, h.fixed, fun π => ?_⟩
  obtain ⟨d, _, a, c⟩ := h.laws π
  refine ⟨?_, fun _ => (bounded_iff _).2
    ⟨⟨fun x => .inr x.val, fun _ _ e => Subtype.ext (Sum.inr.inj e)⟩⟩, a, c⟩
  exact ⟨d.finite_ok, d.infinite_ok, d.sub, d.prefixFin, d.prefixInf, d.startD, d.startA, d.startInf,
    fun _ => (bounded_iff _).2
      ⟨⟨fun x => .inl (.inl x.val), fun _ _ e => Subtype.ext (Sum.inl.inj (Sum.inl.inj e))⟩⟩,
    fun _ => (bounded_iff _).2
      ⟨⟨fun x => .inl x.val, fun _ _ e => Subtype.ext (Sum.inl.inj e)⟩⟩⟩

omit [DecidableEq A] [Infinite A] in
private theorem stable {B : Type} [MulAction (FinPerm A) B] (E : Set B)
    (closed : ∀ (π : FinPerm A) z, z ∈ E → π • z ∈ E) (π : FinPerm A) : π • E = E :=
  Set.Subset.antisymm (fun _ ⟨x, hx, e⟩ => e ▸ closed π x hx)
    (fun x hx => ⟨π⁻¹ • x, closed _ x hx, smul_inv_smul π x⟩)

private def paths (p : H) : Set (Slot H) :=
  {i | i.1 = p ∧ (show List H.carrier from i.2) ≠ []}

include hp in
private theorem paths_closed (π : FinPerm A) (i : Slot H) (h : i ∈ paths p) :
    π • i ∈ paths p := by
  change π • i.1 = p ∧ List.map (π • ·) (show List H.carrier from i.2) ≠ []
  refine ⟨(congrArg (π • ·) h.1).trans (hp.invariant π), ?_⟩
  exact fun eq => h.2 (List.map_eq_nil_iff.mp eq)

private def raw (p : H) : RawMeta H := (∅, ∅, paths p, {z | z.1 = p})

include hp in
private theorem raw_fixed (π : FinPerm A) : π • raw p = raw p :=
  Prod.ext Set.smul_set_empty (Prod.ext Set.smul_set_empty
    (Prod.ext (stable _ (paths_closed hp) π)
      (stable _ (fun σ z h => (congrArg (σ • ·) (show z.1 = p from h)).trans (hp.invariant σ)) π)))

private def record : Meta H := ⟨raw p, ∅, fun π _ => raw_fixed hp π⟩

private theorem good : Metadata fit (AllCodes H X) (record hp) where
  finite_ok h := by
    obtain ⟨rfl, hn⟩ := h
    obtain ⟨g, gs, he⟩ := List.exists_cons_of_ne_nil hn
    exact ⟨id, g, gs, he, hp.before g⟩
  infinite_ok h := by cases h; exact ⟨id, hp.before _⟩
  sub h := h.elim
  prefixFin _ _ _ hn h := ⟨h.1, hn⟩
  prefixInf _ _ _ hn h := ⟨h, hn⟩
  startD _ _ _ _ h := h.elim
  startA _ _ _ _ h := ⟨h.1, fun e => h.2 (List.append_eq_nil_iff.mp e).2⟩
  startInf _ _ _ _ h := h
  boundedD _ := ⟨fun _ => none, fun _ h => h.elim⟩
  boundedA _ := (bounded_iff _).2
    ⟨⟨fun x => .inl x.val, fun _ _ h => Subtype.ext (Sum.inl.inj h)⟩⟩

private def events (p : H) (S : HeapSlice.Predicate X) : Set (Slot H × Res A (X.carrier × H.carrier)) :=
  {e | e.1 ∈ paths p ∧ ∃ x, S x ∧ e.2 = Res.mk ∅ (x, p)}

include hp in
private theorem events_fixed (S : HeapSlice.Predicate X) (π : FinPerm A) :
    π • events p S = events p S := by
  apply stable
  rintro σ ⟨i, z⟩ ⟨hi, x, hx, he⟩
  refine ⟨paths_closed hp σ i hi, σ • x, S.rename σ x hx, ?_⟩
  change σ • z = _
  change z = _ at he
  rw [he, Res.smul_mk, Finset.map_empty]
  exact congrArg (fun g => Res.mk ∅ (σ • x, g)) (hp.invariant σ)

private theorem valid (fixed : Bool) (S : HeapSlice.Predicate X) :
    (frames fit (AllCodes H X) fixed).Legal (X := X) (record hp, events p S) := by
  have stable' (π : FinPerm A) : π • (record hp, events p S) = (record hp, events p S) :=
    Prod.ext (Subtype.ext (raw_fixed hp π)) (events_fixed hp S π)
  refine ⟨⟨∅, fun π _ => stable' π⟩, fun _ => stable', fun π => ?_⟩
  rw [stable']
  refine ⟨good hp, fun _ => (bounded_iff _).2
    ⟨⟨fun x => .inr x.val, fun _ _ h => Subtype.ext (Sum.inr.inj h)⟩⟩, ?_, ?_⟩
  · rintro i o ⟨hi, x, hx, he⟩
    change o = _ at he
    subst o
    let w : List H.carrier := i.2
    exact ⟨hi, ⟨w.dropLast, w.getLast hi.2, (List.dropLast_append_getLast hi.2).symm,
      hp.after _⟩, fun _ _ => hi.1⟩
  · rintro i j o ⟨hi, hy⟩ ⟨eq, w, hw⟩
    refine ⟨⟨eq.trans hi.1, ?_⟩, hy⟩
    rcases hw with ⟨_, he⟩ | ⟨_, he⟩
    · exact fun e => hi.2 (List.append_eq_nil_iff.mp (he.symm.trans e)).2
    · exact fun e => hi.2 (List.append_eq_nil_iff.mp (he.symm.trans e)).1

private def choices (fixed : Bool) (S : HeapSlice.Predicate X) :
    Static A ((unrestricted fit fixed).obj X) :=
  ⟨⟨(record hp, events p S), _, valid hp fixed S⟩, fun π =>
    Subtype.ext (Prod.ext (Subtype.ext (raw_fixed hp π)) (events_fixed hp S π))⟩

private theorem recover (fixed : Bool) (S : HeapSlice.Predicate X) (x : X) :
    ((p, [p]), Res.mk ∅ (x, p)) ∈ (choices hp fixed S).val.val.2 ↔ S x := by
  constructor
  · rintro ⟨_, y, hy, e⟩
    have : x = y := congrArg Prod.fst (emptyRestriction_injective e)
    exact this.symm ▸ hy
  · exact fun h => ⟨⟨rfl, List.cons_ne_nil _ _⟩, x, h, rfl⟩

include hp in
theorem invariantChoices (fixed : Bool) (Y : NomSet A) :
    Nonempty (HeapSlice.Predicate Y ↪ Static A ((unrestricted fit fixed).obj Y)) := by
  refine ⟨⟨choices hp fixed, fun s t e => HeapSlice.Predicate.ext fun y => ?_⟩⟩
  rw [← recover hp fixed s y, ← recover hp fixed t y, e]

variable (Fml X Y : NomSet A)

private def joinNode (a : A) (y : Static A Y) : Head A Fml X Y :=
  ⟨.op .join a (fun _ => y.val), {a}, fun π h => by
    change RawHead.op .join (π a) (fun _ => π • y.val) = _
    rw [h a (by simp), y.property]⟩

-- Join over all names so that no invariant annotation is required.
private def joins (S : Set (Static A Y)) : HeapSlice.Predicate ((heads Fml X).obj Y) where
  holds v := ∃ a y, y ∈ S ∧ v = joinNode Fml X Y a y
  rename π v := by
    rintro ⟨a, y, hy, rfl⟩
    refine ⟨π a, y, hy, Subtype.ext ?_⟩
    change RawHead.op .join (π a) (fun _ => π • y.val) = _
    rw [y.property]
    rfl

omit [Infinite A] in
private theorem joins_at (S : Set (Static A Y)) (y : Static A Y) (a : A) :
    joins Fml X Y S (joinNode Fml X Y a y) ↔ y ∈ S := by
  constructor
  · rintro ⟨b, z, hz, he⟩
    have eq := (RawHead.op.inj (congrArg Subtype.val he)).2.2
    have key : y = z := Subtype.ext (congrFun (eq_of_heq eq) .unit)
    exact key.symm ▸ hz
  · exact fun h => ⟨a, y, h, rfl⟩

include hp in
theorem layerChoices (fixed : Bool) : Nonempty
    (Set (Static A Y) ↪ Static A ((heads Fml X ⋙ unrestricted fit fixed).obj Y)) := by
  obtain ⟨f⟩ := invariantChoices hp fixed ((heads Fml X).obj Y)
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  refine ⟨⟨fun S => f (joins Fml X Y S), fun S T eq => Set.ext fun y => ?_⟩⟩
  rw [← joins_at Fml X Y S y a, ← joins_at Fml X Y T y a, f.injective eq]

omit [DecidableEq A] [Infinite A] in
theorem no_terminal_of_powersets (G : NomSet A ⥤ NomSet A)
    (h : ∀ Z : NomSet A, Nonempty (Set (Static A Z) ↪ Static A (G.obj Z))) :
    ¬ HasTerminal (Endofunctor.Coalgebra G) := by
  intro ht
  let C := ⊤_ (Endofunctor.Coalgebra G)
  have : IsIso C.str := Endofunctor.Coalgebra.Terminal.str_isIso terminalIsTerminal
  let d := inv C.str
  let r (z : Static A (G.obj C.V)) : Static A C.V :=
    ⟨d z.val, fun π => by rw [← Hom.map_smul, z.property]⟩
  have inj : Function.Injective r :=
    fun _ _ e => Subtype.ext (injective_of_mono d (congrArg Subtype.val e))
  obtain ⟨j⟩ := h C.V
  exact Function.cantor_injective _ (inj.comp j.injective)

end Proofs
end Silmaril.SSA.NominalResumptions
