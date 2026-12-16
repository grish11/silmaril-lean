module

public import Silmaril.SSA.AssertionSigma.Predicates.Thms

/-! Recover the joint graph from the images of singleton tests. -/

public section

namespace Silmaril.SSA.AssertionSigma.Proofs

variable {X Y : Type*} [Primcodable X] [Primcodable Y]
  {F : Set Y → Set X} {r : X → Set Y}

omit [Primcodable X] in
private theorem at_singleton (hr : Represents (enumerable Y) F r) (x : X) (y : Y) :
    x ∈ F {y} ↔ y ∈ r x := by
  rw [hr _ (enumerable_singleton y)]
  exact ⟨fun ⟨w, h, e⟩ => (show w = y from e) ▸ h, fun h => ⟨y, h, rfl⟩⟩

theorem effective_representation :
    PreservesCovers (enumerable Y) F ∧ REPred (fun z : X × Y => z.1 ∈ F {z.2}) ↔
      ∃! r, Represents (enumerable Y) F r ∧ REPred (fun z : X × Y => z.2 ∈ r z.1) := by
  constructor
  · rintro ⟨h, k⟩
    obtain ⟨s, m⟩ := covers_iff_represents.mp h
    refine ⟨s, ⟨m, k.of_eq (fun z => at_singleton m z.1 z.2)⟩, ?_⟩
    intro t ht
    ext x y
    exact (at_singleton ht.1 x y).symm.trans (at_singleton m x y)
  · rintro ⟨s, ⟨m, k⟩, _⟩
    exact ⟨covers_iff_represents.mpr ⟨s, m⟩, k.of_eq fun z => (at_singleton m z.1 z.2).symm⟩

theorem partrec_graph {f : X →. Y} (hf : Partrec f) : REPred (fun z : X × Y => z.2 ∈ f z.1) := by
  have a : REPred (fun z : (X × Y) × Y => z.2 = z.1.2) :=
    (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).computablePred.to_re
  apply ((hf.comp (Computable.fst (β := Y))).bind (Partrec.to₂ a)).dom_re.of_eq
  intro z
  simp [Part.dom_iff_mem]

omit [Primcodable X] in
private theorem meet_iff_single (hr : Represents (enumerable Y) F r) :
    PreservesInter (enumerable Y) F ↔ ∀ x, (r x).Subsingleton := by
  constructor
  · intro h x y hy w hw
    have e := h _ (enumerable_singleton y) _ (enumerable_singleton w)
    rw [hr _ (enumerable_inter (enumerable_singleton y) (enumerable_singleton w))] at e
    have k : x ∈ may r ({y} ∩ {w}) := by
      rw [e]
      exact ⟨(at_singleton hr x y).mpr hy, (at_singleton hr x w).mpr hw⟩
    obtain ⟨_, _, a, b⟩ := k
    exact a.symm.trans b
  · intro h A a B b
    rw [hr _ (enumerable_inter a b), hr A a, hr B b]
    ext x
    exact ⟨fun ⟨y, m, k, l⟩ => ⟨⟨y, m, k⟩, ⟨y, m, l⟩⟩,
      fun ⟨⟨y, m, k⟩, z, n, l⟩ => ⟨y, m, k, h x n m ▸ l⟩⟩

theorem effective_partial_representation :
    PreservesCovers (enumerable Y) F ∧ REPred (fun z : X × Y => z.1 ∈ F {z.2}) ∧
      PreservesInter (enumerable Y) F ↔
      ∃! f : X →. Y, Partrec f ∧ Represents (enumerable Y) F (fun x => {y | y ∈ f x}) := by
  constructor
  · rintro ⟨h, k, m⟩
    obtain ⟨s, ⟨hs, es⟩, _⟩ := effective_representation.mp ⟨h, k⟩
    obtain ⟨f, hf, sound, dom⟩ := enumerable_select (R := {z : X × Y | z.2 ∈ s z.1}) es
    have e : (fun x => {y | y ∈ f x}) = s := by
      ext x y
      refine ⟨sound x y, fun hy => ?_⟩
      obtain ⟨w, a⟩ := Part.dom_iff_mem.mp ((dom x).mpr ⟨y, hy⟩)
      exact ((meet_iff_single hs).mp m x (sound x w a) hy) ▸ a
    have t : Represents (enumerable Y) F (fun x => {y | y ∈ f x}) := e.symm ▸ hs
    refine ⟨f, ⟨hf, t⟩, fun g hg => ?_⟩
    funext x
    exact Part.ext fun y => (at_singleton hg.2 x y).symm.trans (at_singleton t x y)
  · rintro ⟨f, ⟨hf, hr⟩, _⟩
    exact ⟨covers_iff_represents.mpr ⟨_, hr⟩,
      (partrec_graph hf).of_eq (fun z => (at_singleton hr z.1 z.2).symm),
      (meet_iff_single hr).mpr (fun _ _ a _ b => Part.mem_unique a b)⟩

/-- Every subset is the increasing union of finite subsets. -/
theorem all_of_chainClosed {Z : Type*} [Encodable Z] {A : Tests Z} [ChainClosed A]
    (single : ∀ z, {z} ∈ A) (union : ∀ P ∈ A, ∀ Q ∈ A, P ∪ Q ∈ A) : A = Set.univ := by
  have fin (Q : Set Z) (h : Q.Finite) : Q ∈ A := by
    induction Q, h using Set.Finite.induction_on with
    | empty => exact ChainClosed.empty_mem
    | @insert z _ _ _ ih => exact union _ (single z) _ ih
  apply Set.eq_univ_of_forall
  intro P
  let part (n : ℕ) := {z : Z | Encodable.encode z < n ∧ z ∈ P}
  have a (n : ℕ) : part n ∈ A :=
    fin _ ((Set.finite_Iio n).preimage Encodable.encode_injective.injOn |>.subset (fun _ h => h.1))
  let c : OmegaCompletePartialOrder.Chain (Answer A) :=
    { toFun n := ⟨part n, a n⟩
      monotone' := fun _ _ h _ ⟨m, k⟩ => ⟨lt_of_lt_of_le m h, k⟩ }
  have eq : (⋃ n, (c n).val) = P := by
    ext z
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_, _, k⟩ => k, fun k => ⟨_, Nat.lt_succ_self _, k⟩⟩
  exact eq ▸ ChainClosed.union_mem c

theorem enumerable_not_chainClosed : ¬ ChainClosed (enumerable Nat.Partrec.Code) := by
  intro h
  have eq := all_of_chainClosed (A := enumerable Nat.Partrec.Code) enumerable_singleton
    (fun _ a _ b => enumerable_union a b)
  obtain ⟨_, _, k⟩ := enumerable_not_complemented
  rw [eq] at k
  exact k (Set.mem_univ _)

end Silmaril.SSA.AssertionSigma.Proofs
