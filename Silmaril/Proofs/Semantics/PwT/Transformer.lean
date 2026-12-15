module

public import Silmaril.Semantics.PwT.Defs
public import Silmaril.Semantics.PwT.Formula.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics.PwT

theorem lt_fresh (es : List Event) (e : Event) (he : e ∈ es) : e < Event.fresh es := by
  have bound : e ≤ es.foldr max 0 := by
    induction es with
    | nil => simp at he
    | cons a es ih =>
      rcases List.mem_cons.mp he with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
  unfold Event.fresh
  rw [Nat.add_comm]
  exact Nat.lt_succ_of_le bound

/-! ## Predicate transformers -/

variable {T U : Transformer}

theorem pt_respects (h : IsPT T) {p q : Formula} (eqv : p.Equiv q) :
    (T p).Equiv (T q) :=
  fun w => ⟨h.mono (fun a => (eqv a).mp) w, h.mono (fun a => (eqv a).mpr) w⟩

/-- It suffices to agree with one lawful transformer per valuation,
uniformly in the postcondition. -/
theorem pt_local (h : ∀ w, ∃ S : Transformer, IsPT S ∧ ∀ p, (T p).Holds w ↔ (S p).Holds w) :
    IsPT T := by
  constructor
  · intro p q w
    obtain ⟨S, hs, eqv⟩ := h w
    rw [holds_disj, eqv, eqv, eqv, hs.disj p q w, holds_disj]
  · intro p q w
    obtain ⟨S, hs, eqv⟩ := h w
    rw [holds_conj, eqv, eqv, eqv, hs.conj p q w, holds_conj]
  · intro p q hp w
    obtain ⟨S, hs, eqv⟩ := h w
    rw [eqv, eqv]
    exact hs.mono hp w

theorem pt_ext (h : IsPT T) (eqv : ∀ p, (T p).Equiv (U p)) : IsPT U :=
  pt_local (fun w => ⟨T, h, fun p => (eqv p w).symm⟩)

theorem pt_equiv (eqv : ∀ p, (T p).Equiv (U p)) : IsPT T ↔ IsPT U :=
  ⟨fun h => pt_ext h eqv, fun h => pt_ext h (fun p w => (eqv p w).symm)⟩

theorem pt_id : IsPT id :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun h => h⟩

theorem pt_const (a : Formula) : IsPT (fun _ => a) := by
  constructor <;> simp [Formula.Equiv, Formula.Entails]

theorem pt_comp (h : IsPT T) (k : IsPT U) : IsPT (T ∘ U) :=
  ⟨fun p q w => (pt_respects h (k.disj p q) w).trans (h.disj _ _ w),
   fun p q w => (pt_respects h (k.conj p q) w).trans (h.conj _ _ w),
   fun hp => h.mono (k.mono hp)⟩

theorem pt_update (f : World → World) (h : ∀ w p, (T p).eval w = p.eval (f w)) :
    IsPT T := by
  have hw (w : World) (p : Formula) : (T p).Holds w ↔ p.Holds (f w) := by
    simp [Formula.Holds, h]
  constructor
  · intro p q w; simp [hw]
  · intro p q w; simp [hw]
  · intro p q hp w; rw [hw, hw]; exact hp (f w)

theorem pt_substReg (r : Reg) (m : Expr) : IsPT (Formula.substReg r m) :=
  pt_update _ (fun w p => eval_substReg w p r m)

theorem pt_substLoc (x : Loc) (m : Expr) : IsPT (Formula.substLoc x m) :=
  pt_update _ (fun w p => eval_substLoc w p x m)

theorem pt_substERegVal (e : Event) (v : Value) : IsPT (Formula.substERegVal e v) :=
  pt_update _ (fun w p => eval_substERegVal w p e v)

theorem pt_substQ (x : Loc) (b : Formula) : IsPT (fun p => p.substQ x b) :=
  pt_update _ (fun w p => eval_substQ w p b x)

theorem pt_write (x : Loc) (m : Expr) (b : Formula) : IsPT (writePT x m b) :=
  pt_comp (pt_substQ x b) (pt_substLoc x m)

theorem pt_choose (g : Formula) (h : IsPT T) (k : IsPT U) : IsPT (choose g T U) := by
  apply pt_local
  intro w
  by_cases hg : g.Holds w
  · exact ⟨T, h, by simp [choose, hg]⟩
  · exact ⟨U, k, by simp [choose, hg]⟩

theorem pt_conj_left (g : Formula) (h : IsPT T) : IsPT (fun p => g.conj (T p)) :=
  pt_ext (pt_choose g h (pt_const .ff)) (by simp [choose, Formula.Equiv])

theorem pt_conj_right (g : Formula) (h : IsPT T) : IsPT (fun p => (T p).conj g) :=
  pt_ext (pt_conj_left g h) (by simp [Formula.Equiv, and_comm])

theorem pt_disj (g : Formula) (h : IsPT T) : IsPT (fun p => g.disj (T p)) := by
  apply pt_ext (pt_choose g (pt_const .tt) h)
  intro p w
  by_cases hg : g.Holds w <;> simp [choose, hg]

theorem pt_impl (g : Formula) (h : IsPT T) : IsPT (fun p => g.impl (T p)) :=
  pt_disj g.neg h

theorem pt_split (g : Formula) (h : IsPT (fun p => g.impl (T p)))
    (k : IsPT (fun p => g.neg.impl (T p))) : IsPT T := by
  apply pt_ext (pt_choose g h k)
  intro p w
  by_cases hg : g.Holds w <;> simp [choose, hg]

theorem pt_taut_impl_impl (h : IsPT T) (a b c : Formula) (ha : (T a).Tautology) :
    (T ((a.impl b).impl c)).Equiv (T (b.impl c)) := by
  have eqv : (a.impl b).neg.Equiv (a.conj b.neg) := by
    intro w
    simp only [holds_neg, holds_impl, holds_conj]
    grind
  intro w
  change (T ((a.impl b).neg.disj c)).Holds w ↔ (T (b.neg.disj c)).Holds w
  rw [h.disj _ _ w, h.disj _ _ w, holds_disj, holds_disj, pt_respects h eqv w,
    h.conj _ _ w, holds_conj]
  simp [ha w]

theorem pt_conj_impl (a b : Formula) (h : IsPT T) (k : IsPT U)
    (disjoint : ¬ (a.conj b).Satisfiable) :
    IsPT (fun p => (a.impl (T p)).conj (b.impl (U p))) := by
  apply pt_ext (pt_choose a h (pt_impl b k))
  intro p w
  by_cases ha : a.Holds w
  · have hb : ¬ b.Holds w := fun hb => disjoint ⟨w, (holds_conj w a b).mpr ⟨ha, hb⟩⟩
    simp [choose, ha, hb]
  · simp [choose, ha]

@[local simp] theorem holds_guarded {α : Type} (xs : List α) (g : α → Formula)
    (S : α → Transformer) (p : Formula) (w : World) :
    (guarded xs g S p).Holds w ↔ ∀ i ∈ xs, (g i).Holds w → (S i p).Holds w := by
  simp [guarded]

theorem pt_guarded {α : Type} (xs : List α) (g : α → Formula) (S : α → Transformer)
    (ex : Exclusive xs g) (hs : ∀ i ∈ xs, IsPT (S i)) : IsPT (guarded xs g S) := by
  apply pt_local
  intro w
  by_cases act : ∃ i ∈ xs, (g i).Holds w
  · obtain ⟨i, hi, gi⟩ := act
    refine ⟨S i, hs i hi, fun p => ?_⟩
    rw [holds_guarded]
    refine ⟨fun h => h i hi gi, fun h j hj gj => ?_⟩
    have eq := ex j hj i hi ⟨w, (holds_conj w _ _).mpr ⟨gj, gi⟩⟩
    exact eq.symm ▸ h
  · refine ⟨fun _ => .tt, pt_const .tt, fun p => ?_⟩
    simp only [holds_guarded, holds_tt, iff_true]
    exact fun i hi gi => (act ⟨i, hi, gi⟩).elim

/-! ## Dependency indices and sequencing -/

theorem family_agree {E : EventSet} {S : Family} (h : IsFamily E S) (C D : EventSet)
    (agree : ∀ e, E e → (C e ↔ D e)) (p : Formula) : (S C p).Equiv (S D p) :=
  fun w => ⟨h.mono C D (fun e c a => (agree e a).mp c) p w,
    h.mono D C (fun e d a => (agree e a).mpr d) p w⟩

theorem family_seq {E F : EventSet} {S V : Family} (h : IsFamily E S) (k : IsFamily F V) :
    IsFamily (fun e => E e ∨ F e) (seqFamily S V) := by
  refine ⟨fun D => pt_comp (h.pt D) (k.pt D), ?_⟩
  intro C D le p w hp
  have left := h.mono C D (fun e c a => le e c (.inl a)) (V C p) w hp
  have right := k.mono C D (fun e c b => le e c (.inr b)) p
  exact (h.pt D).mono right w left

/-- Associativity of S5. This concerns termination only. -/
theorem seqTerm_assoc {E F : EventSet} {S V : Family} (h : IsFamily E S) (k : IsFamily F V)
    (a b c : Formula) :
    (seqTerm (fun e => E e ∨ F e) (seqFamily S V) (seqTerm E S a b) c).Equiv
      (seqTerm E S a (seqTerm F V b c)) := by
  let G := fun e => E e ∨ F e
  have hs := family_agree h G E (fun e he => by simp [G, he]) (V G c)
  have hv := family_agree k G F (fun e he => by simp [G, he]) c
  intro w
  change ((a.conj (S E b)).conj (S G (V G c))).Holds w ↔
    (a.conj (S E (b.conj (V F c)))).Holds w
  simp only [holds_conj, hs w, pt_respects (h.pt E) hv w, (h.pt E).conj b (V F c) w,
    and_assoc]

/-- Adding predecessor edges can only weaken S3. No claim about well-formed
orders or closure of the whole denotation is needed here. -/
theorem seqPre_mono (left right : List Event) (label : Event → Action)
    (dep larger : Event → Event → Prop) (k₁ k₂ : Event → Formula) (S : Family) (e : Event)
    (h : IsFamily (· ∈ left) S) (le : ∀ d ∈ left, dep d e → larger d e) :
    (seqPre left right label dep k₁ k₂ S e).Entails
      (seqPre left right label larger k₁ k₂ S e) := by
  intro w
  unfold seqPre
  by_cases hr : e ∈ right
  · by_cases rd : (label e).isRead = true
    · simp [hr, rd]
    · simp only [hr, rd, ↓reduceIte, holds_disj]
      exact Or.imp_right (h.mono _ _ (fun d hd hl => le d hl hd) _ w)
  · simp [hr]

/-! ## Reads -/

theorem pt_readCase (r : Reg) (x : Loc) (e : Event) (v : Value) (dep : Bool) :
    IsPT (readCase r x e v dep) :=
  pt_impl _ (pt_substReg r (.ereg e))

theorem readCase_mono (r : Reg) (x : Loc) (e : Event) (v : Value) (p : Formula) :
    (readCase r x e v false p).Entails (readCase r x e v true p) := by
  intro w
  simp [readCase]
  grind

/-- R4 at a valuation, without partitioning the event list. -/
theorem holds_readPT (es : List Event) (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (D : EventSet) [DecidablePred D] (s : Reg) (p : Formula) (w : World) :
    (readPT es r x v g D s p).Holds w ↔
      (∀ e ∈ es, (g e).Holds w → (readCase r x e (v e) (decide (D e)) p).Holds w) ∧
      ((∀ e ∈ es, ¬ (g e).Holds w) → (p.substReg r (.reg s)).Holds w) := by
  simp [readPT]
  constructor
  · intro ⟨yes, no, absent⟩
    refine ⟨fun e he hg => ?_, absent⟩
    by_cases hd : D e
    · simpa [hd] using yes e he hd hg
    · simpa [hd] using no e he hd hg
  · intro ⟨cases, absent⟩
    refine ⟨?_, ?_, absent⟩ <;> intro e he hd hg <;> simpa [hd] using cases e he hg

/-- R1 suffices for X1–X3 at a fixed fallback. No exhaustiveness or
no-duplicates premise is needed. -/
theorem pt_read (es : List Event) (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (D : EventSet) [DecidablePred D] (s : Reg) (ex : Exclusive es g) :
    IsPT (readPT es r x v g D s) := by
  let S := fun e => readCase r x e (v e) (decide (D e))
  have hs := pt_guarded es g S ex (fun e _ => pt_readCase r x e (v e) (decide (D e)))
  apply pt_ext (pt_choose (Formula.disjList (es.map g)) hs (pt_substReg r (.reg s)))
  intro p w
  simp [choose, holds_readPT, S]
  grind

/-- The dependency-index law for R4 holds even without R1. -/
theorem readPT_mono (es : List Event) (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (C D : EventSet) [DecidablePred C] [DecidablePred D]
    (s : Reg) (le : ∀ e ∈ es, C e → D e) (p : Formula) :
    (readPT es r x v g C s p).Entails (readPT es r x v g D s p) := by
  intro w
  rw [holds_readPT, holds_readPT]
  intro ⟨h, fallback⟩
  refine ⟨fun e he hg => ?_, fallback⟩
  have hp := h e he hg
  by_cases hc : C e
  · simpa [hc, le e he hc] using hp
  · by_cases hd : D e
    · simpa [hd] using readCase_mono r x e (v e) p w (by simpa [hc] using hp)
    · simpa [hc, hd] using hp

/-- Any family satisfying R4 for even one fixed fallback obeys Definition 4.3
under R1. This says nothing about the remaining fields of `wf`. -/
theorem family_read {S : Family} (es : List Event) (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (s : Reg) (ex : Exclusive es g)
    (r4 : ∀ D [DecidablePred D] p, (S D p).Equiv (readPT es r x v g D s p)) :
    IsFamily (· ∈ es) S := by
  classical
  constructor
  · intro D
    exact (pt_equiv (r4 D)).mpr (pt_read es r x v g D s ex)
  · intro C D le p w hp
    have hm := readPT_mono es r x v g C D s (fun e he hc => le e hc he) p w
    exact (r4 D p w).mpr (hm ((r4 C p w).mp hp))

/-- The artifact's universal fallback prevents an empty READ. Distinct
ordinary registers can have different values in the same world. -/
theorem readPT_empty_impossible (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (D : EventSet) [DecidablePred D] (S : Transformer) :
    ¬ (∀ s p, (S p).Equiv (readPT [] r x v g D s p)) := by
  intro h
  let w : World := ⟨fun _ => 0, fun a => a.val, fun _ => 0, fun _ => true⟩
  let p := Formula.eqEE (.reg r) (.val 1)
  have clash := (h ⟨1, by decide⟩ p w).symm.trans (h ⟨2, by decide⟩ p w)
  simp [holds_readPT] at clash
  simp [Formula.Holds, p, Formula.eval, Expr.eval, World.setReg, w] at clash

/-- If the guards cover all worlds then the R4 formula is independent
of the fallback register, including when guards overlap. -/
theorem readPT_fallback (es : List Event) (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (D : EventSet) [DecidablePred D] (s t : Reg)
    (cover : (Formula.disjList (es.map g)).Tautology) (p : Formula) :
    (readPT es r x v g D s p).Equiv (readPT es r x v g D t p) := by
  intro w
  have someGuard := cover w
  rw [holds_disjList] at someGuard
  obtain ⟨b, hb, hg⟩ := someGuard
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
  have active : ¬ (∀ i ∈ es, ¬ (g i).Holds w) := fun h => h e he hg
  simp only [holds_readPT, active, false_implies, and_true]

end Silmaril.Proofs.Semantics.PwT
