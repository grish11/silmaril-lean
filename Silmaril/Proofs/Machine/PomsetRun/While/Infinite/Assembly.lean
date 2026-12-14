module

public import Silmaril.Machine.PomsetRun.While.Infinite.Defs
public import Silmaril.Machine.PomsetRun.While.Thms
import Mathlib.Basic.Finite.Sum

/-! # Assembling an infinite schedule from compatible finite runs -/

public section

namespace Silmaril.Machine.PomsetRun.While.Infinite.Proofs

open Semantics Semantics.Pomset.While

universe u v w x y

variable {S : Type u} {A : Type v} {L : Type w} {O : Type x} {M : Model S A L O}

private theorem positions {len : ℕ → ℕ} (hp : ∀ n, 0 < len n) :
    Function.Bijective (fun p : Σ n, Fin (len n) => offset len p.1 + p.2.val) := by
  have mono : StrictMono (offset len) := strictMono_nat_of_lt_succ fun n => by
    rw [offset]; exact Nat.lt_add_of_pos_right (hp n)
  constructor
  · rintro ⟨n, i⟩ ⟨m, j⟩ he
    change offset len n + i.val = offset len m + j.val at he
    rcases lt_trichotomy n m with h | rfl | h
    · have hm := mono.monotone (Nat.succ_le_of_lt h)
      rw [offset] at hm
      omega
    · have : i = j := Fin.ext (Nat.add_left_cancel he)
      subst j; rfl
    · have hn := mono.monotone (Nat.succ_le_of_lt h)
      rw [offset] at hn
      omega
  · intro k
    induction k with
    | zero => exact ⟨⟨0, ⟨0, hp 0⟩⟩, rfl⟩
    | succ k ih =>
      obtain ⟨⟨n, i⟩, rfl⟩ := ih
      by_cases h : i.val + 1 < len n
      · exact ⟨⟨n, ⟨i.val + 1, h⟩⟩, rfl⟩
      · refine ⟨⟨n + 1, ⟨0, hp _⟩⟩, ?_⟩
        change offset len (n + 1) = offset len n + i.val + 1
        rw [offset]; omega

private theorem states {as : List A} {s t : S} (h : M.lts.MTr s as t) :
    ∃ p : ℕ → S, p 0 = s ∧ p as.length = t ∧
      ∀ i : Fin as.length, M.lts.Tr (p i.val) (as.get i) (p (i.val + 1)) := by
  induction h with
  | refl => exact ⟨fun _ => _, rfl, rfl, fun i => Fin.elim0 i⟩
  | @stepL s a m as t hs _ ih =>
    obtain ⟨p, h₀, ht, hstep⟩ := ih
    let q : ℕ → S := fun n => Nat.casesOn n s p
    refine ⟨q, rfl, ht, ?_⟩
    rintro ⟨_ | i, hi⟩
    · change M.lts.Tr s a (p 0)
      rw [h₀]; exact hs
    · exact hstep ⟨i, Nat.lt_of_succ_lt_succ hi⟩

private theorem schedule {P : Pomset.{y} L} {as : List A} (h : P.IsLinearization (as.map M.label)) :
    ∃ e : Fin as.length ≃ P.E, (∀ i, P.label (e i) = M.label (as.get i)) ∧
      ∀ i j, P.lt (e i) (e j) → i < j := by
  obtain ⟨e, hl, ho⟩ := h
  let f := finCongr (List.length_map (f := M.label) (as := as)).symm
  exact ⟨f.trans e, fun i => by simpa [f] using hl (f i), fun i j hij => ho (f i) (f j) hij⟩

/-- Sufficient condition with variable-length blocks. The constructed path visits
every given boundary and uses exactly the given action words in order. -/
theorem omegaRun_of_runs {P : ℕ → Pomset.{y} L} {ws : ℕ → List A} {s : ℕ → S}
    (h : ∀ n, Runs M (P n) (s n) (ws n) (s (n + 1))) (hp : ∀ n, 0 < (ws n).length) :
    ∃ (e : ℕ ≃ (Pomset.omegaSeq P).E) (a : ℕ → A) (path : ℕ → S),
      OmegaRun M (Pomset.omegaSeq P) e a path ∧
      (∀ n, path (offset (fun k => (ws k).length) n) = s n) ∧
      ∀ n (i : Fin (ws n).length), a (offset (fun k => (ws k).length) n + i.val) = (ws n).get i := by
  classical
  choose f hl ho using fun n => schedule (h n).1
  choose q h₀ ht hs using fun n => states (h n).2
  let len := fun n => (ws n).length
  let pos : (Σ n, Fin (len n)) ≃ ℕ := Equiv.ofBijective _ (positions hp)
  let occ : (Σ n, Fin (len n)) ≃ (Pomset.omegaSeq P).E :=
    (Equiv.sigmaCongrRight f).trans
      (Equiv.subtypeUnivEquiv (fun _ m _ => (h m).1.finite)).symm
  let e := pos.symm.trans occ
  let a := fun k => (ws (pos.symm k).1).get (pos.symm k).2
  let path := fun k => q (pos.symm k).1 (pos.symm k).2.val
  have atPos (n) (i : Fin (len n)) : pos.symm (offset len n + i.val) = ⟨n, i⟩ :=
    pos.symm_apply_apply ⟨n, i⟩
  have ha (n) (i : Fin (len n)) : a (offset len n + i.val) = (ws n).get i := by
    unfold a; rw [atPos]
  have hq (n) (i : Fin (len n)) : path (offset len n + i.val) = q n i.val := by
    unfold path; rw [atPos]
  have hb (n) : path (offset len n) = s n := (hq n ⟨0, hp n⟩).trans (h₀ n)
  refine ⟨e, a, path, ⟨?_, ?_, ?_⟩, hb, ha⟩
  · intro k l hkl
    obtain ⟨⟨n, i⟩, rfl⟩ := pos.surjective k
    obtain ⟨⟨m, j⟩, rfl⟩ := pos.surjective l
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply] at hkl
    change offset len n + i.val < offset len m + j.val
    change Pomset.omegaLt P ⟨n, f n i⟩ ⟨m, f m j⟩ at hkl
    rcases hkl with hlt | ⟨rfl, hij⟩
    · have mono : Monotone (offset len) := monotone_nat_of_le_succ fun k => Nat.le_add_right _ _
      have hm := mono (Nat.succ_le_of_lt hlt)
      rw [offset] at hm
      omega
    · exact Nat.add_lt_add_left (ho n i j hij) _
  · intro k
    obtain ⟨⟨n, i⟩, rfl⟩ := pos.surjective k
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    change (P n).label (f n i) = M.label (a (offset len n + i.val))
    rw [ha]; exact hl n i
  · intro k
    obtain ⟨⟨n, i⟩, rfl⟩ := pos.surjective k
    change M.lts.Tr (path (offset len n + i.val)) (a (offset len n + i.val))
      (path (offset len n + i.val + 1))
    rw [hq, ha, Nat.add_assoc]
    by_cases hi : i.val + 1 < len n
    · rw [hq n ⟨i.val + 1, hi⟩]
      exact hs n i
    · have he : i.val + 1 = len n := by omega
      rw [he, ← offset, hb, ← ht n]
      simpa only [he] using hs n i

/-- Each round chooses a true test and body. Endpoints must agree across
rounds, and progress counts actions, regardless of their emitted output. -/
theorem runsForever_loop {g : Bool → Language.{y} L} {C : Language.{y} L}
    {ws : ℕ → List A} {s : ℕ → S}
    (h : ∀ n, ∃ P ∈ seq (g true) C, Runs M P (s n) (ws n) (s (n + 1)))
    (hp : ∀ n, 0 < (ws n).length) :
    ∃ (a : ℕ → A) (path : ℕ → S), RunsForever M (loop g C) a path ∧
      (∀ n, path (offset (fun k => (ws k).length) n) = s n) ∧
      ∀ n (i : Fin (ws n).length), a (offset (fun k => (ws k).length) n + i.val) = (ws n).get i := by
  choose P hP hr using h
  choose B hB K hK he using hP
  obtain ⟨e, a, path, run, hb, ha⟩ := omegaRun_of_runs hr hp
  have hm : Pomset.omegaSeq P ∈ unrollOmega g C :=
    ⟨B, K, hB, hK, congrArg Pomset.omegaSeq (funext he)⟩
  exact ⟨a, path, ⟨_, .inr hm, e, run⟩, hb, ha⟩

/-- An infinite left schedule survives sequencing with any inhabited language.
No right occurrence is scheduled. -/
theorem runsForever_seq_left {C D : Language.{y} L} {a : ℕ → A} {path : ℕ → S}
    (h : RunsForever M C a path) (hd : D.Nonempty) :
    RunsForever M (seq C D) a path := by
  obtain ⟨P, hP, e, r⟩ := h
  obtain ⟨Q, hQ⟩ := hd
  have hi : ¬ Finite P.E := by
    intro hf
    exact @not_finite ℕ _ (Finite.of_injective e e.injective)
  exact ⟨_, ⟨P, hP, Q, hQ, rfl⟩, _, r.of_refinement (Pomset.seqOfInfinite P Q hi).toRefinement⟩

/-- Partition the time indices between the two occurrence sets. Either side
can be finite. Enablement is tested on the shared path. -/
theorem runsForever_par_iff {C D : Language.{y} L} {a : ℕ → A} {path : ℕ → S} :
    RunsForever M (par C D) a path ↔
      (∃ P ∈ C, ∃ Q ∈ D, ∃ f : P.E ⊕ Q.E ≃ ℕ,
        (∀ i j, P.lt i j → f (.inl i) < f (.inl j)) ∧
        (∀ i j, Q.lt i j → f (.inr i) < f (.inr j)) ∧
        (∀ i, P.label i = M.label (a (f (.inl i)))) ∧
        (∀ i, Q.label i = M.label (a (f (.inr i))))) ∧
      ∀ k, M.lts.Tr (path k) (a k) (path (k + 1)) := by
  constructor
  · rintro ⟨_, ⟨P, hP, Q, hQ, rfl⟩, e, r⟩
    have ho (i j : (P.par Q).E) (hij : (P.par Q).lt i j) : e.symm i < e.symm j :=
      r.ordered _ _ (by simpa using hij)
    have hl (i : (P.par Q).E) : (P.par Q).label i = M.label (a (e.symm i)) := by
      simpa using r.labels (e.symm i)
    exact ⟨⟨P, hP, Q, hQ, e.symm, fun i j => ho (.inl i) (.inl j),
      fun i j => ho (.inr i) (.inr j), fun i => hl (.inl i), fun i => hl (.inr i)⟩, r.steps⟩
  · rintro ⟨⟨P, hP, Q, hQ, f, hp, hq, lp, lq⟩, hs⟩
    have ho (i j : P.E ⊕ Q.E) : (P.par Q).lt i j → f i < f j := by
      cases i <;> cases j
      · exact hp _ _
      · exact False.elim
      · exact False.elim
      · exact hq _ _
    have hl (i : P.E ⊕ Q.E) : (P.par Q).label i = M.label (a (f i)) := by
      cases i with
      | inl i => exact lp i
      | inr i => exact lq i
    refine ⟨_, ⟨P, hP, Q, hQ, rfl⟩, f.symm, ?_, ?_, hs⟩
    · intro i j hij
      simpa using ho (f.symm i) (f.symm j) hij
    · intro i
      exact (hl (f.symm i)).trans (congrArg (fun k => M.label (a k)) (f.apply_symm_apply i))

/-- Only when bounded unrollings have finite carriers can we exclude them
by cardinality. Finiteness of every test and body choice suffices. -/
theorem runsForever_loop_iff {g : Bool → Language.{y} L} {C : Language.{y} L}
    {a : ℕ → A} {path : ℕ → S} (hg : ∀ t P, P ∈ g t → Finite P.E)
    (hc : ∀ P ∈ C, Finite P.E) :
    RunsForever M (loop g C) a path ↔ RunsForever M (unrollOmega g C) a path := by
  have finiteSeq (P Q : Pomset.{y} L) (hp : Finite P.E) (hq : Finite Q.E) :
      Finite (P.seq Q).E := by
    apply (Pomset.finite_iff_of_iso (Pomset.seqOfFinite P Q hp)).mpr
    change Finite (P.E ⊕ Q.E)
    infer_instance
  have hf (n) : ∀ P ∈ unroll g C n, Finite P.E := by
    induction n with
    | zero => exact hg false
    | succ n ih =>
      rintro _ ⟨B, hb, _, ⟨K, hk, R, hr, rfl⟩, rfl⟩
      exact finiteSeq _ _ (hg true _ hb) (finiteSeq _ _ (hc _ hk) (ih _ hr))
  constructor
  · rintro ⟨P, h | h, e, r⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
      have := hf n P hn
      exact (@not_finite ℕ _ (Finite.of_injective e e.injective)).elim
    · exact ⟨P, h, e, r⟩
  · rintro ⟨P, h, e, r⟩
    exact ⟨P, .inr h, e, r⟩

end Silmaril.Machine.PomsetRun.While.Infinite.Proofs
