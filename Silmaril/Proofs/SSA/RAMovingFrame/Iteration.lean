module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Moving
import Silmaril.Proofs.SSA.RAMovingFrame.Nominal
import Silmaril.Proofs.SSA.RAMovingFrame.Order

/-!
Use Neel Krishnaswami's decomposition of an interleaving into rounds
(`Par.AlongIter`). Back edges here relate two possibly different stores.
-/

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V X Y : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X] [Nominal A Y]

local notation "W" => WStore A V
local notation "T" => Tree (ActSig.R (raSig A V))
local notation "Body" => X → T (Y ⊕ X)

private structure Rules (F : W → Prop) (s : Finset A) (I : X → W → Prop) (b b' : Body) : Prop where
  left : FunSupports (↑s : Set A) b
  right : FunSupports (↑s : Set A) b'
  safe : ∀ x h, I x h → ¬ (raW A V).Faults (b x) h
  safe' : ∀ x h, I x h → ¬ (raW A V).Faults (b' x) h
  back : ∀ x h B z l, I x h → (raW A V).Exits (b x) h B (Sum.inr z) l → I z l
  body : ∀ x h, I x h → NamedReplay F (s ∪ supp x) (b x) (b' x) h

private structure Linked (F : W → Prop) (s : Finset A) (I : X → W → Prop)
    (E : Env A W) [MulAction (FinPerm A) E.Q] (D : Finset A) (x : X) (h k : W) (q : E.Q) : Prop where
  frames : ∀ q, F (E.frame q)
  inv : I x h
  bound : s ∪ supp x ⊆ D
  part : supp h ⊆ D
  env : E.Named D
  state : Supports (↑D : Set A) q
  fit : E.Fits h q
  track : ∃ C, Tracks C h.val k.val ∧ ∀ q, Visible C (E.frame q).val

variable {F : WStore A V → Prop} {s D B N : Finset A} {I : X → WStore A V → Prop}
  {b b' : X → Tree (raSig A V).R (Y ⊕ X)}
  {E : Env A (WStore A V)} [MulAction (FinPerm A) E.Q] {h k l m : WStore A V} {x z : X} {y : Y} {q q' : E.Q}

private theorem Linked.code (p : Linked F s I E D x h k q) : s ⊆ D :=
  Finset.subset_union_left.trans p.bound

private theorem Linked.known (p : Linked F s I E D x h k q) (r : Rules F s I b b') :
    AKnown E D (b x) h q :=
  ⟨p.env, (r.left.apply x).mono (Finset.coe_subset.mpr p.bound), p.part, p.state⟩

private theorem Linked.round (p : Linked F s I E D x h k q) (r : Rules F s I b b') :
    FrameReplay E D q (b x) h (b' x) k := by
  obtain ⟨C, tr, vis⟩ := p.track
  exact frame_trans (r.body x h p.inv E p.frames D q p.bound p.part p.env p.state p.fit)
    (frame_tracks vis tr (r.safe' x h p.inv))

private theorem Linked.advance (p : Linked F s I E D x h k q) (r : Rules F s I b b')
    (e : (raW A V).AExits E D (b x) h q B N (Sum.inr z) l q')
    (tr : ∃ C, Tracks C l.val m.val ∧ ∀ q, Visible C (E.frame q).val) :
    Linked F s I E (D ∪ B ∪ N) z l m q' := by
  have fin := e.known raW_noInvent WStore.w1 (p.known r)
  exact ⟨p.frames, r.back _ _ _ _ _ p.inv (project_exit e (r.safe _ _ p.inv)),
    Finset.union_subset (grown p.code) (supp_subset_of_supports_ret_inr fin.tree),
    fin.part, fin.env, fin.state, e.fits p.fit, tr⟩

private theorem Linked.next (p : Linked F s I E D x h k q) (r : Rules F s I b b')
    (e : (raW A V).AExits E D (b x) h q B N (Sum.inr z) l q') :
    ∃ m, (raW A V).AExits E D (b' x) k q B N (Sum.inr z) m q' ∧ Linked F s I E (D ∪ B ∪ N) z l m q' := by
  obtain ⟨C, m, run, tr, vis⟩ := (p.round r).exits e
  exact ⟨m, run, p.advance r e ⟨C, tr, vis⟩⟩

private theorem Linked.still (p : Linked F s I E D x h k q) : Linked F s I E.still D x h k q :=
  ⟨p.frames, p.inv, p.bound, p.part, p.env.still, p.state, p.fit, p.track⟩

private theorem Linked.flag (p : Linked F s I E D x h k q) : Linked F s I E.flag D x h k (E.withFlag q false) := by
  obtain ⟨C, tr, vis⟩ := p.track
  exact ⟨fun a => p.frames a.1, p.inv, p.bound, p.part, p.env.flag, (Env.supports_flag _).mpr p.state,
    p.fit, C, tr, fun a => vis a.1⟩

private theorem exits (r : Rules F s I b b') {t : T (Y ⊕ X)} (ex : (raW A V).ARExits b E D t h q B N y l q')
    (eq : t = b x) (p : Linked F s I E D x h k q) :
    ∃ C m, (raW A V).AExits E D (Tree.dagger b' x) k q B N y m q' ∧ Tracks C l.val m.val ∧
      ∀ q, Visible C (E.frame q).val := by
  induction ex generalizing x k with
  | done e =>
    rw [eq] at e
    obtain ⟨C, m, d, tr, vis⟩ := (p.round r).exits e
    refine ⟨C, m, ?_, tr, vis⟩
    rw [Tree.dagger_fix]
    exact (d.bind_ret r.right.resume p.code).exits rfl
  | next e _ ih =>
    rw [eq] at e
    obtain ⟨m, d, p'⟩ := p.next r e
    obtain ⟨C, n, u, tr, vis⟩ := ih rfl p'
    refine ⟨C, n, ?_, tr, vis⟩
    rw [Tree.dagger_fix]
    exact d.bind r.right.resume p.code u

private theorem covers (r : Rules F s I b b') {t : T (Y ⊕ X)} {d : T Y}
    (run : (raW A V).ARRuns b E D t h q B N d l q')
    (eq : t = b x) (p : Linked F s I E D x h k q) : (raW A V).ACovers E D (Tree.dagger b' x) k q q' := by
  induction run generalizing x k with
  | here u =>
    rw [eq] at u
    rw [Tree.dagger_fix]
    exact bindCovers r.right.resume p.code ((p.round r).covers u.covers)
  | next e _ ih =>
    rw [eq] at e
    obtain ⟨_, d, p'⟩ := p.next r e
    exact (d.dagger_next r.right p.code).covers_of (ih rfl p')

private theorem loopDiv (r : Rules F s I b b') (p : Linked F s I E D x h k q)
    (dv : (raW A V).ADiv E D (Tree.dagger b x) h q) : (raW A V).ADiv E D (Tree.dagger b' x) k q := by
  have hl := dv.rounds raW_noInvent WStore.w1 r.left p.bound p.part p.env p.state
  apply ALoopDiv.div r.right p.code
  refine ⟨fun D x k q => ∃ h, Linked F s I E.still D x h k q ∧
    (raW A V).ALoopDiv b E.still D x h q, ⟨h, p.still, hl⟩, ?_⟩
  rintro D x k q ⟨h, p, hl⟩
  rcases hl.unfold with dv | ⟨B, N, z, l, q', e, tail⟩
  · have atStart : (raW A V).ADivAt E.still D (b x) h q q :=
      (ARuns.refl ..).divAt (by simpa using dv)
    exact .inl (aDiv_still_iff.mpr ((p.round r).divAt atStart).of_still.1)
  obtain ⟨m, d, t⟩ := p.next r e
  exact .inr ⟨B, N, z, m, q', d, l, t, tail⟩

private theorem divAt (r : Rules F s I b b') {t : T (Y ⊕ X)} {d : T Y}
    (run : (raW A V).ARRuns b E D t h q B N d l q') (dv : (raW A V).ADiv E (D ∪ B ∪ N) d l q')
    (eq : t = b x) (p : Linked F s I E D x h k q) : (raW A V).ADivAt E D (Tree.dagger b' x) k q q' := by
  induction run generalizing x k with
  | here u =>
    rw [eq] at u
    have known := u.known raW_noInvent WStore.w1 (p.known r)
    rcases dv.of_bind raW_noInvent WStore.w1 known with dv | ⟨B', z, l, ex, dv⟩
    · rw [Tree.dagger_fix]
      exact bindDivAt r.right.resume p.code ((p.round r).divAt (u.divAt dv))
    cases z with
    | inl y => exact (ADiv.not_ret dv).elim
    | inr z =>
      have exit := (u.trans ex.of_still.runs).exits rfl
      obtain ⟨_, d, p'⟩ := p.next r exit
      apply (d.dagger_next r.right p.code).divAt
      apply loopDiv r p'
      simpa [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using dv
  | next e _ ih =>
    rw [eq] at e
    obtain ⟨_, d, p'⟩ := p.next r e
    apply (d.dagger_next r.right p.code).divAt_of
    apply ih _ rfl p'
    simpa [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using dv

private def Paired (F : W → Prop) (s : Finset A) (I : X → W → Prop)
    (E : Env A W) [MulAction (FinPerm A) E.Q] (u v : Finset A × X × W × E.Q) : Prop :=
  ∃ k, v = (u.1, u.2.1, k, u.2.2.2) ∧ Linked F s I E u.1 u.2.1 u.2.2.1 k u.2.2.2

private theorem sim (r : Rules F s I b b') :
    Sys.Sim ((raW A V).rsys b E) ((raW A V).rsys b' E) (Paired F s I E) := by
  refine ⟨fun _ _ _ _ f => f.elim, ?_, fun _ _ _ f => f.elim⟩
  rintro ⟨D, x, h, q⟩ _ mark ⟨D', z, l, q'⟩ ⟨k, rfl, p⟩ ⟨B, N, e, eq⟩
  change D' = D ∪ B ∪ N at eq
  subst D'
  obtain ⟨C, m, d, tr, vis⟩ := (p.flag.round r).exits e
  have next := p.advance r (e.runs.of_flag.exits rfl) ⟨C, tr, fun a => vis (E.withFlag a false)⟩
  exact ⟨mark, (_, z, m, q'), ⟨B, N, d, rfl⟩, id, m, rfl, next⟩

private theorem infs (r : Rules F s I b b') (p : Linked F s I E D x h k q)
    (inf : (raW A V).AInfs E D (Tree.dagger b x) h q) : (raW A V).AInfs E D (Tree.dagger b' x) k q := by
  have pair : Paired F s I E (D, x, h, q) (D, x, k, q) := ⟨k, rfl, p⟩
  rcases inf.rounds raW_noInvent WStore.w1 r.left p.bound p.part p.env p.state with
    rounds | ⟨⟨D', z, l, q'⟩, run, term⟩
  · exact rsys_inf r.right ((sim r).inf pair rounds) p.code
  obtain ⟨_, reach, m, rfl, p'⟩ := (sim r).reach pair run
  apply Sys.Inf.of_reach (rsys_reach r.right reach p.code).2
  change (raW A V).AInfs E D' (Tree.dagger b' z) m q'
  rw [Tree.dagger_fix]
  rcases term with i | ⟨B, N, y, n, q'', ex, i⟩
  · exact ((p'.round r).infs i).bind_left r.right.resume p'.code
  obtain ⟨C, u, d, tr, vis⟩ := (p'.round r).exits ex
  exact (d.bind_ret r.right.resume p'.code).infs
    ((frame_tracks vis tr (raW A V).not_faults_ret).infs i)

/-- Lift visible, name-preserving replay to arbitrary RA loops. The
implementation alone must restore the invariant on ordinary back edges. -/
theorem named_dagger (hb : FunSupports (↑s : Set A) b) (hb' : FunSupports (↑s : Set A) b')
    (safe : ∀ x h, I x h → ¬ (raW A V).Faults (b x) h)
    (safe' : ∀ x h, I x h → ¬ (raW A V).Faults (b' x) h)
    (back : ∀ x h B z l, I x h → (raW A V).Exits (b x) h B (.inr z) l → I z l)
    (body : ∀ x h, I x h → NamedReplay F (s ∪ supp x) (b x) (b' x) h) (init : I x h) :
    NamedReplay F (s ∪ supp x) (Tree.dagger b x) (Tree.dagger b' x) h := by
  intro E _ frames D q bound part env state fit
  have p : Linked F s I E D x h h q := ⟨frames, init, bound, part, env, state, fit,
    _, tracks_refl (fun _ => False) h.val, fun _ => ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ => id⟩⟩
  have r : Rules F s I b b' := ⟨hb, hb', safe, safe', back, body⟩
  refine ⟨?_, ?_, ?_, infs r p⟩
  · intro B N y l q' ex
    exact exits r (ex.rounds raW_noInvent WStore.w1 hb _ (Tree.dagger_fix b x) (p.known r) p.code) rfl p
  · intro q' cov
    obtain ⟨_, _, _, _, run⟩ := aCovers_iff.mp cov
    exact covers r (run.rounds raW_noInvent WStore.w1 hb _ (Tree.dagger_fix b x) (p.known r) p.code) rfl p
  · intro q' dv
    obtain ⟨_, _, _, _, run, tail⟩ := aDivAt_iff.mp dv
    exact divAt r (run.rounds raW_noInvent WStore.w1 hb _ (Tree.dagger_fix b x) (p.known r) p.code)
      tail rfl p

end Silmaril.Proofs.SSA.RAMovingFrame
