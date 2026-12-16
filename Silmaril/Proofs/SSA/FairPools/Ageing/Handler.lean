module

public import Silmaril.SSA.FairPools.Ageing.Defs
import Silmaril.Proofs.SSA.FairPools.Ageing.Replay
import Silmaril.Proofs.SSA.FairPools.Ageing.Strong

/-! Backward choice of priorities and exact operational correspondence. -/

public section
universe u
namespace SSA.FairPools.Proofs
open Nom
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {s t : St A S X} {w v : W} {i j : Thr A} {B : Finset A} {ℓ : A}
  {c d : St A S X × W} {p : ℕ → St A S X × W} {a : ℕ → Thr A}
  {xs : List (Finset (Thr A) × Thr A)} {z z' : Thr A → ℤ} {x : X}

theorem unweigh (h : AgeHistory M c z xs B d z') : History M c xs B d := by
  induction h with
  | nil => exact .nil _
  | cons hr _ _ _ ih => exact .cons hr ih

/-- Work backwards from any nonnegative terminal priorities. In
particular they may all tie, permitting any last non-returning choice. -/
theorem weigh (h : History M c xs B d) (hz : ∀ i, 0 ≤ z' i) :
    ∃ z, (∀ i, 0 ≤ z i) ∧ AgeHistory M c z xs B d z' := by
  induction h with
  | nil => exact ⟨z',hz,.nil _ _⟩
  | @cons c d e i B K xs hr _ ih =>
    obtain ⟨q,hq,ht⟩ := ih
    let z j := if j = i then 0 else if j ∈ c.1.enabled then q j + 1 else q j
    have hn (j) : 0 ≤ z j := by
      have := hq j
      simp only [z]
      split <;> omega
    refine ⟨z,hn,.cons hr ⟨hr.1,fun j _ => ?_⟩ ?_ ht⟩
    · simpa only [z,ite_true] using hn j
    · intro j _
      split
      · exact hq j
      · rename_i h
        rw [show z j = if j ∈ c.1.enabled then q j+1 else q j from ite_eq_right (not_or.mp h).2]
        split <;> omega

private theorem reached (h : History M c xs B d) : AgeReaches M c B d (fun _ => 0) := by
  obtain ⟨z,hz,hr⟩ := weigh (z' := fun _ => 0) h (fun _ => le_rfl)
  exact ⟨z,xs,fun i _ => hz i,hr⟩

theorem age_selects : AgeSelects M c s w i ↔ Selects M .strong c s w i := by
  constructor
  · rintro ⟨B,z,⟨_,xs,_,h⟩,hi,_⟩
    have hr := unweigh h
    refine ⟨xs,B,hr,allowed_iff.mpr ?_⟩
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact allowed_iff.mp (hr.allowed .strong) b hb
    · obtain rfl := List.mem_singleton.mp hb
      exact hi
  · rintro ⟨xs,B,hr,ha⟩
    exact ⟨B,_,reached hr,allowed_iff.mp ha (s.enabled,i) (by simp),fun _ _ => le_rfl⟩

theorem age_exits : AgeExits M c B x w ↔ Exits M .strong c B x w := by
  constructor
  · rintro ⟨s,_,⟨_,xs,_,h⟩,hx⟩
    exact ⟨xs,s,unweigh h,(unweigh h).allowed .strong,hx⟩
  · rintro ⟨_,s,h,_,hx⟩
    exact ⟨s,_,reached h,hx⟩

theorem aged_path (r : Path M c p a) : Aged p a ↔ Strong (fun k i => i ∈ (p k).1.enabled) a :=
  ⟨aged_strong r, fun hf => strong_replay (fun _ _ h =>
    St.mem_threads.mpr ⟨_,(St.mem_enabled.mp h).choose_spec.1⟩) (fun k => (r.2 k).choose_spec.1) hf⟩

theorem age_divergence : AgeDiverges M c ↔ Diverges M .strong c := by
  unfold AgeDiverges Diverges
  simp only [age_selects]
  constructor
  · rintro (ht | ⟨p,a,h,ha⟩)
    · exact .inl ht
    exact .inr ⟨p,a,h,scheduled_iff.mpr ⟨fun k => (h.2 k).choose_spec.1,(aged_path h).mp ha⟩⟩
  · rintro (ht | ⟨p,a,h,ha⟩)
    · exact .inl ht
    exact .inr ⟨p,a,h,(aged_path h).mpr ha.fair⟩

end SSA.FairPools.Proofs
