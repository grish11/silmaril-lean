module

public import Silmaril.Computability.Pds.Saturation.Defs
public import Silmaril.Proofs.Computability.Pds.Reachability

public section

namespace Silmaril.Proofs.Computability.Pds.Saturation

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation

universe u v

variable {S : Type u} {Γ : Type v}

/-! ## A list fact -/

theorem forall₂_exists_of_mem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {x : α} (hx : x ∈ l₁) : ∃ y ∈ l₂, R x y := by
  induction h with
  | nil => simp at hx
  | cons hr _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, by simp, hr⟩
    · obtain ⟨y, hy, hR⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hR⟩

theorem forall₂_flip {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : List.Forall₂ (fun b a => R a b) l₂ l₁ := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1 ih

/-! ## Obligation sets -/

theorem acceptsAll_congr {A : Automaton S Γ} {T T' : List S} {w : List Γ}
    (h : ∀ q, q ∈ T ↔ q ∈ T') : A.AcceptsAll T w ↔ A.AcceptsAll T' w := by
  simp only [Automaton.AcceptsAll]
  exact ⟨fun hT q hq => hT q ((h q).2 hq), fun hT q hq => hT q ((h q).1 hq)⟩

theorem acceptsAll_flatten_iff {A : Automaton S Γ} {parts : List (List S)} {w : List Γ} :
    A.AcceptsAll parts.flatten w ↔ ∀ T ∈ parts, A.AcceptsAll T w := by
  simp only [Automaton.AcceptsAll, List.mem_flatten]
  exact ⟨fun h T hT q hq => h q ⟨T, hT, hq⟩, fun h q ⟨T, hT, hq⟩ => h T hT q hq⟩

/-- An edge with an empty obligation set accepts whatever follows it. -/
theorem accepts_of_targets_nil {A : Automaton S Γ} {q : S} {γ : Γ} {w : List Γ}
    {e : Edge S Γ} (he : e ∈ A.edges) (hsource : e.source = q) (hletter : e.letter = γ)
    (hnil : e.targets = []) : A.Accepts q (γ :: w) :=
  .cons e he hsource hletter (by simp [hnil])

/-! ## Monotonicity in the edges -/

theorem accepts_mono {A B : Automaton S Γ} (hedges : ∀ e ∈ A.edges, e ∈ B.edges)
    (hfinal : ∀ q ∈ A.final, q ∈ B.final) {q : S} {w : List Γ} (h : A.Accepts q w) :
    B.Accepts q w := by
  induction h with
  | nil h => exact .nil (hfinal _ h)
  | cons e he hsource hletter _ ih => exact .cons e (hedges _ he) hsource hletter ih

/-! ## `LeadsEach` is `Forall₂` -/

theorem leadsEach_forall₂ {A : Automaton S Γ} {w : List Γ} :
    ∀ (qs : List S) (parts : List (List S)), A.LeadsEach qs w parts →
      List.Forall₂ (fun q T => A.Leads q w T) qs parts := by
  intro qs
  induction qs with
  | nil =>
    intro parts h
    cases h
    exact .nil
  | cons q qs ih =>
    intro parts h
    cases h with
    | cons h1 h2 => exact .cons h1 (ih _ h2)

theorem leadsEach_of_forall₂ {A : Automaton S Γ} {w : List Γ} {qs : List S}
    {parts : List (List S)} (h : List.Forall₂ (fun q T => A.Leads q w T) qs parts) :
    A.LeadsEach qs w parts := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem leadsEach_iff_forall₂ {A : Automaton S Γ} {w : List Γ} {qs : List S}
    {parts : List (List S)} :
    A.LeadsEach qs w parts ↔ List.Forall₂ (fun q T => A.Leads q w T) qs parts :=
  ⟨leadsEach_forall₂ qs parts, leadsEach_of_forall₂⟩

theorem leads_nil_iff {A : Automaton S Γ} {q : S} {T : List S} :
    A.Leads q [] T ↔ T = [q] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

/-! ## Composition and factoring

These are the two facts that make `Leads` the prefix-composition of the automaton. -/

/-- **Composition.** Reading `w` from `q` into `T`, and all of `T` accepting `v`, is `q`
accepting `w ++ v`. -/
theorem accepts_append_of_leads {A : Automaton S Γ} {v : List Γ} :
    ∀ (w : List Γ) (q : S) (T : List S), A.Leads q w T → A.AcceptsAll T v →
      A.Accepts q (w ++ v) := by
  intro w
  induction w with
  | nil =>
    intro q T h hall
    rw [leads_nil_iff] at h
    subst h
    exact hall q (by simp)
  | cons γ w ih =>
    intro q T h hall
    cases h with
    | cons e he hsource hletter hparts =>
      refine .cons e he hsource hletter fun s hs => ?_
      obtain ⟨T', hT', hleads⟩ := forall₂_exists_of_mem (leadsEach_forall₂ _ _ hparts) hs
      exact ih s T' hleads (acceptsAll_flatten_iff.1 hall T' hT')

/-- Assemble one obligation set per item of a list, from an existence statement for each.
Constructive: no choice is used. -/
theorem exists_parts {A : Automaton S Γ} {α : Type*} {f : α → S} {g : α → List Γ}
    {v : List Γ} :
    ∀ l : List α, (∀ a ∈ l, ∃ T, A.Leads (f a) (g a) T ∧ A.AcceptsAll T v) →
      ∃ parts, List.Forall₂ (fun a T => A.Leads (f a) (g a) T) l parts ∧
        A.AcceptsAll parts.flatten v := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨[], .nil, by simp [Automaton.AcceptsAll]⟩
  | cons a l ih =>
    intro h
    obtain ⟨T, hT, hTall⟩ := h a (by simp)
    obtain ⟨parts, hparts, hpall⟩ := ih fun b hb => h b (by simp [hb])
    refine ⟨T :: parts, .cons hT hparts, ?_⟩
    refine acceptsAll_flatten_iff.2 fun T' hT' => ?_
    rcases List.mem_cons.1 hT' with rfl | hT'
    · exact hTall
    · exact acceptsAll_flatten_iff.1 hpall T' hT'

/-- **Factoring.** If `q` accepts `w ++ v` then reading `w` leaves some obligation set all
of which accepts `v`. -/
theorem exists_leads_of_accepts_append {A : Automaton S Γ} {v : List Γ} :
    ∀ (w : List Γ) (q : S), A.Accepts q (w ++ v) →
      ∃ T, A.Leads q w T ∧ A.AcceptsAll T v := by
  intro w
  induction w with
  | nil =>
    intro q h
    exact ⟨[q], .nil, fun s hs => by rw [List.mem_singleton.1 hs]; exact h⟩
  | cons γ w ih =>
    intro q h
    cases h with
    | cons e he hsource hletter hrest =>
      obtain ⟨parts, hparts, hpall⟩ :=
        exists_parts (A := A) (f := fun s => s) (g := fun _ => w) (v := v) e.targets
          fun s hs => ih s (hrest s hs)
      exact ⟨parts.flatten, .cons e he hsource hletter (leadsEach_of_forall₂ hparts), hpall⟩

/-! ## The obligation sets a word leads to, computed -/

section Executable

variable [DecidableEq S] [DecidableEq Γ]

theorem mem_leadSets_iff {A : Automaton S Γ} :
    ∀ (w : List Γ) (q : S) (T : List S), T ∈ leadSets A q w ↔ A.Leads q w T := by
  intro w
  induction w with
  | nil =>
    intro q T
    simp [leadSets, leads_nil_iff]
  | cons γ w ih =>
    intro q T
    rw [leadSets]
    simp only [List.mem_flatMap, List.mem_filter, List.mem_map, Bool.and_eq_true,
      beq_iff_eq, List.mem_sections]
    constructor
    · rintro ⟨e, ⟨he, hsource, hletter⟩, ps, hps, rfl⟩
      refine .cons e he hsource hletter (leadsEach_of_forall₂ ?_)
      rw [List.forall₂_map_right_iff] at hps
      exact forall₂_flip (hps.imp fun a b hab => (ih b a).1 hab)
    · intro h
      cases h with
      | cons e he hsource hletter hparts =>
        refine ⟨e, ⟨he, hsource, hletter⟩, _, ?_, rfl⟩
        rw [List.forall₂_map_right_iff]
        exact forall₂_flip ((leadsEach_forall₂ _ _ hparts).imp
          fun a b hab => (ih a b).2 hab)

theorem mem_canon_iff {states T : List S} {q : S} :
    q ∈ canon states T ↔ q ∈ states ∧ q ∈ T := by simp [canon]

theorem canon_sublist {states T : List S} : List.Sublist (canon states T) states :=
  List.filter_sublist

theorem mem_canon_iff_of_subset {states T : List S} (h : ∀ q ∈ T, q ∈ states) (q : S) :
    q ∈ canon states T ↔ q ∈ T := by
  rw [mem_canon_iff]
  exact ⟨fun hq => hq.2, fun hq => ⟨h q hq, hq⟩⟩

theorem leadSets_subset {A : Automaton S Γ} {states : List S}
    (hA : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states) :
    ∀ (w : List Γ) (q : S), q ∈ states → ∀ T ∈ leadSets A q w, ∀ x ∈ T, x ∈ states := by
  intro w
  induction w with
  | nil =>
    intro q hq T hT x hx
    rw [leadSets, List.mem_singleton] at hT
    subst hT
    rw [List.mem_singleton] at hx
    exact hx ▸ hq
  | cons γ w ih =>
    intro q _ T hT x hx
    rw [leadSets] at hT
    simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_sections] at hT
    obtain ⟨e, ⟨he, -⟩, ps, hps, rfl⟩ := hT
    rw [List.mem_flatten] at hx
    obtain ⟨T', hT', hx⟩ := hx
    rw [List.forall₂_map_right_iff] at hps
    obtain ⟨s, hs, hmem⟩ := forall₂_exists_of_mem hps hT'
    exact ih s (hA e he s hs) T' hmem x hx

/-! ## Sizes -/

omit [DecidableEq S] [DecidableEq Γ] in
theorem sum_map_const {α : Type*} {l : List α} {c : Nat} :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih,
      Nat.succ_mul]; omega

omit [DecidableEq S] [DecidableEq Γ] in
theorem length_candidateEdges (states : List S) (letters : List Γ) :
    (candidateEdges states letters).length
      = states.length * (letters.length * 2 ^ states.length) := by
  simp [candidateEdges, List.length_flatMap]

omit [DecidableEq S] [DecidableEq Γ] in
theorem mem_candidateEdges {states : List S} {letters : List Γ} {e : Edge S Γ}
    (hsource : e.source ∈ states) (hletter : e.letter ∈ letters)
    (htargets : List.Sublist e.targets states) : e ∈ candidateEdges states letters := by
  refine List.mem_flatMap.2 ⟨e.source, hsource, List.mem_flatMap.2 ⟨e.letter, hletter, ?_⟩⟩
  exact List.mem_map.2 ⟨e.targets, List.mem_sublists.2 htargets, rfl⟩

omit [DecidableEq S] [DecidableEq Γ] in
/-- The edge count of an automaton whose edges are distinct candidates. -/
theorem length_edges_le {A : Automaton S Γ} {states : List S} {letters : List Γ}
    (hnodup : A.edges.Nodup) (hsub : ∀ e ∈ A.edges, e ∈ candidateEdges states letters) :
    A.edges.length ≤ states.length * (letters.length * 2 ^ states.length) := by
  rw [← length_candidateEdges states letters]
  exact hnodup.length_le_of_subset hsub

end Executable

/-! ## The saturation round -/

variable {P : Type u} {X : Type u}

/-! ### Saturation stabilizes

The edge set grows strictly at every round that adds something and is bounded by the
candidate universe, so a round that adds nothing — hence a saturated automaton — is reached
within the candidate count. That count is the **round bound**. -/

theorem length_lt_of_mem_not_mem {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hnodup : l₂.Nodup) {x : α} (hx : x ∈ l₁ ∪ l₂) (hx' : x ∉ l₂) :
    l₂.length < (l₁ ∪ l₂).length := by
  have hcons : (x :: l₂).Nodup := List.nodup_cons.2 ⟨hx', hnodup⟩
  have hsub : (x :: l₂) ⊆ l₁ ∪ l₂ := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact List.mem_union_iff.2 (Or.inr hy)
  have hle := hcons.length_le_of_subset hsub
  simp only [List.length_cons] at hle
  omega

theorem add_le_of_strictMono {f : Nat → Nat} :
    ∀ k : Nat, (∀ n, n < k → f n < f (n + 1)) → f 0 + k ≤ f k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro h
    have h1 := ih fun n hn => h n (by omega)
    have h2 := h k (by omega)
    omega

theorem targets_subset_of_mem_candidateEdges {states : List (P ⊕ X)} {letters : List Γ}
    {e : Edge (P ⊕ X) Γ} (h : e ∈ candidateEdges states letters) :
    ∀ q ∈ e.targets, q ∈ states := by
  rw [candidateEdges] at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_sublists] at h
  obtain ⟨q, -, γ, -, T, hT, rfl⟩ := h
  exact fun x hx => hT.subset hx

section Saturation

variable [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

theorem mem_satCandidates_iff {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} {e : Edge (P ⊕ X) Γ} :
    e ∈ satCandidates states s A ↔
      ∃ r ∈ s.rules, ∃ parts,
        List.Forall₂ (fun tg T => A.Leads (Sum.inl (Target.location tg))
          (Target.push tg) T) r.targets parts ∧
        e = ⟨Sum.inl r.source, r.pop, canon states parts.flatten⟩ := by
  rw [satCandidates]
  simp only [List.mem_flatMap, List.mem_map, List.mem_sections]
  constructor
  · rintro ⟨r, hr, ps, hps, rfl⟩
    refine ⟨r, hr, ps, ?_, rfl⟩
    rw [List.forall₂_map_right_iff] at hps
    exact forall₂_flip (hps.imp fun a b hab => (mem_leadSets_iff _ _ _).1 hab)
  · rintro ⟨r, hr, parts, hparts, rfl⟩
    refine ⟨r, hr, parts, ?_, rfl⟩
    rw [List.forall₂_map_right_iff]
    exact forall₂_flip (hparts.imp fun a b hab => (mem_leadSets_iff _ _ _).2 hab)

/-- A rule with no targets contributes an edge with an empty obligation set, which accepts
whatever follows: the vacuous branch of the system becomes the vacuous obligation of the
automaton. -/
theorem mem_satCandidates_of_targets_nil {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} {r : Rule P Γ} (hr : r ∈ s.rules) (hnil : r.targets = []) :
    (⟨Sum.inl r.source, r.pop, []⟩ : Edge (P ⊕ X) Γ) ∈ satCandidates states s A := by
  refine mem_satCandidates_iff.2 ⟨r, hr, [], ?_, ?_⟩
  · rw [hnil]; exact .nil
  · simp [canon]

theorem edges_subset_satStep {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} : ∀ e ∈ A.edges, e ∈ (satStep states s A).edges := by
  intro e he
  exact List.mem_union_iff.2 (Or.inr he)

theorem final_satStep {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} : (satStep states s A).final = A.final := rfl

/-- **The round is closed when it adds nothing.** If every edge the round proposes is
already present, the automaton is saturated for the system. -/
theorem satClosed_of_satStep_subset {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (h : ∀ e ∈ (satStep states s A).edges, e ∈ A.edges) : SatClosed s A := by
  intro r hr parts hparts
  have hmem : (⟨Sum.inl r.source, r.pop, canon states parts.flatten⟩ :
      Edge (P ⊕ X) Γ) ∈ A.edges :=
    h _ (List.mem_union_iff.2 (Or.inl (mem_satCandidates_iff.2 ⟨r, hr, parts, hparts, rfl⟩)))
  refine ⟨_, hmem, rfl, rfl, ?_⟩
  refine mem_canon_iff_of_subset (fun q hq => ?_)
  rw [List.mem_flatten] at hq
  obtain ⟨T, hT, hq⟩ := hq
  obtain ⟨tg, htg, hleads⟩ := forall₂_exists_of_mem (forall₂_flip hparts) hT
  exact leadSets_subset hstates _ _ (hroots r hr tg htg) T
    ((mem_leadSets_iff _ _ _).2 hleads) q hq

/-! ### The round stays inside the candidate universe -/

theorem satCandidates_subset_candidateEdges {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) :
    ∀ e ∈ satCandidates states s A, e ∈ candidateEdges states letters := by
  intro e he
  obtain ⟨r, hr, parts, -, rfl⟩ := mem_satCandidates_iff.1 he
  refine mem_candidateEdges ?_ ?_ ?_
  · exact hsource r hr
  · exact hpop r hr
  · exact canon_sublist

theorem satStep_subset_candidateEdges {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) :
    ∀ e ∈ (satStep states s A).edges, e ∈ candidateEdges states letters := by
  intro e he
  rcases List.mem_union_iff.1 he with he | he
  · exact satCandidates_subset_candidateEdges hsource hpop e he
  · exact hA e he

theorem satStep_nodup {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (h : A.edges.Nodup) : (satStep states s A).edges.Nodup :=
  List.Nodup.union _ h

/-! ### Iterating the round -/

theorem edges_subset_saturate {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} :
    ∀ (n : Nat), ∀ e ∈ A.edges, e ∈ (saturate states s A n).edges := by
  intro n
  induction n with
  | zero => exact fun e he => he
  | succ n ih => exact fun e he => edges_subset_satStep e (ih e he)

theorem final_saturate {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} : ∀ n, (saturate states s A n).final = A.final := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [saturate, final_satStep, ih]

theorem saturate_nodup {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (h : A.edges.Nodup) :
    ∀ n, (saturate states s A n).edges.Nodup := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact satStep_nodup ih

theorem saturate_subset_candidateEdges {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) :
    ∀ n, ∀ e ∈ (saturate states s A n).edges, e ∈ candidateEdges states letters := by
  intro n
  induction n with
  | zero => exact hA
  | succ n ih => exact satStep_subset_candidateEdges ih hsource hpop

/-- **The edge count of every round is bounded** by the candidate universe. -/
theorem length_edges_saturate_le {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ} (hnodup : A.edges.Nodup)
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) (n : Nat) :
    (saturate states s A n).edges.length
      ≤ states.length * (letters.length * 2 ^ states.length) :=
  length_edges_le (saturate_nodup hnodup n) (saturate_subset_candidateEdges hA hsource hpop n)

/-- **The round bound.** A saturated automaton is reached within
`|states| · |letters| · 2 ^ |states|` rounds. -/
theorem exists_satClosed_saturate {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ} (hnodup : A.edges.Nodup)
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states) :
    ∃ n ≤ states.length * (letters.length * 2 ^ states.length),
      SatClosed s (saturate states s A n) := by
  set N := states.length * (letters.length * 2 ^ states.length) with hN
  have hstable : ∃ n ≤ N, ∀ e ∈ (satStep states s (saturate states s A n)).edges,
      e ∈ (saturate states s A n).edges := by
    by_contra hcon
    push Not at hcon
    have hstrict : ∀ n, n < N + 1 →
        (saturate states s A n).edges.length < (saturate states s A (n + 1)).edges.length := by
      intro n hn
      obtain ⟨x, hx, hx'⟩ := hcon n (by omega)
      exact length_lt_of_mem_not_mem (saturate_nodup hnodup n) hx hx'
    have hgrow := add_le_of_strictMono
      (f := fun n => (saturate states s A n).edges.length) (N + 1) hstrict
    have hbound := length_edges_saturate_le (letters := letters) hnodup hA hsource hpop (N + 1)
    omega
  obtain ⟨n, hn, hsub⟩ := hstable
  refine ⟨n, hn, satClosed_of_satStep_subset ?_ hroots hsub⟩
  intro e he
  exact targets_subset_of_mem_candidateEdges
    (saturate_subset_candidateEdges hA hsource hpop n e he)

end Saturation

/-! ## The correctness direction: reachability implies acceptance -/

/-- **Completeness of saturation.** If `A` is saturated for the system and contains an
automaton `A₀` denoting the target set, then every configuration from which the system
reaches the target set is accepted by `A`.

This is the direction that uses the saturation rule. The converse — that everything `A`
accepts does reach the target set — is **not** proved here; see
`docs/projects/apds-saturation.md`. -/
theorem accepts_of_reaches {s : System P Γ} {A A₀ : Automaton (P ⊕ X) Γ}
    (hclosed : SatClosed s A) (hedges : ∀ e ∈ A₀.edges, e ∈ A.edges)
    (hfinal : ∀ q ∈ A₀.final, q ∈ A.final) {tgt : Config P Γ → Prop}
    (htarget : ∀ c, tgt c → configSet A₀ c) {c : Config P Γ} (h : s.Reaches tgt c) :
    configSet A c := by
  induction h with
  | leaf hc => exact accepts_mono hedges hfinal (htarget _ hc)
  | @rule c r hr hsource rest hstack _ ih =>
    obtain ⟨parts, hparts, hpall⟩ :=
      exists_parts (A := A) (f := fun tg => (Sum.inl (Target.location tg) : P ⊕ X))
        (g := Target.push) (v := rest) r.targets
        fun tg htg => exists_leads_of_accepts_append _ _ (ih tg htg)
    obtain ⟨e, he, hesource, hletter, htargets⟩ := hclosed r hr parts hparts
    show A.Accepts (Sum.inl c.location) c.stack
    rw [hstack]
    exact Automaton.Accepts.cons e he (by rw [hesource, hsource]) hletter
      fun q hq => hpall q ((htargets q).1 hq)

end Silmaril.Proofs.Computability.Pds.Saturation
