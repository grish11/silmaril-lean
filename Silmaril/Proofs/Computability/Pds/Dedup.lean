module

public import Silmaril.Computability.Pds.Clause.Defs
public import Silmaril.Proofs.Computability.Pds.Canon

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Dedup

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Table
open Silmaril.Computability.Pds.Clause
open Silmaril.Proofs.Computability.Pds.Clause
open Silmaril.Proofs.Computability.Pds.Canon
open Silmaril.Proofs.Computability.Pds.Table (loc_noCtr)
open Turing

/-! ## Telling two canonical edges apart

`pairDiff` compares the **membership** of the declared states, not the obligation lists
themselves. On canonical lists that is the same comparison: a canonical list is
`states.filter (· ∈ T)`, so it is determined by which declared states occur in it. -/

/-- **Membership decides a canonical list**: two canonical obligation lists containing the same
declared states are equal — order and multiplicity included, because `canon` fixes both. -/
theorem canon_eq_of_mem {S T T' : List (Nat ⊕ Nat)}
    (hc : T = Saturation.canon S T) (hc' : T' = Saturation.canon S T')
    (hmem : ∀ x ∈ S, (x ∈ T ↔ x ∈ T')) : T = T' := by
  rw [hc, hc', Saturation.canon, Saturation.canon]
  refine List.filter_congr ?_
  intro x hx
  simp only [decide_eq_decide]
  exact hmem x hx

/-- **The pass's test is inequality**, for canonical edges. -/
theorem pairDiff_ne (S : List (Nat ⊕ Nat)) (e e' : Saturation.Edge (Nat ⊕ Nat) Nat)
    (hc : e.targets = Saturation.canon S e.targets)
    (hc' : e'.targets = Saturation.canon S e'.targets) :
    pairDiff S e e' = true ↔ e ≠ e' := by
  constructor
  · intro hd heq
    subst heq
    rw [pairDiff] at hd
    simp at hd
  · intro hne
    by_contra hd
    rw [Bool.not_eq_true, pairDiff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hd
    obtain ⟨⟨hsrc, hlet⟩, hany⟩ := hd
    have hsrc' : e.source = e'.source := by simpa using hsrc
    have hlet' : e.letter = e'.letter := by simpa using hlet
    have hmem : ∀ x ∈ S, (x ∈ e.targets ↔ x ∈ e'.targets) := by
      intro x hx
      by_contra hc2
      refine absurd hany ?_
      simp only [Bool.not_eq_false, List.any_eq_true]
      refine ⟨x, hx, ?_⟩
      rw [bne_iff_ne, ne_eq, decide_eq_decide]
      exact hc2
    have htgt : e.targets = e'.targets := canon_eq_of_mem hc hc' hmem
    refine hne ?_
    cases e
    cases e'
    simp only [Saturation.Edge.mk.injEq] at hsrc' hlet' htgt ⊢
    exact ⟨hsrc', hlet', htgt⟩

/-- **The deduplication clause is `Nodup`**, on canonical obligation lists — which is what the
seventh pass guarantees, so the composite machine's language is `q.edges.Nodup` exactly. -/
theorem nodupClause_canon {q : Query} (h : canonClause q = true) :
    nodupClause q = decide q.edges.Nodup := by
  have hcan : ∀ e ∈ q.edges, e.targets = Saturation.canon q.states e.targets := by
    intro e he
    rw [canonClause] at h
    have h1 := (List.all_eq_true.1 h) e he
    simpa using h1
  rw [nodupClause, decide_eq_decide,
    show q.edges.Nodup ↔ q.edges.Pairwise (· ≠ ·) from Iff.rfl,
    List.pairwise_iff_getElem, List.pairwise_iff_getElem]
  constructor
  · intro hp i j hi hj hij
    exact (pairDiff_ne q.states _ _ (hcan _ (List.getElem_mem hi))
      (hcan _ (List.getElem_mem hj))).1 (hp i j hi hj hij)
  · intro hp i j hi hj hij
    exact (pairDiff_ne q.states _ _ (hcan _ (List.getElem_mem hi))
      (hcan _ (List.getElem_mem hj))).2 (hp i j hi hj hij)

/-- The clause on the tuple is the clause on the query it denotes. -/
theorem tupleNodup_nodupClause (t : QueryTuple) : tupleNodup t = nodupClause (toQuery t) := by
  rw [tupleNodup, nodupClause, decide_eq_decide]
  show _ ↔ (t.2.2.2.1.map toEdge).Pairwise _
  rw [List.pairwise_map]
  rfl

/-- **Every valid query satisfies it**: it is `Checker.valid`'s first conjunct, read through the
pass's test. -/
theorem nodupClause_of_valid {q : Query} (h : Checker.valid q = true) : nodupClause q = true := by
  have hcan : canonClause q = true := canonClause_of_valid h
  rw [nodupClause_canon hcan]
  rw [Checker.valid, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  exact h.1.1.1.1.1

/-! ## The pass, and the decision

The deduplication pass is the eighth; `Clause.pass1` … `Clause.pass7` decide the membership
clauses and canonicality, and `Table.Pass.seq` composes all eight into one decision. -/

namespace Task

/-- **Open goal**: the deduplication pass itself. -/
theorem pass8 {bs : List Bool} {t : QueryTuple} (_h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.sw .s13 .kini) (QLbl.sw .s13 .acc) (ddSweep bs.length)
      (tupleNodup t) := sorry

end Task

/-- **The machine decides the clause on every bit string.** It halts within `clBound |bits|`
transitions and accepts **iff** the bits are a complete query encoding all of whose rules
satisfy `Checker.ruleOk`, all of whose edges satisfy the edge clause, and all of whose
obligation lists are canonical. On acceptance the **encoding is intact** on the input stack
with every counter clear. -/
theorem clReader_decides (bs : List Bool) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ clBound bs.length ∧
      runSteps clProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
          = some c ∧
        Halted clProgram c ∧ (accepts c = true ↔ clLang bs = true) ∧
        (accepts c = true → c = hlt .accept bs [] noCtr) := by
  have hrb : 10 * bs.length + 20 ≤ clBound bs.length := by
    rw [clBound]
    omega
  cases hq : specQuery bs with
  | none =>
    obtain ⟨j, bs', o', cs', hj, hrun⟩ :=
      (Grammar.fQuery_valid_of readsQuery_cl).rej bs [] noCtr hq (fun _ _ => rfl)
    refine ⟨j, hlt .reject bs' o' cs', by omega, hrun,
      Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_,
      fun hx => absurd hx (by
        rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]; simp)⟩
    rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt, clLang, hq]
    simp
  | some u =>
    obtain ⟨t, rest⟩ := u
    cases rest with
    | cons b rest =>
      have hrun1 := (Grammar.fQuery_valid_of readsQuery_cl).run t bs (b :: rest) [] noCtr hq
        (fun _ _ => rfl)
      have hcost : costQueryB t ≤ 2 * bs.length := by
        have h1 := (Grammar.fQuery_valid_of readsQuery_cl).cost_le t
        have h2 := (Grammar.fQuery_valid_of readsQuery_cl).sound t bs (b :: rest) hq
        rw [show fQuery.enc = encQueryB from rfl] at h1 h2
        rw [show fQuery.cost = costQueryB from rfl] at h1
        have h3 : bs.length = (encQueryB t).length + (b :: rest).length := by
          rw [h2, List.length_append]
        omega
      refine ⟨costQueryB t + 1, hlt .reject rest ((encQueryB t).reverse ++ []) noCtr,
        by omega, RunsTo.trans hrun1 (RunsTo.one
          (Silmaril.Proofs.Computability.Pds.Work.step_inputDone_cons (M := clProgram)
            QLbl.done (QLbl.sw .s1 .erst) rfl .start b rest
            ((fQuery.enc t).reverse ++ []) noCtr)),
        Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_,
        fun hx => absurd hx (by
          rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]; simp)⟩
      rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt, clLang, hq]
      simp
    | nil =>
      have hcost : costQueryB t ≤ 2 * bs.length := by
        have h1 := (Grammar.fQuery_valid_of readsQuery_cl).cost_le t
        have h2 := (Grammar.fQuery_valid_of readsQuery_cl).sound t bs [] hq
        rw [show fQuery.enc = encQueryB from rfl] at h1 h2
        rw [show fQuery.cost = costQueryB from rfl] at h1
        have h3 : bs.length = (encQueryB t).length := by
          rw [h2, List.length_append]
          simp
        omega
      -- the eight passes, composed
      have hs12 := Table.Pass.seq (pass1 hq) (pass2 hq)
      have hs123 := Table.Pass.seq hs12 (pass3 hq)
      have hs1234 := Table.Pass.seq hs123 (pass4 hq)
      have hs12345 := Table.Pass.seq hs1234 (pass5 hq)
      have hs6 := Table.Pass.seq hs12345 (pass6 hq)
      have hs7 := Table.Pass.seq hs6 (pass7 hq)
      have hall := Table.Pass.seq hs7 (Task.pass8 hq)
      obtain ⟨j2, c, hj2, hrun2, hhalt, hiff, hfmt⟩ := Table.Pass.decides hall rfl
      refine ⟨costQueryB t + 1 + (bs.length + 1) + j2, c, ?_,
        RunsTo.trans (clEnter hq) hrun2, hhalt, ?_, ?_⟩
      · rw [clBound]
        omega
      · rw [hiff]
        simp only [clLang, hq]
        rw [tupleClause_eq, tupleEdges_eq]
        simp only [Bool.and_assoc]
      · intro hx
        rw [hfmt hx, ← loc_noCtr]

/-! ## The clause, at the source level -/

/-- **The machine's language, in source terms.** -/
theorem clLang_iff (bs : List Bool) :
    clLang bs = true ↔
      ∃ t : QueryTuple, specQuery bs = some (t, []) ∧
        rulesClause (toQuery t) = true ∧ edgeClause (toQuery t) = true ∧
          canonClause (toQuery t) = true ∧ nodupClause (toQuery t) = true := by
  constructor
  · intro hb
    cases hq : specQuery bs with
    | none => simp only [clLang, hq] at hb; simp at hb
    | some u =>
      obtain ⟨t, rest⟩ := u
      cases rest with
      | cons b r => simp only [clLang, hq] at hb; simp at hb
      | nil =>
        simp only [clLang, hq] at hb
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hb
        exact ⟨t, rfl, by rw [← tupleClause_rulesClause]; exact hb.1.1.1,
          by rw [← tupleEdges_edgeClause]; exact hb.1.1.2,
          by rw [← tupleCanon_canonClause]; exact hb.1.2,
          by rw [← tupleNodup_nodupClause]; exact hb.2⟩
  · intro ⟨t, hq, hsc, hed, hcn, hnd⟩
    simp only [clLang, hq]
    rw [tupleClause_rulesClause, tupleEdges_edgeClause, tupleCanon_canonClause,
      tupleNodup_nodupClause, hsc, hed, hcn, hnd]
    rfl

/-- **On coded token strings it is a condition on the decoded query.** -/
theorem clLang_tokensBits (ts : List Tok) :
    clLang (tokensBits ts) = true ↔
      ∃ q : Query, Encode.decQuery ts = some q ∧ rulesClause q = true ∧
        edgeClause q = true ∧ canonClause q = true ∧ nodupClause q = true := by
  constructor
  · intro hb
    obtain ⟨t, hq, hsc, hed, hcn, hnd⟩ := (clLang_iff _).1 hb
    exact ⟨toQuery t, (Grammar.specQuery_decQuery ts (toQuery t)).1 ⟨t, hq, rfl⟩, hsc, hed, hcn,
      hnd⟩
  · intro ⟨q, hq, hsc, hed, hcn, hnd⟩
    obtain ⟨t, ht, htq⟩ := (Grammar.specQuery_decQuery ts q).2 hq
    exact (clLang_iff _).2 ⟨t, ht, by rw [htq]; exact hsc, by rw [htq]; exact hed,
      by rw [htq]; exact hcn, by rw [htq]; exact hnd⟩

end Silmaril.Proofs.Computability.Pds.Dedup
