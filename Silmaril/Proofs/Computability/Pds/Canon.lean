module

public import Silmaril.Computability.Pds.Clause.Defs
public import Silmaril.Proofs.Computability.Pds.Clause

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Canon

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Table
open Silmaril.Computability.Pds.Clause
open Silmaril.Proofs.Computability.Pds.Clause
open Silmaril.Proofs.Computability.Pds.Table (loc_noCtr)
open Turing

/-! ## The lockstep walk is the canonicality conjunct

`Clause.cwalk` is the walk the machine runs: the declared states one at a time, a membership
test in the obligation list at each, and a cursor that must find that state where it stands.
`Clause.canonWalk` is the same walk written with the obligation list consumed instead of
indexed, and `Clause.canonWalk_iff` identifies that with `Saturation.canon`'s fixed point. -/

/-- The cursor and the consumed suffix are the same walk. -/
theorem cwalk_drop (T : List (Nat ⊕ Nat)) :
    ∀ (states : List (Nat ⊕ Nat)) (m : Nat), m ≤ T.length →
      cwalk T states m = canonWalk T states (T.drop m) := by
  intro states
  induction states with
  | nil =>
    intro m hm
    rw [show cwalk T [] m = decide (m = T.length) from rfl,
      show canonWalk T [] (T.drop m) = (T.drop m).isEmpty from rfl]
    cases hd : T.drop m with
    | nil =>
      have : T.length ≤ m := by
        have h' : (T.drop m).length = T.length - m := List.length_drop ..
        rw [hd] at h'
        simp at h'
        omega
      simp [Nat.le_antisymm hm this]
    | cons a as =>
      have : m < T.length := by
        by_contra hc
        rw [List.drop_eq_nil_of_le (by omega)] at hd
        simp at hd
      simp only [List.isEmpty_cons]
      simp only [decide_eq_false_iff_not]
      omega
  | cons q qs ih =>
    intro m hm
    by_cases hq : q ∈ T
    · by_cases hlt : m < T.length
      · have hd : T.drop m = T[m] :: T.drop (m + 1) := by
          rw [List.drop_eq_getElem_cons hlt]
        have hget : T[m]? = some T[m] := List.getElem?_eq_getElem hlt
        rw [show cwalk T (q :: qs) m
            = (if q ∈ T then (if T[m]? = some q then cwalk T qs (m + 1) else false)
               else cwalk T qs m) from rfl, hd,
          show canonWalk T (q :: qs) (T[m] :: T.drop (m + 1))
            = (if q ∈ T then decide (T[m] = q) && canonWalk T qs (T.drop (m + 1))
               else canonWalk T qs (T[m] :: T.drop (m + 1))) from rfl]
        simp only [hq, ite_true, hget, Option.some.injEq]
        by_cases he : T[m] = q
        · rw [he]
          simp only [ite_true, decide_true, Bool.true_and]
          exact ih (m + 1) (by omega)
        · simp [he]
      · have hm' : m = T.length := by omega
        have hd : T.drop m = [] := List.drop_eq_nil_of_le (by omega)
        rw [show cwalk T (q :: qs) m
            = (if q ∈ T then (if T[m]? = some q then cwalk T qs (m + 1) else false)
               else cwalk T qs m) from rfl, hd,
          show canonWalk T (q :: qs) ([] : List (Nat ⊕ Nat))
            = (if q ∈ T then false else canonWalk T qs []) from rfl]
        have hget : T[m]? = none := List.getElem?_eq_none (by omega)
        simp [hq, hget]
    · rw [show cwalk T (q :: qs) m
          = (if q ∈ T then (if T[m]? = some q then cwalk T qs (m + 1) else false)
             else cwalk T qs m) from rfl,
        show canonWalk T (q :: qs) (T.drop m)
          = (if q ∈ T then (match T.drop m with
              | [] => false
              | r :: rs => decide (r = q) && canonWalk T qs rs)
             else canonWalk T qs (T.drop m)) from rfl]
      simp only [hq, ite_false]
      exact ih m hm

/-- **The walk the machine runs decides the conjunct**: starting with the cursor at zero, it is
`e.targets = Saturation.canon states e.targets` and nothing weaker. -/
theorem cwalk_canon (T states : List (Nat ⊕ Nat)) :
    cwalk T states 0 = decide (T = Saturation.canon states T) := by
  rw [cwalk_drop T states 0 (Nat.zero_le _), List.drop_zero]
  by_cases h : T = Saturation.canon states T
  · rw [(canonWalk_iff T states T).2 h, decide_eq_true h]
  · rw [decide_eq_false h]
    cases hw : canonWalk T states T with
    | false => rfl
    | true => exact absurd ((canonWalk_iff T states T).1 hw) h

/-- The canonicality clause on the tuple is the clause on the query it denotes. -/
theorem tupleCanon_canonClause (t : QueryTuple) : tupleCanon t = canonClause (toQuery t) := by
  rw [tupleCanon, canonClause]
  show _ = (t.2.2.2.1.map toEdge).all _
  rw [List.all_map]
  induction t.2.2.2.1 with
  | nil => rfl
  | cons e es ih =>
    rw [List.all_cons, List.all_cons, ih]
    rfl

/-- **Every valid query satisfies it**: it is `Checker.edgeOk`'s third conjunct, for every
edge. -/
theorem canonClause_of_valid {q : Query} (h : Checker.valid q = true) :
    canonClause q = true := by
  rw [Checker.valid, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  have hedges := h.1.1.1.1.2
  rw [canonClause, List.all_eq_true]
  intro e he
  have hok := (List.all_eq_true.1 hedges) e he
  rw [Checker.edgeOk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hok
  exact hok.1.2

/-- The walk, as the clause: what the pass decides for one edge. -/
theorem cwalk_tupleCanon (t : QueryTuple) :
    tupleCanon t = t.2.2.2.1.all fun e => cwalk e.2.2 t.1 0 := by
  rw [tupleCanon]
  induction t.2.2.2.1 with
  | nil => rfl
  | cons e es ih =>
    rw [List.all_cons, List.all_cons, ih, cwalk_canon]

/-! ## The pass, and the decision

The canonicality pass is the seventh; `Clause.pass1` … `Clause.pass6` decide the membership
clauses and `Table.Pass.seq` composes all seven into one decision. -/

namespace Task

/-- **Open goal**: the canonicality pass itself. -/
theorem pass7 {bs : List Bool} {t : QueryTuple} (_h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s7 .dstates) LPos.l1) (QLbl.sw .s7 .acc)
      (cnSweep bs.length) (tupleCanon t) := sorry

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
      -- the seven passes, composed
      have hs12 := Table.Pass.seq (pass1 hq) (pass2 hq)
      have hs123 := Table.Pass.seq hs12 (pass3 hq)
      have hs1234 := Table.Pass.seq hs123 (pass4 hq)
      have hs12345 := Table.Pass.seq hs1234 (pass5 hq)
      have hs6 := Table.Pass.seq hs12345 (pass6 hq)
      have hall := Table.Pass.seq hs6 (Task.pass7 hq)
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
          canonClause (toQuery t) = true := by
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
        rw [Bool.and_eq_true, Bool.and_eq_true] at hb
        exact ⟨t, rfl, by rw [← tupleClause_rulesClause]; exact hb.1.1,
          by rw [← tupleEdges_edgeClause]; exact hb.1.2,
          by rw [← tupleCanon_canonClause]; exact hb.2⟩
  · intro ⟨t, hq, hsc, hed, hcn⟩
    simp only [clLang, hq]
    rw [tupleClause_rulesClause, tupleEdges_edgeClause, tupleCanon_canonClause, hsc, hed, hcn]
    rfl

/-- **On coded token strings it is a condition on the decoded query.** -/
theorem clLang_tokensBits (ts : List Tok) :
    clLang (tokensBits ts) = true ↔
      ∃ q : Query, Encode.decQuery ts = some q ∧ rulesClause q = true ∧
        edgeClause q = true ∧ canonClause q = true := by
  constructor
  · intro hb
    obtain ⟨t, hq, hsc, hed, hcn⟩ := (clLang_iff _).1 hb
    exact ⟨toQuery t, (Grammar.specQuery_decQuery ts (toQuery t)).1 ⟨t, hq, rfl⟩, hsc, hed, hcn⟩
  · intro ⟨q, hq, hsc, hed, hcn⟩
    obtain ⟨t, ht, htq⟩ := (Grammar.specQuery_decQuery ts q).2 hq
    exact (clLang_iff _).2 ⟨t, ht, by rw [htq]; exact hsc, by rw [htq]; exact hed,
      by rw [htq]; exact hcn⟩

end Silmaril.Proofs.Computability.Pds.Canon
