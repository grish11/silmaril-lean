module

public import Silmaril.Computability.Pds.Store.Defs
import Silmaril.Proofs.Computability.Pds.Store

public section

namespace Silmaril.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Cost
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Obligation
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Stage
open Turing

/-! ## The reusable layer

Three loop shapes, proved once each, that any machine over these stacks can call: move a stack
onto another (reversing it), move it onto **two**, drop one, and move one separator-terminated
record. Each symbol is one transition, and one more ends the loop — so a loop costs exactly what
the stack it drains holds. -/

/-- **Moving a stack onto another**, reversing it: `|xs| + 1` transitions, and the state's
update at the end is the caller's. -/
theorem xfer_run {src dst : WStk} {self cont : WLbl} {upd : WSt → WSt}
    (hL : wProgram self = xfer src dst self cont upd) (hne : src ≠ dst) :
    ∀ (xs : List WSym) (w : WSt) (s : WStk → List WSym), s src = xs →
      RunsTo wProgram (xs.length + 1) (wcfg self w s)
        (wcfg cont (upd { w with sym := none })
          (Function.update (Function.update s src []) dst (xs.reverse ++ s dst))) :=
  Proofs.Computability.Pds.Store.xfer_run hL hne

/-- **The same, onto two stacks** — which is how a record is appended to the store while the key
is kept. -/
theorem xfer2_run {src d1 d2 : WStk} {self cont : WLbl} {upd : WSt → WSt}
    (hL : wProgram self = xfer2 src d1 d2 self cont upd) (h1 : src ≠ d1) (h2 : src ≠ d2)
    (h12 : d1 ≠ d2) :
    ∀ (xs : List WSym) (w : WSt) (s : WStk → List WSym), s src = xs →
      RunsTo wProgram (xs.length + 1) (wcfg self w s)
        (wcfg cont (upd { w with sym := none })
          (Function.update (Function.update (Function.update s src []) d1
            (xs.reverse ++ s d1)) d2 (xs.reverse ++ s d2))) :=
  Proofs.Computability.Pds.Store.xfer2_run hL h1 h2 h12

/-- **Dropping a stack.** -/
theorem drain_run {src : WStk} {self cont : WLbl}
    (hL : wProgram self = drain src self cont) :
    ∀ (xs : List WSym) (w : WSt) (s : WStk → List WSym), s src = xs →
      RunsTo wProgram (xs.length + 1) (wcfg self w s)
        (wcfg cont { sym := none, eq := w.eq, hit := w.hit } (Function.update s src [])) :=
  Proofs.Computability.Pds.Store.drain_run hL

/-- **Moving one record**, up to its separator, which is dropped. -/
theorem scanRec_run (ks kc st sb : List WSym) (eqf hit : Bool) :
    ∀ (c : List Tok) (rest cb : List WSym) (sym : Option WSym),
      RunsTo wProgram (c.length + 1)
        (wcfg .next ⟨sym, eqf, hit⟩
          (wsk ks kc st sb (c.map WSym.tok ++ WSym.sep :: rest) cb))
        (wcfg .cp2 ⟨some .sep, eqf, hit⟩
          (wsk ks kc st sb rest ((c.map WSym.tok).reverse ++ cb))) :=
  Proofs.Computability.Pds.Store.scanRec_run ks kc st sb eqf hit

/-- **One record, moved aside**, separator and all: `|record| + 1` transitions. This is how the
generation scan keeps the table it reads **frozen** — every record it passes is put back. -/
theorem moveRec_run {src dst : WStk} {self cont done : WLbl}
    (hL : wProgram self = moveRec src dst self cont done) (hne : src ≠ dst) :
    ∀ (ts : List Tok) (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = ts.map WSym.tok ++ WSym.sep :: rest →
      ∃ (w' : WSt), RunsTo wProgram (ts.length + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update s src rest) dst
          ((recSyms ts).reverse ++ s dst))) :=
  Proofs.Computability.Pds.Store.moveRec_run hL hne

/-- **One record, moved aside and copied**: the copy gets the record's symbols without its
separator — the tail a generated record is built from, at one transition per symbol. -/
theorem moveRec2_run {src d1 d2 : WStk} {self cont done : WLbl}
    (hL : wProgram self = moveRec2 src d1 d2 self cont done) (h1 : src ≠ d1) (h2 : src ≠ d2)
    (h12 : d1 ≠ d2) :
    ∀ (ts : List Tok) (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = ts.map WSym.tok ++ WSym.sep :: rest →
      ∃ (w' : WSt), RunsTo wProgram (ts.length + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update (Function.update s src rest) d1
          ((recSyms ts).reverse ++ s d1)) d2 ((ts.map WSym.tok).reverse ++ s d2))) :=
  Proofs.Computability.Pds.Store.moveRec2_run hL h1 h2 h12

/-! ## The operations, on records

The calling convention: the key on `key`, the store on `str`, and the three backup stacks
empty. Every operation leaves them empty again, which is what lets them compose. -/

/-- **The lookup.** The answer is the key's membership in the store, and the store and the key
come back **exactly** as they were — within `findBound` transitions, a polynomial in the
storage the operation was handed. -/
theorem find_run (r : List Tok) (rs : List (List Tok)) (cd cb : List WSym) :
    ∃ (j : Nat) (e : Bool) (sy : Option WSym),
      j ≤ findBound (storeSyms rs).length r.length rs.length ∧
      RunsTo wProgram j
        (wcfg .cmp wStart (wsk (keySyms r) [] (storeSyms rs) [] cd cb))
        (wcfg .ans ⟨sy, e, decide (r ∈ rs)⟩ (wsk (keySyms r) [] (storeSyms rs) [] cd cb)) :=
  Proofs.Computability.Pds.Store.find_run r rs cd cb

/-- **Append-if-absent.** The store the machine leaves denotes `insertRec`'s list: the table is
**changed**, and it is on the machine's output stack for the next operation to read. -/
theorem insert_run (r : List Tok) (rs : List (List Tok)) (cd cb : List WSym) :
    ∃ (j : Nat) (e : Bool) (sy : Option WSym),
      j ≤ insertBound (storeSyms rs).length r.length rs.length ∧
      RunsTo wProgram j
        (wcfg .cmp wStart (wsk (keySyms r) [] (storeSyms rs) [] cd cb))
        (wcfg .loop ⟨sy, e, decide (r ∈ rs)⟩
          (wsk (keySyms r) [] (storeSyms (insertRec r rs)) [] cd cb)) :=
  Proofs.Computability.Pds.Store.insert_run r rs cd cb

/-- **The candidate loop**: one append-if-absent per candidate record, each reading the table the
last one left. -/
theorem union_run (W : Nat) :
    ∀ (cs rs : List (List Tok)) (ky : List WSym) (w : WSt), (∀ r ∈ rs, r.length ≤ W) →
      (∀ c ∈ cs, c.length ≤ W) → ky.length ≤ W →
      ∃ (j : Nat) (w' : WSt), j ≤ unionBound W rs.length cs.length ∧
        RunsTo wProgram j
          (wcfg .loop w (wsk ky [] (storeSyms rs) [] (storeSyms cs) []))
          (wcfg .over w' (wsk [] [] (storeSyms (insertAllRec cs rs)) [] [] [])) :=
  Proofs.Computability.Pds.Store.union_run W

/-! ## Generating candidates from a frozen table

The expensive half of a saturation round is reading the table. The generation scan reads it
**once**, left to right: every record whose head matches is given a new head and emitted, every
other record is passed over, and the table is put back exactly — so the snapshot the scan read
is still the snapshot when it finishes, and what it produced is on its own stack. There is no
product and no subset enumeration anywhere: the work and the intermediate output are linear in
the table the scan was handed. -/

/-- **The generation operation.** -/
theorem gen_run (W : Nat) (k p : List Tok) (rs : List (List Tok)) (cd : List WSym)
    (hK : k.length ≤ W) (hP : p.length ≤ W) (hW : ∀ r ∈ rs, r.length ≤ W) :
    ∃ (j : Nat) (w' : WSt), j ≤ genBound W k.length p.length rs.length ∧
      RunsTo wProgram j
        (wcfg .gcmp wStart
          (wska (keySyms k) [] (storeSyms rs) [] cd [] [] [] (keySyms p).reverse []))
        (wcfg .gmv w' (wska (keySyms k) [] (storeSyms rs) [] cd []
          (storeSyms (genRecs k p rs).reverse) [] (keySyms p).reverse [])) :=
  Proofs.Computability.Pds.Store.gen_run W k p rs cd hK hP hW

/-- **The handover**: the generated records are moved twice, so their symbols keep their order,
and the new head is dropped — the candidate loop is entered with nothing but the table and the
candidates. -/
theorem genMove_run (ky st cd ou np : List WSym) (w : WSt) :
    ∃ (w' : WSt), RunsTo wProgram (ou.length + 1 + (ou.length + 1) + (np.length + 1))
      (wcfg .gmv w (wska ky [] st [] cd [] ou [] np []))
      (wcfg .loop w' (wsk ky [] st [] (ou ++ cd) [])) :=
  Proofs.Computability.Pds.Store.genMove_run ky st cd ou np w

/-- **One machine round**: generate from the frozen table, hand the candidates over, and union
them in — duplicates suppressed by `insert`. -/
theorem round_run (W : Nat) (k p : List Tok) (rs : List (List Tok))
    (hK : k.length ≤ W) (hP : p.length ≤ W) (hW : ∀ r ∈ rs, r.length ≤ W) :
    ∃ (j : Nat) (w' : WSt), j ≤ roundBound W k.length p.length rs.length ∧
      RunsTo wProgram j
        (wcfg .gcmp wStart
          (wska (keySyms k) [] (storeSyms rs) [] [] [] [] [] (keySyms p).reverse []))
        (wcfg .over w'
          (wsk [] [] (storeSyms (insertAllRec (genRecs k p rs).reverse rs)) [] [] [])) :=
  Proofs.Computability.Pds.Store.round_run W k p rs hK hP hW

/-! ## The operations, on edges

A record **is** an edge's encoding, and that encoding is injective, so the lookup is edge
membership and the append is `insertEdge`. -/

theorem encEdge_inj {e e' : Edge (Nat ⊕ Nat) Nat} (h : encEdge e = encEdge e') : e = e' :=
  Proofs.Computability.Pds.Store.encEdge_inj h

theorem mem_map_encEdge (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    (encEdge e ∈ es.map encEdge) ↔ e ∈ es :=
  Proofs.Computability.Pds.Store.mem_map_encEdge e es

/-- **The lookup, on edges.** -/
theorem find_edge (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat))
    (cd cb : List WSym) :
    ∃ (j : Nat) (b : Bool) (sy : Option WSym),
      j ≤ findBound (edgeStore es).length (encEdge e).length es.length ∧
      RunsTo wProgram j
        (wcfg .cmp wStart (wsk (edgeKey e) [] (edgeStore es) [] cd cb))
        (wcfg .ans ⟨sy, b, decide (e ∈ es)⟩ (wsk (edgeKey e) [] (edgeStore es) [] cd cb)) :=
  Proofs.Computability.Pds.Store.find_edge e es cd cb

/-- **Append-if-absent, on edges.** -/
theorem insert_edge (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat))
    (cd cb : List WSym) :
    ∃ (j : Nat) (b : Bool) (sy : Option WSym),
      j ≤ insertBound (edgeStore es).length (encEdge e).length es.length ∧
      RunsTo wProgram j
        (wcfg .cmp wStart (wsk (edgeKey e) [] (edgeStore es) [] cd cb))
        (wcfg .loop ⟨sy, b, decide (e ∈ es)⟩
          (wsk (edgeKey e) [] (edgeStore (insertEdge e es)) [] cd cb)) :=
  Proofs.Computability.Pds.Store.insert_edge e es cd cb

/-- **The candidate loop, on edges.** -/
theorem union_edges (W : Nat) (cs es : List (Edge (Nat ⊕ Nat) Nat))
    (hes : ∀ x ∈ es, (encEdge x).length ≤ W) (hcs : ∀ x ∈ cs, (encEdge x).length ≤ W) :
    ∃ (j : Nat) (w' : WSt), j ≤ unionBound W es.length cs.length ∧
      RunsTo wProgram j
        (wcfg .loop wStart (wsk [] [] (edgeStore es) [] (edgeStore cs) []))
        (wcfg .over w' (wsk [] [] (edgeStore (insertAll cs es)) [] [] [])) :=
  Proofs.Computability.Pds.Store.union_edges W cs es hes hcs

/-! ## The generation step is the round's own subroutine

A record's head is its edge's source and letter, so matching it **is** `Obligation.edgesFrom` —
the charged core's `edgesFromC` (`Cost.edgesFromC_value_edges`) — and replacing it is the
rehead a rule's conclusion performs. For a rule with one target whose replacement word is one
letter, that is `Saturation.satCandidates` itself. -/

/-- Matching an edge record's head decides the edge's source and letter. -/
theorem edgeHead_prefix (q : Nat ⊕ Nat) (γ : Nat) (e : Edge (Nat ⊕ Nat) Nat) :
    ((edgeHead q γ).isPrefixOf (encEdge e)) = (e.source == q && e.letter == γ) :=
  Proofs.Computability.Pds.Store.edgeHead_prefix q γ e

/-- **The generation step is `edgesFrom` with a rehead.** -/
theorem genRecs_edges (q : Nat ⊕ Nat) (γ : Nat) (src pop : Nat)
    (es : List (Edge (Nat ⊕ Nat) Nat)) :
    genRecs (edgeHead q γ) (edgeHead (Sum.inl src) pop) (es.map encEdge)
      = (genEdges q γ src pop es).map encEdge :=
  Proofs.Computability.Pds.Store.genRecs_edges q γ src pop es

/-- The lead sets of a one-letter word are the obligation lists of the edges reading it. -/
theorem leadSets_single (A : Automaton (Nat ⊕ Nat) Nat) (q : Nat ⊕ Nat) (γ : Nat) :
    leadSets A q [γ] = (Obligation.edgesFrom A q γ).map Edge.targets :=
  Proofs.Computability.Pds.Store.leadSets_single A q γ

/-- **The round's candidates for a one-target, one-letter rule.** -/
theorem satCandidates_single (states : List (Nat ⊕ Nat)) (src pop loc γ : Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) :
    satCandidates states ⟨[⟨src, pop, [⟨loc, [γ]⟩]⟩]⟩ A
      = (Obligation.edgesFrom A (Sum.inl loc) γ).map
          fun e => ⟨Sum.inl src, pop, canon states e.targets⟩ :=
  Proofs.Computability.Pds.Store.satCandidates_single states src pop loc γ A

/-- **What the machine generates is the round's candidate list**, for the rules the step covers,
on a table of canonical obligation lists — which [the validator](../Clause/Thms.lean) decides. -/
theorem genEdges_satCandidates (states : List (Nat ⊕ Nat)) (src pop loc γ : Nat)
    (A : Automaton (Nat ⊕ Nat) Nat)
    (hcanon : ∀ e ∈ A.edges, e.targets = canon states e.targets) :
    genEdges (Sum.inl loc) γ src pop A.edges
      = satCandidates states ⟨[⟨src, pop, [⟨loc, [γ]⟩]⟩]⟩ A :=
  Proofs.Computability.Pds.Store.genEdges_satCandidates states src pop loc γ A hcanon

/-- **One machine round for a one-target, one-letter rule.** The snapshot stays frozen while the
candidates are produced; then they are inserted, duplicates suppressed, and the table the machine
halts with has exactly `Saturation.satStep`'s members. -/
theorem round_edges (W : Nat) (states : List (Nat ⊕ Nat)) (src pop loc γ : Nat)
    (A : Automaton (Nat ⊕ Nat) Nat)
    (hcanon : ∀ e ∈ A.edges, e.targets = canon states e.targets)
    (hW : ∀ e ∈ A.edges, (encEdge e).length ≤ W)
    (hK : (edgeHead (Sum.inl loc) γ).length ≤ W)
    (hP : (edgeHead (Sum.inl src) pop).length ≤ W) :
    ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ roundBound W (edgeHead (Sum.inl loc) γ).length
        (edgeHead (Sum.inl src) pop).length A.edges.length ∧
      RunsTo wProgram j
        (wcfg .gcmp wStart
          (wska (keySyms (edgeHead (Sum.inl loc) γ)) [] (edgeStore A.edges) [] [] [] [] []
            (keySyms (edgeHead (Sum.inl src) pop)).reverse []))
        (wcfg .over w' (wsk [] [] (edgeStore es) [] [] [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (satStep states ⟨[⟨src, pop, [⟨loc, [γ]⟩]⟩]⟩ A).edges) :=
  Proofs.Computability.Pds.Store.round_edges W states src pop loc γ A hcanon hW hK hP

/-! ## The simulation

The table the loop leaves is the saturation round's edge set, **member for member** — which is
all `Saturation`'s theorems use, since `Automaton.Accepts` depends on the edge list only through
membership. -/

theorem insertEdge_mem (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat))
    (x : Edge (Nat ⊕ Nat) Nat) : x ∈ insertEdge e es ↔ (x = e ∨ x ∈ es) :=
  Proofs.Computability.Pds.Store.insertEdge_mem e es x

theorem insertAll_mem (cs es : List (Edge (Nat ⊕ Nat) Nat)) (x : Edge (Nat ⊕ Nat) Nat) :
    x ∈ insertAll cs es ↔ (x ∈ cs ∨ x ∈ es) :=
  Proofs.Computability.Pds.Store.insertAll_mem cs es x

/-- **The table stays duplicate-free**, which is what makes it a set. -/
theorem insertAll_nodup (cs : List (Edge (Nat ⊕ Nat) Nat))
    {es : List (Edge (Nat ⊕ Nat) Nat)} (h : es.Nodup) : (insertAll cs es).Nodup :=
  Proofs.Computability.Pds.Store.insertAll_nodup cs h

/-- **Duplicate suppression**: the candidate list `[e, e]` leaves the same table as `[e]`,
because the second iteration finds the record the first one appended. -/
theorem insertAll_dup (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    insertAll [e, e] es = insertEdge e es :=
  Proofs.Computability.Pds.Store.insertAll_dup e es

/-- **The round, as a set equation**: inserting the round's candidates into the table gives
`Saturation.satStep`'s edges. -/
theorem insertAll_satStep (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (x : Edge (Nat ⊕ Nat) Nat) :
    x ∈ insertAll (satCandidates states sys A) A.edges ↔ x ∈ (satStep states sys A).edges :=
  Proofs.Computability.Pds.Store.insertAll_satStep states sys A x

/-- **The saturation round, on the machine's store.** The loop is run with the round's
candidates on the candidate stack and the automaton's edges as the table; the table it halts
with denotes exactly `satStep`'s edges, stays duplicate-free, and is reached within
`unionBound` transitions — a polynomial in the serialized storage, not in the input length,
because the store is not. -/
theorem satStep_run (W : Nat) (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat)
    (hes : ∀ x ∈ A.edges, (encEdge x).length ≤ W)
    (hcs : ∀ x ∈ satCandidates states sys A, (encEdge x).length ≤ W) :
    ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ unionBound W A.edges.length (satCandidates states sys A).length ∧
      RunsTo wProgram j
        (wcfg .loop wStart
          (wsk [] [] (edgeStore A.edges) [] (edgeStore (satCandidates states sys A)) []))
        (wcfg .over w' (wsk [] [] (edgeStore es) [] [] [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (satStep states sys A).edges) ∧
      (A.edges.Nodup → es.Nodup) :=
  Proofs.Computability.Pds.Store.satStep_run W states sys A hes hcs

/-! ## Against the charged cost model

#7474 charges the round's union one edge at a time. The machine's table is that union, member
for member — so the operation the cost model pays for is the one the machine performs. -/

theorem insertAll_unionC (cmp : Nat) (cs es : List (Edge (Nat ⊕ Nat) Nat))
    (x : Edge (Nat ⊕ Nat) Nat) : x ∈ insertAll cs es ↔ x ∈ (unionC cmp es cs).value :=
  Proofs.Computability.Pds.Store.insertAll_unionC cmp cs es x

end Silmaril.Computability.Pds.Store
