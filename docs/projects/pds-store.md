# A mutable work store: the saturation table on a machine

[The validator](pds-validator.md) decides `Checker.valid` and hands its successor the encoding
intact. Every pass in it **reads**. Saturation does not read — it *accumulates*, and the table it
accumulates is exponentially large in the input. This topic is the store that holds it, as a real
`Turing.FinTM2`, with a verified lookup, a verified append-if-absent, a loop that runs the append
once per candidate, and a simulation theorem against
[`Saturation`](../../Silmaril/Computability/Pds/Saturation/Defs.lean)'s set model.

## The representation

A **record** is a token string: for the table, `Encode.encEdge e`, the encoding of one automaton
edge — the same encoding the checker and the validator already use. The store is a stack of
records, each terminated by a separator:

```lean
inductive WSym | sep | tok (t : Tok)

recSyms   r  = r.map .tok ++ [.sep]          -- one record
storeSyms rs = rs.flatMap recSyms            -- the store
keySyms   r  = r.map .tok                    -- the key: no terminator, so running out ends it
edgeStore es = storeSyms (es.map encEdge)    -- the table, as edges
```

**Nothing is a unary tally.** An edge's encoding is its source, its letter and its obligation
list, each a unary index *below the state count*, so a record is polynomial in the query; what a
saturation grows is the **number** of records, so the store's length is what goes exponential,
never the height of a counter. Six stacks (`key`, `kbk`, `str`, `sbk`, `cand`, `cbk`), fifteen
labels, and a twenty-four-value state register.

The one design fact that makes this cheap: a `TM2.Stmt` is a whole statement tree executed in
**one** label-to-light transition, so a single transition can pop one stack, compare its symbol
with one popped from another, and push onto two more. Comparing two stacks' heads is one
transition, not a protocol.

## The reusable layer

Five statement shapes, each proved once and instantiated at several labels — this is what a
later operation reuses instead of a new traversal template:

| shape | what it does | cost |
| --- | --- | --- |
| `xfer src dst self cont upd` | move a stack onto another, reversing it | `|src| + 1` |
| `xfer2 src d₁ d₂ …` | the same onto **two** stacks — how a record is appended while the key is kept | `|src| + 1` |
| `drain src self cont` | drop a stack | `|src| + 1` |
| `scanRec src dst …` | move one separator-terminated record | `|record| + 1` |
| `cmp`/`srd`/`kend`/`skip` | the lockstep comparison of the key against one record | 2 per symbol pair |

`xfer_run`, `xfer2_run`, `drain_run` are stated over an **arbitrary** stack function
`s : WStk → List WSym` with `Function.update` describing the result, so they frame over whatever
else a machine keeps — which is the part that usually breaks when an operation is embedded in a
bigger machine.

## The operations

```lean
find_run   : key's membership in the state's `hit`, store and key back exactly as they were
insert_run : the store afterwards is `storeSyms (insertRec r rs)` — the table changed
union_run  : one insert per candidate record, each reading the table the last one left
```

The calling convention is: key on `key`, table on `str`, the three backup stacks empty — and
every operation leaves them empty again, which is what lets them compose. The bounds are
polynomials in **the storage the operation is handed**, not in the input length (the store is not
a function of the input length, which is the whole point):

```
recCost    nr nk = 3 * nr + 3 * nk + 5                       -- one record, compared and put back
findBound  S K N = 4 * S + N * (3 * K + 5) + K + 4           -- S store symbols, N records, key K
insertBound      = findBound + (2 * K + 4)                   -- the separator and the key, twice
stepBound        = insertBound + (3 * W + 4)                 -- one loop iteration, records ≤ W
unionBound W N M = M * stepBound ((N + M) * (W + 1)) W (N + M) + (W + 3)
```

## On edges, and the simulation

`encEdge` is injective (it decodes: `Encode.decEdge_encEdge`), so the machine's record operations
**are** edge operations, and the loop's table is the saturation round's edge set:

```lean
find_edge   : hit = decide (e ∈ es)
insert_edge : the store denotes `insertEdge e es`
union_edges : the store denotes `insertAll cs es`

insertAll_mem      : x ∈ insertAll cs es ↔ x ∈ cs ∨ x ∈ es
insertAll_nodup    : es.Nodup → (insertAll cs es).Nodup
insertAll_satStep  : x ∈ insertAll (satCandidates states sys A) A.edges ↔ x ∈ (satStep states sys A).edges
satStep_run        : the machine run, the table it halts with, and that equivalence together
insertAll_unionC   : x ∈ insertAll cs es ↔ x ∈ (Cost.unionC cmp es cs).value
```

`satStep_run` is the simulation theorem: run the loop with the round's candidates on the
candidate stack and the automaton's edges as the table, and the table the machine halts with
denotes exactly `Saturation.satStep`'s edges, duplicate-free, within `unionBound` transitions.
Membership is the right level: the model's `Automaton.Accepts` depends on the edge list only
through membership, and the loop's list order is the reverse of `List.union`'s. `insertAll_unionC`
is the same statement against [the charged cost model](pds-charged-cost.md): the operation the
cost model pays for is the one the machine performs.

## Computed

[`Examples`](../../Silmaril/Computability/Pds/Store/Examples.lean) runs the real `Turing.TM2`
step function in the kernel on the records a round **actually derives** —
`satCandidates states sys A₀` for a two-rule system, encoded with `encEdge`:

| run | transitions | result |
| --- | --- | --- |
| lookup of a record that is there (one-record table) | 25 | `hit`, key and table intact |
| lookup in an empty table | 5 | miss, intact |
| lookup against two records, neither the key | 58 | miss, both restored |
| the round's two candidates into an empty table | 122 | the table is `insertAll`'s, 16 symbols |
| the candidate list `[e, e]` | 84 | **one** record (6 symbols) |
| a candidate already in the table | 47 | table untouched |

`[e, e]` is the case the store exists for: the second iteration looks the record up in the table
the first iteration appended it to, finds it, and appends nothing. The bounds hold with room —
`findBound = 53` against 25 actual, `unionBound 12 1 2 = 741` against 122 — and the table is
`satStep`'s edge set member for member while **differing from it as a list**, which the examples
also check.

## The handoff this does not perform

The store machine is a separate `FinTM2` from the validator's. Composing them is not a theorem
away; here is exactly what it needs, so the next slice can be scoped honestly:

1. **One stack set.** The validator is over `Stk` (`inp`, `out`, `ctr d`) with alphabet `alph`;
   the store is over `WStk` with alphabet `wAlph`. A combined machine needs `K := Stk ⊕ WStk`
   (or a new `Stk` constructor family), `Γ := Sum.elim alph wAlph`, `Λ := QLbl ⊕ WLbl` and a
   paired state register `St × WSt`.
2. **A generic transport.** A map taking `TM2.Stmt Γ₁ Λ₁ σ₁` to a statement of the combined
   machine, with a step-for-step run simulation. [The list stage](pds-list-stage.md) has the
   label half of this (a label-lifting construction with a run simulation); the stack-set and
   state-register halves are not written. Every operation above is already framed over the
   stacks it does not touch, which is the hypothesis such a transport needs.
3. **A seeding pass.** [`Thms.clReady`](pds-validator.md) leaves the encoding intact on the
   validator's input stack. Turning that into a store means reading the encoded edges with the
   clause topic's traversal and writing one record per edge — a traversal plus a record writer
   (`xfer2`'s shape). Not built.

## What this is, and what it is not

A `Turing.FinTM2` with a mutable table of serialized records, a verified lookup and
append-if-absent, a candidate loop that retains the changed table across operations, explicit
polynomial-in-storage transition bounds, and a simulation theorem against the saturation set
model and the charged cost model.

**Not** claimed:

1. **The round's candidates are not computed by the machine.** `satCandidates` is a Lean
   function here, and the loop is handed its output on the candidate stack. The union half of
   the round is on the machine; the candidate-generation half (the `leadSets` cross product) is
   not.
2. **No saturation loop, no fixed point, no reachability checker.** One round's union, not
   `saturateFix`; nothing here decides acceptance.
3. **No complexity-class statement.** No EXPTIME claim. The bounds are polynomials in the
   *storage handed to an operation*, which is the honest form of the resource argument — a
   saturation's storage is exponential in the input, and nothing above hides that in a Lean
   computation: the machine's work is its transitions.
