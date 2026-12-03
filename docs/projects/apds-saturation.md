# Saturation for alternating pushdown systems

The reachability sets of an [alternating pushdown system](alternating-pushdown-systems.md)
are regular in the stack, and the standard way to compute them is to represent a set of
configurations by an alternating word automaton over the stack alphabet whose states include
the system's control locations — a *P-automaton* — and then **saturate** it: keep adding
transitions until no rule of the system yields a new one. The construction is Bouajjani,
Esparza and Maler (*Reachability Analysis of Pushdown Automata: Application to
Model-Checking*, CONCUR 1997, LNCS 1243, 135–150), in the alternating form used by Cachat
(*Symbolic Strategy Synthesis for Games on Pushdown Graphs*, ICALP 2002).

[`Saturation.Defs`](../../Silmaril/Computability/Pds/Saturation/Defs.lean) ·
[`Thms`](../../Silmaril/Computability/Pds/Saturation/Thms.lean) ·
[`Examples`](../../Silmaril/Computability/Pds/Saturation/Examples.lean)

This slice builds the automaton, its semantics, an executable saturation round with its
termination and size bounds, and **one** of the two correctness directions. The other is
named exactly below and is not proved. **No complexity claim is made anywhere**, and in
particular the round bound is not a time bound.

## The automaton

An `Edge` is `q --γ--> T`: from `q`, reading `γ`, *every* state of the obligation set `T`
must accept the rest. Obligation sets are `List`s and every statement about them is by
membership, so duplicates and order never matter (`acceptsAll_congr`). `Automaton.Accepts`
is finite-word acceptance — the empty word from a final state, and `γ :: w` from `q` when
some edge out of `q` reading `γ` has all its obligations accept `w` — as an inductive
predicate, so an acceptance is a finite tree.

**Empty obligation sets are explicit.** `Automaton.accepts_of_targets_nil`: an edge with
`targets = []` accepts whatever follows, because the obligation is vacuous. This is the
automaton-side counterpart of the system's rule `⟨p, γ⟩ ↪ ∅`, and the round below produces
exactly such an edge from exactly such a rule
(`mem_satCandidates_of_targets_nil`) — so the two vacuous cases line up rather than
needing a side condition.

## Prefix composition

`Automaton.Leads A q w T` is `q --w--> T`: reading the word `w` from `q` leaves exactly the
obligations `T`. It is defined mutually with `LeadsEach`, which pairs one obligation set with
each state of a list. `leadsEach_iff_forall₂` identifies `LeadsEach` with `List.Forall₂`;
the mutual definition exists only because Lean rejects an inductive nested inside
`List.Forall₂` ("nested inductive datatypes parameters cannot contain local variables"), and
`LeadsEach` is that nesting unrolled. The mutual form costs nothing but the inability to use
the `induction` tactic on these two relations, so every proof here recurses on the **word**
or on a **list** instead, with `cases` for inversion.

Two theorems make `Leads` the prefix composition of the automaton, and they are what the
saturation rule is phrased against:

- `Automaton.accepts_append_of_leads` — **composition**: `q --w--> T` and all of `T`
  accepting `v` give `q` accepting `w ++ v`;
- `Automaton.exists_leads_of_accepts_append` — **factoring**: `q` accepting `w ++ v` gives
  some `T` with `q --w--> T` and all of `T` accepting `v`.

Both are constructive: the assembly of one obligation set per target
(`exists_parts`) is an induction on the target list, with no choice principle.

`leadSets A q w` **computes** all the `T` with `q --w--> T`, by recursion on the word using
`List.sections` for the choice of one obligation set per target, and `mem_leadSets_iff`
proves it computes `Leads` exactly — in both directions.

## The executable round

`satCandidates states s A` is what one round proposes: for every rule
`⟨p, γ⟩ ↪ {⟨p₁,w₁⟩, …, ⟨pₙ,wₙ⟩}` and every choice of obligation sets `Tᵢ` with
`pᵢ --wᵢ--> Tᵢ`, the edge `p --γ--> T₁ ∪ … ∪ Tₙ`. That is the saturation rule.
`mem_satCandidates_iff` characterizes membership exactly, so the executable round and the
rule agree. `satStep` unions the proposals into the edge list and `saturate … n` iterates
it `n` times.

Obligation sets are canonicalized by `canon states`, which filters the ambient state list.
That keeps membership (`mem_canon_iff_of_subset`) and makes every obligation set a **sublist**
of `states`, which is what puts the edges inside the finite candidate universe.

- `length_candidateEdges`: the candidate universe has exactly
  `|states| · |letters| · 2 ^ |states|` edges.
- `length_edges_le`, `length_edges_saturate_le`: **the edge bound** — every round's edge
  list is nodup and inside the universe, so no longer than that.
- `exists_satClosed_saturate`: **the round bound** — within
  `|states| · |letters| · 2 ^ |states|` rounds a round adds nothing, so the automaton is
  saturated. The argument is the obvious one made precise: the edge list grows strictly at
  every round that adds anything (`length_lt_of_mem_not_mem`) and is bounded, so it must
  stop.
- `satClosed_of_satStep_subset`: the bridge from the executable round to the specification
  — a round that adds nothing yields `SatClosed`, the property the correctness theorem is
  stated for.

`SatClosed` asks for the saturated edge **up to the membership of its obligation set**,
which is what lets `canon` canonicalize freely; acceptance only ever reads obligation sets
by membership, so this is not a weakening.

## The correctness direction that is proved

```
theorem accepts_of_reaches (hclosed : SatClosed s A)
    (hedges : ∀ e ∈ A₀.edges, e ∈ A.edges) (hfinal : ∀ q ∈ A₀.final, q ∈ A.final)
    (htarget : ∀ c, tgt c → configSet A₀ c) (h : s.Reaches tgt c) : configSet A c
```

**Completeness**: everything from which the system reaches the target set is accepted by a
saturated automaton. The proof is an induction on the reachability AND-tree. At a leaf the
configuration is in the target set, so the input automaton accepts it and monotonicity
carries that to the saturated one. At a rule node the induction hypothesis gives acceptance
of each `wᵢ ++ rest` from `pᵢ`; factoring turns each into `pᵢ --wᵢ--> Tᵢ` with all of `Tᵢ`
accepting `rest`; `SatClosed` then supplies the edge `p --γ--> ⋃Tᵢ`, and that edge accepts
`γ :: rest`. The empty-rule case needs nothing special: the union of no obligation sets is
empty, and an empty obligation set accepts anything.

`Examples` runs the whole chain on a one-rule system: the round is computed and its single
edge checked by `decide`, a second round is checked to add nothing, `satClosed_saturated`
follows from that check, and `accepts_saturated` is the acceptance obtained from a
reachability proof through `accepts_of_reaches`.

## The exact missing lemma

**Soundness is not proved**: there is no theorem of the form

```
theorem reaches_of_accepts (hA : ∀ n, A = saturate states s A₀ n) (hroots : NoRootTargets A₀)
    (htarget : ∀ c, configSet A₀ c → tgt c) : configSet A c → s.Reaches tgt c
```

— that everything a saturated automaton accepts does reach the target set. This is the
converse of `accepts_of_reaches` and the direction that justifies reading the saturated
automaton as *the* reachability set rather than an over-approximation. What it needs, and
what this slice does not have:

1. **An age-indexed induction.** The standard proof assigns to each edge the round at which
   it was added and inducts on the sum of the ages of the edges used in an acceptance tree,
   peeling the youngest edge and replacing it by the rule and the obligation sets it came
   from. The library has no notion of an edge's age: `satStep` is a plain union, and
   `saturate … n` does not record which round produced which edge. A `satAge` function, or
   an inductive presentation of the saturated edge relation indexed by round, is the missing
   definition.
2. **`NoRootTargets A₀` actually used.** `NoRootTargets` — no edge of the input automaton
   leads into a control root — is defined in `Defs` and used **nowhere**. It is the standard
   hypothesis of the construction and it is what the age induction needs, to know that an
   acceptance tree of the input automaton cannot re-enter a root and so cannot be confused
   with one that uses a saturated edge. It is **not** an invariant of saturation: a rule
   target with an empty replacement word produces an edge into a root, as
   `Examples.saturated` shows. So the hypothesis belongs on `A₀`, and the induction has to
   be arranged around the fact that it fails for the output.
3. **A target-set reading in the other direction.** `accepts_of_reaches` needs
   `tgt c → configSet A₀ c`; soundness needs the converse `configSet A₀ c → tgt c`, i.e.
   that the input automaton denotes the target set *exactly* rather than under-approximating
   it.

Until that exists, the saturated automaton is proved to accept **at least** the
configurations that reach the target set, and nothing bounds it from above.

## What is not claimed, and what a complexity statement would still need

No statement in this topic is about time, space or any complexity class, and the bounds
above must not be read as one:

- `exists_satClosed_saturate` bounds the **number of rounds**. It says nothing about the
  work inside a round — a round calls `leadSets`, which is itself an exponential search
  over the choices of one obligation set per target, and the enumeration is nowhere
  analysed.
- The bounds count **list elements**, not bits. The encoding of a system, an automaton and a
  configuration is not fixed, and `|states|`, `|letters|` and the rule sizes are not related
  to the length of any input word.
- There is **no charged machine semantics**. Nothing connects `satStep`, `saturate` or
  `leadSets` to `Silmaril.Computability.Complexity`, to the clocked TM2 programs of
  `UniformHaltingClock`, or to any cost model at all.

So the chain that would be needed for an EXPTIME statement is still: the pop-one and
bottom-marker normalizations of [the reduction](alternating-pushdown-systems.md); soundness
of saturation above; a cost accounting for a round and for `leadSets`; an encoding with a
size measure; and a simulation of the whole thing by a charged machine. **Each is
outstanding**, and the round bound here is one small input to the third of them.

## Kept separate

The conjunctive and synchronized correspondence stays in
[conjunctive grammars](conjunctive-grammar.md), the pushdown-to-grammar reverse in
[the pushdown topic](pushdown.md), and the state-partitioned alternating automaton in
[the alternating topic](pushdown-alternating.md). Nothing here touches any of them.
