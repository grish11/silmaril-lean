# Theorems imported through TLA+ INSTANCE

Import `Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Thms`.
`importTheorem library registry host path name` imports the certified theorem
`name` of a library module into `host` through the named INSTANCE path `path`,
for example `["I"]` for `I!T` or `["H", "K"]` for `H!K!T`. The result is a
conditional `Claim`: the replayed library assumptions that precede the theorem
are its premises, and the replayed statement is its goal.
`dischargeClaim … premises goal` also compares that claim with host
definitions written by the caller.
[Definitions](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/InstanceTheorems/Defs.lean) ·
[Theorems](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/InstanceTheorems/Thms.lean) ·
[Regressions](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/InstanceTheorems/Examples.lean)

```tla
---- MODULE ImportLib ----
CONSTANT c
ASSUME NonZero == c # 0
THEOREM T == c # 0 BY NonZero
====

---- MODULE Host ----
CONSTANT d
I == INSTANCE ImportLib WITH c <- d
Premise == d # 0
Goal == d # 0
====
```

Here `I!T` is imported as `ASSUME d # 0 PROVE d # 0`, and
`dischargeClaim … ["I"] "T" ["Premise"] "Goal"` succeeds. The import never
becomes the unconditional `d # 0`, and the host is not assumed to satisfy
`d # 0`.

## Reference semantics

- Specifying Systems §17.5.5: for an INSTANCE of `N`, each theorem `T` of `N`
  adds `A₁ ∧ … ∧ Aₖ ⇒ T̄` to the host's theorems, where `Aᵢ` are the
  assumptions of `N` and the bars denote the WITH substitution. The
  instantiation adds no assumption to the host and has no proof obligation
  of its own. §17.6 asserts each `A ⇒ T` of a module as valid.
  [Specifying Systems, §§17.5.5–17.6](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=348)
- TLA+ Version 2 §7.7: `I!Thm` names the imported fact `ASSUME Ā₁, …, Āₖ PROVE T̄`.
  `Āᵢ` can be referred to in the host only if `Aᵢ` is named, as `I!Aᵢ`. A proof
  that uses `I!Thm` must prove the `Āᵢ`. §5.2 requires a Leibniz replacement for
  an operator parameter. A constant replaced by a constant is Leibniz.
  [TLA+ Version 2, §§5.2, 7.7](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=36)
- Pinned SANY creates `I!T` and `I!NonZero` by wrapping only the statement body
  in a substitution node. It attaches no assumption to the theorem and checks
  nothing about assumptions at the INSTANCE.
  [Generator.java, L4942–L5032](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/semantic/Generator.java#L4942-L5032)
- tlapm at `f0757214` erases the instancee's proofs. It adds each assumption as
  a hypothesis of the theorems that follow it, marks the substituted theorem as
  proved elsewhere, and turns a named assumption `I!A` into a definition rather
  than a fact.
  [`localize_axioms`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/module/m_elab.ml#L28-L72) ·
  [`localize`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/module/m_elab.ml#L434-L469) ·
  [`instantiate`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/module/m_elab.ml#L567-L622)

Neither the book nor the tools ask for a proof at the INSTANCE itself. The
obligation moves to every use of the theorem. This slice works the same way.
`importTheorem` produces no host obligation and records no host fact. The
premises stay in the claim, and only a host claim that lists them is accepted.

The premises are the assumptions that precede the theorem, as in tlapm and in
the certificate of the proof profile. A later assumption is not a premise.
`Claim.Valid.weaken` gives the book's form with every assumption of the module.

## Checks

1. **Library certificate.** The library is one standalone module of the
   [constant-level proof profile](tla-proof-front-end.md). `prepareWithView`
   prepares its obligations and returns the projected module they were lowered
   from: every assumption and theorem statement is a nullary definition, as in
   TLA+2 §4.1. `Context.checkExact` must certify the named theorem. The theorem
   must have no local hypotheses. Assumptions are not theorems and cannot be
   imported.
2. **One environment.** The projected module enters the host registry under the
   library's own module name, so binding identities are those of the certified
   obligation. That projection has no ASSUME, and its statements are ordinary
   definitions there. The original library still fails every existing INSTANCE
   profile: the resolver rejects a named ASSUME, and an anonymous one reports
   `instanceAssumption`. No existing profile changes.
3. **Path and replacements.** Each namespace on the path is a named nullary
   INSTANCE. Every namespace after the first must be exported by its module,
   so a LOCAL instance is private. The last INSTANCE must instantiate the
   library. Every WITH target and replacement must be a declared constant,
   explicit or implicit. Replacements compose from the innermost INSTANCE out.
4. **Replay.** The host receives one generated definition per statement,
   `replay:i == P!…!Q!name`, whose name source cannot write. Unnamed
   assumptions use their generated projection names. All of them are resolved,
   level-checked and lowered by the existing INSTANCE replay in one checked host.
5. **Renaming.** `renames` checks that each replayed term is the library term
   with each library constant replaced by its host constant. It accepts rigid
   reads, numerals, Booleans, `BOOLEAN`, equality, membership, the Boolean
   connectives, IF and unbounded quantifiers with equal binder slots, and
   rejects everything else.
6. **Host claims.** `dischargeClaim` lowers the named host definitions in the
   same checked host. The premises must match the imported premises in order and
   number, and the goals must match, compared as expanded terms.

`Import.valid` and `Discharged.valid` are kernel-checked for every
interpretation. `eval_of_renames` shows that a renamed term evaluates like the
library term with each library constant read at its replacement.
`libraryClaim_valid` turns the exact certificate into the library claim.
`Claim.valid_of_renames` carries a valid claim to its renaming: a host
valuation is read as a library valuation that satisfies the library claim.

## Regressions

The parsed regressions accept `I!T` with the premise `Premise` and with the
replayed `I!NonZero` itself. They reject:

- the claim without its premise, a wrong premise (`d # 1`) and a repeated one;
- the assumption `NonZero` imported as a theorem;
- the claim about `d` after the replacement changes to `c <- e`, which accepts the
  claim about `e`;
- a variable, `TRUE` and a defined operator as replacements;
- a theorem proved by `OMITTED`, one with a wrong `BY` and one without a proof;
- an `ASSUME … PROVE` theorem;
- a host that already has a module under the library's name;
- a namespace for another module, `J == INSTANCE Other`, whose `T` is an
  ordinary definition.

An implicit `c <- c` replacement is accepted. A library with an unnamed
assumption, a named one and an assumption after the theorem yields two
premises: an unnamed one and a named one. One premise, the premises in the
other order, or a third premise are rejected.

The nested case `H == INSTANCE Mid WITH e <- d` with
`K == INSTANCE ImportLib WITH c <- e` imports `H!K!T` as
`ASSUME d # 0 PROVE d # 0`. Its origin keeps the library module, both units
and both INSTANCE sites, outermost first. Without its premise it is rejected.
A LOCAL `K` reports `privateInstance`. An assumption in `Mid` is rejected by
the existing INSTANCE check, because §17.5.5 would make it a premise of
`H!K!T` and this slice does not collect it.

The kernel-checked part quotes the replayed `I!NonZero` and `I!T` and the
library goal from the certified obligation. Each replayed formula holds exactly
when `d ≠ 0` in the interpretation. The library goal is `c # 0`, and the
replayed goal is that goal with `c` read at `d`. With its premise the imported
goal holds in every interpretation. Without it, it fails in every
interpretation, at a valuation that gives `d` the value of `0`. An axiom gate
restricts these theorems and `Import.valid`, `Discharged.valid` and
`Claim.Valid.weaken` to `propext`, `Classical.choice` and `Quot.sound`.

## Pinned tools

`tests/semantics/tla-instance-theorems/check.py` builds the regressions.
`--sany` checks that SANY `bc1b506b` accepts the three library modules and six
host modules without warnings. It also checks that `Premise`, `Goal`,
`ReplayedPremise == I!NonZero`, `ReplayedGoal == I!T` and the nested
`H!K!T` have constant level. `--tlapm` downloads TLAPS `1.6.0-pre`
([`f0757214`](https://github.com/tlaplus/tlapm/tree/f0757214c0dc34f8a5ad952481c294853738c09d),
x86-64 Linux archive SHA-256
`48bf961665547bb6789b73a494a5b1d692003c59cce3a8a8ee0e5171c59e1314`). It checks
12 theorems that cite the imported fact.

- TLAPS proves `ASSUME d # 0 PROVE d # 0 BY I!T`, `d # 0 => d # 0 BY I!T`,
  the nested `ASSUME d # 0 PROVE d # 0 BY H!K!T`, and, with an opaque
  `CONSTANT P(_)` library, `ASSUME Q(d) PROVE Q(d) /\ Q(d) BY L!Lifted`.
- It fails `d # 0 BY I!T` with and without `ONLY`, `d # 0 OBVIOUS`, the nested
  unconditional form, `Q(d) /\ Q(d) BY L!Lifted` with and without `ONLY`, and
  the claim about another constant `z` from the premise about `d`.
- Citing the instantiated assumption, `d # 0 BY I!NonZero`, adds an obligation
  that the cited formula holds. That obligation fails, so an instantiated
  assumption is not a host fact.
- The host with only `I == INSTANCE ImportLib WITH c <- d` has no obligations,
  and TLAPS does not recheck the library's proof.

tlapm marks the cited-formula obligation trivial when an earlier theorem of
the module states the same formula, even a theorem that failed. The harness
therefore keeps the assumption citation in its own module. The cause is
inferred from the obligation contexts and has not been confirmed in the source.

```sh
lake build --wfail +Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Examples
python3 -I tests/semantics/tla-instance-theorems/check.py --sany --tlapm
```

`--sany` needs a JDK and Ant. Like the other `--sany` and TLAPS comparisons it
is manual and outside CI. CI builds the Lean regressions.

## Limits

- Parameterized, anonymous and LET INSTANCE, operator, expression and variable
  replacements, and nonconstant libraries are outside the slice.
- The library must be a standalone module of the proof profile, with no
  EXTENDS. Its theorem must be certified and have no local hypotheses.
- An intermediate module on a nested path cannot have assumptions.
- The host claim is matched exactly. The slice does not certify a host proof
  that discharges the premises from host assumptions, cites `I!T` in a `BY`, or
  combines it with other facts. That needs the proof profile to resolve
  INSTANCE in its own module. [Backlog rows 12 and 13](tla-semantic-coverage.md#dependency-ordered-backlog)
- `renames` covers the expression forms listed above. Collection, CASE, CHOOSE,
  bounded quantifiers and external operators are rejected.
