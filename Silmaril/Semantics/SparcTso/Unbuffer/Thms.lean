module

public import Silmaril.Semantics.SparcTso.Unbuffer.Defs
public import Silmaril.Semantics.SparcTso.Buffered.Thms
import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Recovery
import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Counterexample
import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Lemma41

/-!
# SPARC TSO: recovering `P_PO` from `P_TSO` by `U`

Kavanagh–Brookes (arXiv:1711.00931v4) §4.1. Proofs are in
`Silmaril.Proofs.Semantics.SparcTso.Unbuffer`.

* `U(P_TSO(p)) = P_PO(p)` up to isomorphism (`Cmd.unbuffer_ptso_iff`), for finite
  and infinite pomsets. The inclusion `⊆` holds for every buffer and every
  phrase (`VExp.unbuffer_pt`, `BExp.unbuffer_pt`, `Cmd.unbuffer_pt`). For `⊇`, each
  phrase flushes its whole buffer right after it runs (`Cmd.exists_ptso_unbuffer`).
* `U` deletes no infinite part: a `P_T` pomset whose `U`-image is finite is finite
  (`Cmd.finite_of_finite_unbuffer`). `U` therefore commutes with `;`, whose
  right operand is dropped exactly when the left one is infinite.
* Lemma 4.1 holds for finite pomsets (`Lemma41.wellBalanced_of_finite`). Every
  finite `P ∈ P_TSO(p)` has an `ω`: an order isomorphism from its buffer writes
  to its global writes that preserves `(location, value)` and puts each buffer write
  below its global write. The proof carries a pairing of the initial buffer and the
  buffer writes with the global writes and the final buffer through every clause.
  This includes flushes, fork/join, `;` with a finite left operand and finite loop
  unrollings. A finite pomset never comes from `I^ω`.
* As printed, Lemma 4.1 fails for infinite pomsets. `I^ω_L(b,c)` pairs every
  infinite unrolling with the empty buffer, so writes still buffered when the loop
  starts are dropped. `x := v; while true do skip` has an infinite `P_TSO` pomset
  with a buffer write `x̄ := v` and no global write, so it has no `ω`
  (`Lemma41.exists_ptso_not_wellBalanced`).
-/

public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

open Pomset

/-- `U(P_T_L(e)) ⊆ P_PO(e)` up to isomorphism, for every buffer `L`. -/
theorem VExp.unbuffer_pt (e : VExp Loc Val) {L L' : Buf Loc Val} {P : TPomset Loc Val}
    {v : Val} (h : (P, v, L') ∈ e.pt L) : ∃ Q, (Q, v) ∈ e.ppo ∧ Nonempty (Iso (unbuffer P) Q) :=
  (Proofs.Semantics.SparcTso.Unbuffer.vexp_pt_sound e h).2

/-- `U(P_T_L(b)) ⊆ P_PO(b)` up to isomorphism, for every buffer `L`. -/
theorem BExp.unbuffer_pt (b : BExp Loc Val) {L L' : Buf Loc Val} {P : TPomset Loc Val}
    {t : Bool} (h : (P, t, L') ∈ b.pt L) :
    ∃ Q, (Q, t) ∈ b.ppo ∧ Nonempty (Iso (unbuffer P) Q) :=
  (Proofs.Semantics.SparcTso.Unbuffer.bexp_pt_sound b h).2

/-- `U(P_T_L(c)) ⊆ P_PO(c)` up to isomorphism, for every buffer `L`. -/
theorem Cmd.unbuffer_pt (c : Cmd Loc Val) {L L' : Buf Loc Val} {P : TPomset Loc Val}
    (h : (P, L') ∈ c.pt L) : ∃ Q ∈ c.ppo, Nonempty (Iso (unbuffer P) Q) :=
  (Proofs.Semantics.SparcTso.Unbuffer.cmd_pt_sound c h).2

/-- A `P_T` pomset is finite when its underlying program order is. -/
theorem Cmd.finite_of_finite_unbuffer (c : Cmd Loc Val) {L L' : Buf Loc Val}
    {P : TPomset Loc Val} (h : (P, L') ∈ c.pt L) (hU : Finite (unbuffer P).E) : Finite P.E :=
  (Proofs.Semantics.SparcTso.Unbuffer.cmd_pt_sound c h).1 hU

/-- `U(P_TSO(p)) ⊆ P_PO(p)` up to isomorphism. -/
theorem Cmd.unbuffer_ptso {p : Cmd Loc Val} {P : TPomset Loc Val} (h : P ∈ p.ptso) :
    ∃ Q ∈ p.ppo, Nonempty (Iso (unbuffer P) Q) :=
  p.unbuffer_pt h

/-- `P_PO(p) ⊆ U(P_TSO(p))` up to isomorphism: flush every buffer write at once. -/
theorem Cmd.exists_ptso_unbuffer {p : Cmd Loc Val} {Q : TPomset Loc Val} (h : Q ∈ p.ppo) :
    ∃ P ∈ p.ptso, Nonempty (Iso (unbuffer P) Q) :=
  let ⟨P, hP, _, e⟩ := Proofs.Semantics.SparcTso.Unbuffer.cmd_complete p h
  ⟨P, hP, e⟩

/-- `U(P_TSO(p)) = P_PO(p)`, both sides taken up to isomorphism. -/
theorem Cmd.unbuffer_ptso_iff (p : Cmd Loc Val) (Q : TPomset Loc Val) :
    (∃ P ∈ p.ptso, Nonempty (Iso (unbuffer P) Q)) ↔ ∃ Q' ∈ p.ppo, Nonempty (Iso Q Q') :=
  Proofs.Semantics.SparcTso.Unbuffer.unbuffer_ptso_iff p Q

/-- Lemma 4.1 for finite pomsets: every finite `P ∈ P_TSO(p)` is well-balanced. -/
theorem Lemma41.wellBalanced_of_finite {p : Cmd Loc Val} {P : TPomset Loc Val}
    (h : P ∈ p.ptso) (hf : Finite P.E) : WellBalanced P :=
  Proofs.Semantics.SparcTso.Unbuffer.wellBalanced_of_finite p h hf

/-- Lemma 4.1 as printed fails for infinite pomsets: `x := v; while true do skip`
has an infinite `P_TSO` pomset that buffers `x̄ := v`, never flushes it, and has
no `ω`. -/
theorem Lemma41.exists_ptso_not_wellBalanced (x : Loc) (v : Val) :
    ∃ P ∈ (Cmd.seq (.assign x (.val v)) (.whileDo (.lit true) .skip) : Cmd Loc Val).ptso,
      ¬ Finite P.E ∧ ¬ WellBalanced P :=
  ⟨_, Proofs.Semantics.SparcTso.Unbuffer.witness_mem x v,
    fun hf => Proofs.Semantics.SparcTso.Unbuffer.witness_not_wellBalanced x v
      (wellBalanced_of_finite (Proofs.Semantics.SparcTso.Unbuffer.witness_mem x v) hf),
    Proofs.Semantics.SparcTso.Unbuffer.witness_not_wellBalanced x v⟩

end Silmaril.Semantics.SparcTso
