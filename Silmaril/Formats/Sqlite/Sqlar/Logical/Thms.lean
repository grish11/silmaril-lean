module

public import Silmaril.Formats.Sqlite.Sqlar.Logical.Spec
public import Silmaril.Formats.Sqlite.Sqlar.Logical.Eval
public import Silmaril.Formats.Sqlite.Sqlar.Logical.Indexed
import Silmaril.Proofs.Formats.Sqlite.Sqlar.Logical.Backend
import Silmaril.Proofs.Formats.Sqlite.Sqlar.Logical.Indexed
import Silmaril.Proofs.Formats.Sqlite.Sqlar.Logical.Core
import Silmaril.Proofs.Formats.Sqlite.Sqlar.Logical.World

public section
namespace Silmaril.Formats.Sqlite.Sqlar.Logical

theorem decode_iff (sz : Int) (d : Data) (c : Content) :
    decode sz d = some c ↔ Payload sz d c :=
  Proofs.Formats.Sqlite.Sqlar.Logical.decode_iff sz d c

theorem readRows_iff (rs : List Row) (es : List Entry) :
    readRows rs = some es ↔ Reads rs es :=
  Proofs.Formats.Sqlite.Sqlar.Logical.readRows_iff rs es

namespace Facts

theorem Equiv.subset {a b : Facts} (h : a.Equiv b) : a.Subset b :=
  fun f => (h f).mp

theorem Equiv.eq {a b : Facts} (h : a.Equiv b) : a = b :=
  funext fun f => propext (h f)

theorem equiv_iff {a b : Facts} : a.Equiv b ↔ a.Subset b ∧ b.Subset a :=
  ⟨fun h => ⟨h.subset, fun f => (h f).mpr⟩, fun h f => ⟨h.1 f, h.2 f⟩⟩

theorem consistent_subset {a b : Facts} (sub : a.Subset b)
    (ok : b.Consistent) : a.Consistent :=
  Proofs.Formats.Sqlite.Sqlar.Logical.consistent_subset sub ok

theorem union_consistent {a b : Facts} {w : World}
    (ha : a.Subset w.has) (hb : b.Subset w.has) : (a.union b).Consistent :=
  consistent_subset (fun f h => h.elim (ha f) (hb f)) w.consistent

/-- Two sets of facts have a common consistent extension exactly when their union is consistent. -/
theorem compatible_iff (a b : Facts) :
    (a.union b).Consistent ↔ ∃ w : World, a.Subset w.has ∧ b.Subset w.has :=
  ⟨fun ok => ⟨⟨_, ok⟩, fun _ => Or.inl, fun _ => Or.inr⟩,
    fun ⟨_, ha, hb⟩ => union_consistent ha hb⟩

end Facts

theorem stable_consistent {a : Facts} {steps : Nat} {v : Fin (steps + 1) → View}
    (h : Stable a v) : a.Consistent :=
  Proofs.Formats.Sqlite.Sqlar.Logical.stable_consistent h

theorem observations_facts (o : Observations) (f : Fact) :
    facts o f ↔ match f with
      | .complete xs => o.archive = xs
      | .present p n => (p, n) ∈ o.present
      | .vacant r => r ∈ o.vacant
      | .reserved r => r ∈ o.reserved :=
  Proofs.Formats.Sqlite.Sqlar.Logical.observations_facts o f

variable {α β : Type} [Observer α] [Observer β]

/-- Includes all diagnostics. The world itself need not provide a decision procedure. -/
theorem evalWith_iff (l : Limits) (q : Request) {o : α} {w : World}
    (exactFacts : Lawful o w) (out : Result) : evalWith l q o = out ↔ Spec l q w out := by
  rw [Spec, ← Facts.Equiv.eq exactFacts]
  exact Proofs.Formats.Sqlite.Sqlar.Logical.rules_iff l q o out

theorem checkWith_iff (l : Limits) (q : Request) {o : α} {w : World}
    (exactFacts : Lawful o w) (out : Result) : checkWith l q o out = true ↔ Spec l q w out := by
  simp only [checkWith, decide_eq_true_eq, evalWith_iff l q exactFacts]

theorem eval_iff (l : Limits) (q : Request) (o : Observations) (hc : (facts o).Consistent)
    (out : Result) : eval l q o = out ↔ Spec l q (o.world hc) out :=
  evalWith_iff l q (fun _ => Iff.rfl) out

theorem check_iff (l : Limits) (q : Request) (o : Observations) (hc : (facts o).Consistent)
    (out : Result) : check l q o out = true ↔ Spec l q (o.world hc) out :=
  checkWith_iff l q (fun _ => Iff.rfl) out

/-- Existence for arbitrary worlds does not require an implementation. -/
theorem spec_total (l : Limits) (q : Request) (w : World) : ∃ out, Spec l q w out :=
  Proofs.Formats.Sqlite.Sqlar.Logical.spec_total l q w

theorem success_complete {l : Limits} {q : Request} {w : World} {v : Value}
    (h : Spec l q w (.ok v)) : ∃ xs, w.has (.complete xs) := by
  cases h with
  | accepted _ hx _ _ _ _ _ => exact ⟨_, hx⟩

theorem deterministic {l : Limits} {q : Request} {w : World} {a b : Result}
    (ha : Spec l q w a) (hb : Spec l q w b) : a = b :=
  Proofs.Formats.Sqlite.Sqlar.Logical.deterministic ha hb

theorem swap_observer (l : Limits) (q : Request) {a : α} {b : β} {w : World}
    (ha : Lawful a w) (hb : Lawful b w) : evalWith l q a = evalWith l q b :=
  (evalWith_iff l q ha _).mpr ((evalWith_iff l q hb _).mp rfl)

/-- Success requires a complete archive and, for each extraction root, explicit vacancy.
A consistent extension preserves both. There is no monotonicity assertion for errors. -/
theorem success_mono {l : Limits} {q : Request} {u w : World} {v : Value}
    (sub : u.has.Subset w.has) (ok : Spec l q u (.ok v)) : Spec l q w (.ok v) :=
  Proofs.Formats.Sqlite.Sqlar.Logical.success_mono sub ok

theorem subobserver_sound {l : Limits} {q : Request} {o : α} {w : World} {v : Value}
    (sub : (facts o).Subset w.has) (ok : evalWith l q o = .ok v) : Spec l q w (.ok v) :=
  Proofs.Formats.Sqlite.Sqlar.Logical.success_mono sub
    ((Proofs.Formats.Sqlite.Sqlar.Logical.rules_iff ..).mp ok)

/-- Listing, removal and previews cannot depend on filesystem evidence. -/
theorem archive_suffices (l : Limits) (q : Request) {a : α} {b : β}
    (same : Observer.completeArchive? a = Observer.completeArchive? b)
    (skip : q.op ≠ .extract ∨ q.dryrun = true) : evalWith l q a = evalWith l q b :=
  Proofs.Formats.Sqlite.Sqlar.Logical.archive_suffices l q same skip

theorem extract_vacant {l : Limits} {q : Request} {w : World} {names : List String}
    {writes : Filesystem} (h : Spec l q w (.ok (.extracted names writes)))
    {p : String} {n : Node} (hp : (p, n) ∈ writes) : w.has (.vacant (top p)) :=
  Proofs.Formats.Sqlite.Sqlar.Logical.extract_vacant h hp

/-- Host interpretation requires lifetime validity in addition to semantic soundness. -/
theorem extract_fresh {l : Limits} {q : Request} {o : α} {w : World} {steps : Nat}
    {v : Fin (steps + 1) → View} (sub : (facts o).Subset w.has) (valid : Stable w.has v)
    {names : List String} {writes : Filesystem} (h : evalWith l q o = .ok (.extracted names writes))
    {p : String} {n : Node} (hp : (p, n) ∈ writes) (t : Fin (steps + 1)) :
    (v t).fs (top p) = none ∧ (v t).reserved (top p) = false ∧
      ∀ s, top s = top p → (v t).fs s = none := by
  obtain ⟨absent, free⟩ := valid.vacant t _ (extract_vacant (subobserver_sound sub h) hp)
  exact ⟨absent, free, fun s hs => valid.roots t s (hs ▸ absent)⟩

theorem within_unlimited (q : Request) (xs : List Row) : WithinRows unlimited q xs := by
  simp [WithinRows, PathFits, Fits, unlimited]
  intro r _
  cases h : r.data <;> simp [PayloadFits, PathFits, Fits, unlimited, h]

theorem limit_iff (l : Limits) (q : Request) (w : World) :
    Spec l q w (.error .limit) ↔
      q.op.adds = false ∧ ∃ xs, w.has (.complete xs) ∧ ¬WithinRows l q xs :=
  Proofs.Formats.Sqlite.Sqlar.Logical.limit_iff l q w.has

theorem unlimited_no_limit (q : Request) (o : α) : evalWith unlimited q o ≠ .error .limit := by
  rw [ne_eq, Proofs.Formats.Sqlite.Sqlar.Logical.rules_iff, Proofs.Formats.Sqlite.Sqlar.Logical.limit_iff]
  exact fun ⟨_, xs, _, hn⟩ => hn (within_unlimited q xs)

theorem relaxes_unlimited (l : Limits) : Relaxes l unlimited := by
  intro k n _
  rfl

theorem within_mono {l k : Limits} (h : Relaxes l k) {q : Request} {xs : List Row}
    (p : WithinRows l q xs) : WithinRows k q xs :=
  Proofs.Formats.Sqlite.Sqlar.Logical.within_mono h p

/-- Pointwise cap relaxation at a fixed world preserves all non-limit outcomes. -/
theorem spec_relax {l k : Limits} {q : Request} {w : World} {out : Result}
    (h : Relaxes l k) (s : Spec l q w out) (hn : out ≠ .error .limit) : Spec k q w out :=
  Proofs.Formats.Sqlite.Sqlar.Logical.rules_relax h s hn

theorem eval_relax {l k : Limits} (h : Relaxes l k) (q : Request) (o : α)
    (hn : evalWith l q o ≠ .error .limit) : evalWith k q o = evalWith l q o :=
  (Proofs.Formats.Sqlite.Sqlar.Logical.rules_iff ..).mpr (Proofs.Formats.Sqlite.Sqlar.Logical.rules_relax h
    ((Proofs.Formats.Sqlite.Sqlar.Logical.rules_iff ..).mp rfl) hn)

theorem supported_path (s : String) :
    relative s ↔ safePath s ∧ PathFits supported s :=
  Proofs.Formats.Sqlite.Sqlar.Logical.supported_path s

/-- Within the adapter's logical caps, row admission agrees with the existing model. -/
theorem supported_member_iff {q : Request} {o : Observations} (bounds : Within supported q o) {r : Row}
    (mem : r ∈ o.archive) (c : Content) : shape r ∧ Payload r.sz r.data c ↔ Valid r c :=
  Proofs.Formats.Sqlite.Sqlar.Logical.supported_member_iff bounds mem c

theorem picks_eq_selected (q : Request) (m : Member) :
    picks q m.row = selected q m := rfl

theorem pathNode_eq_member (m : Member) :
    Entry.pathNode ⟨m.row, m.content⟩ = (m.name, m.node) := rfl

/-! ### Algorithm contracts and command refinement -/

variable {γ : Type} [Backend γ]

theorem inflateRef_iff (p : Packed) (a : Option ByteArray) :
    inflateRef p = a ↔ Verdict p a :=
  Proofs.Formats.Sqlite.Sqlar.Logical.inflateRef_iff p a

theorem reference_correct (l : Limits) : Backend.Correct Reference.leanZlib l :=
  Proofs.Formats.Sqlite.Sqlar.Logical.reference_correct l

theorem capped_sound {b : γ} (h : Backend.Sound b) (k : Nat) : Backend.Sound (Capped.mk b k) :=
  Proofs.Formats.Sqlite.Sqlar.Logical.capped_sound h k

theorem capped_correct {b : γ} {l : Limits} (h : Backend.Correct b l) (k : Nat)
    (cap : ∀ n, Fits l .packedBytes n → n ≤ k) : Backend.Correct (Capped.mk b k) l :=
  Proofs.Formats.Sqlite.Sqlar.Logical.capped_correct h k cap

theorem inflate_iff {b : γ} {l : Limits} (h : Backend.Correct b l) (p : Packed)
    (fits : Fits l .packedBytes p.stored.size) (a : Option ByteArray) :
    Backend.inflate b p = .ok a ↔ Verdict p a := by
  obtain ⟨ans, done⟩ := h.complete p fits
  have same := (inflateRef_iff p ans).mpr (h.sound p ans done)
  simp only [done, Except.ok.injEq, ← same, inflateRef_iff]

/-- A refusal can only originate at a specific shorter BLOB after preflight. -/
theorem evalUsing_refines {b : γ} (sound : Backend.Sound b) (l : Limits) (q : Request) (o : α) :
    evalUsing b l q o = .ok (evalWith l q o) ∨
      ∃ why xs r p, evalUsing b l q o = .error why ∧ preflight l q o = .ok xs ∧
        r ∈ xs ∧ packed? r = some p ∧ Backend.inflate b p = .error why :=
  Proofs.Formats.Sqlite.Sqlar.Logical.evalUsing_refines sound l q o

/-- A completed decision includes any logical error. Refusals make no such claim. -/
theorem evalUsing_sound {b : γ} {l : Limits} {q : Request} {o : α} {w : World} {out : Result}
    (sound : Backend.Sound b) (agree : Lawful o w) (done : evalUsing b l q o = .ok out) :
    Spec l q w out :=
  (evalWith_iff l q agree out).mp (Proofs.Formats.Sqlite.Sqlar.Logical.evalUsing_agrees sound done)

theorem evalUsing_subobserver {b : γ} {l : Limits} {q : Request} {o : α} {w : World} {v : Value}
    (sound : Backend.Sound b) (sub : (facts o).Subset w.has)
    (ok : evalUsing b l q o = .ok (.ok v)) : Spec l q w (.ok v) :=
  subobserver_sound sub (Proofs.Formats.Sqlite.Sqlar.Logical.evalUsing_agrees sound ok)

/-- Coverage of this invocation suffices even if the backend refuses on other archives. -/
theorem evalUsing_of_handles {b : γ} (sound : Backend.Sound b) (l : Limits)
    (q : Request) (o : α) (cover : ∀ xs, preflight l q o = .ok xs → Backend.Handles b xs) :
    evalUsing b l q o = .ok (evalWith l q o) :=
  Proofs.Formats.Sqlite.Sqlar.Logical.evalUsing_of_handles sound l q o cover

/-- A partial implementation realizes this specified success if it handles
the packed members of the admitted archive. -/
theorem evalUsing_preserves {b : γ} {l : Limits} {q : Request} {o : α} {w : World} {v : Value}
    (sound : Backend.Sound b) (agree : Lawful o w)
    (cover : ∀ xs, preflight l q o = .ok xs → Backend.Handles b xs)
    (ok : Spec l q w (.ok v)) : evalUsing b l q o = .ok (.ok v) := by
  rw [evalUsing_of_handles sound l q o cover, (evalWith_iff l q agree _).mpr ok]

theorem evalUsing_correct {b : γ} {l : Limits} (h : Backend.Correct b l)
    (q : Request) (o : α) : evalUsing b l q o = .ok (evalWith l q o) :=
  Proofs.Formats.Sqlite.Sqlar.Logical.evalUsing_correct h q o

theorem evalUsing_iff {b : γ} {l : Limits} (h : Backend.Correct b l) (q : Request)
    {o : α} {w : World} (agree : Lawful o w) (out : Result) :
    evalUsing b l q o = .ok out ↔ Spec l q w out := by
  rw [evalUsing_correct h, Except.ok.injEq, evalWith_iff l q agree]

/-! ### Observation granularity -/

theorem indexed_complete (i : Indexed) (xs : List Row) :
    facts i (.complete xs) ↔ i.completeCount? = some xs.length ∧
      ∀ j < xs.length, i.member? j = xs[j]? :=
  Proofs.Formats.Sqlite.Sqlar.Logical.indexed_complete i xs

theorem snapshot_adequate (o : Observations) : (Indexed.ofSnapshot o).Adequate o :=
  Proofs.Formats.Sqlite.Sqlar.Logical.snapshot_adequate o

theorem indexed_facts {i : Indexed} {o : Observations} (h : i.Adequate o) :
    (facts i).Equiv (facts o) :=
  Proofs.Formats.Sqlite.Sqlar.Logical.indexed_facts h

/-- Even a backend-local refusal is preserved when the same backend sees identical inputs. -/
theorem indexed_evalUsing (b : γ) {i : Indexed} {o : Observations} (h : i.Adequate o)
    (l : Limits) (q : Request) : evalUsing b l q i = evalUsing b l q o :=
  Proofs.Formats.Sqlite.Sqlar.Logical.indexed_evalUsing b h l q

theorem indexed_eval {i : Indexed} {o : Observations} (h : i.Adequate o)
    (l : Limits) (q : Request) : evalWith l q i = eval l q o := by
  have same := indexed_evalUsing Reference.leanZlib h l q
  simpa [eval, evalUsing_correct (reference_correct l)] using same

theorem archiveOnly_sub (o : α) : (facts (ArchiveOnly.mk o)).Subset (facts o) :=
  Proofs.Formats.Sqlite.Sqlar.Logical.archiveOnly_sub o

theorem archiveOnly_strict (o : α) {r : String} (known : facts o (.vacant r)) :
    (facts (ArchiveOnly.mk o)).Subset (facts o) ∧
      ¬(facts o).Subset (facts (ArchiveOnly.mk o)) :=
  ⟨archiveOnly_sub o, fun reverse => Bool.noConfusion (reverse _ known)⟩

theorem archiveOnly_eval (l : Limits) (q : Request) (o : α)
    (skip : q.op ≠ .extract ∨ q.dryrun = true) :
    evalWith l q (ArchiveOnly.mk o) = evalWith l q o :=
  archive_suffices l q rfl skip

end Silmaril.Formats.Sqlite.Sqlar.Logical
