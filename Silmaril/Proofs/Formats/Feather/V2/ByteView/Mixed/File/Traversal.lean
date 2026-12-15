module

public import Silmaril.Formats.Feather.V2.ByteView.Mixed.File.Defs
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.File.Index
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.File.Block
import Silmaril.Formats.Arrow.MixedFlat.File.Thms
import Silmaril.Formats.Arrow.MixedFlat.Events.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.File

open Silmaril.Formats.Arrow
open MixedFlat.File.Events (Batch schema Trace Agrees readStep)
open Silmaril.Formats.Feather.V2.ByteView.Mixed
open Silmaril.Formats.Feather.V2.ByteView.Mixed.File

variable {limits : MixedFlat.Limits} {input s : KBytes} {fs : List MixedFlat.Field}
  {bs : List FileBlock} {rs : List MixedFlat.Observed}
  {ix : MixedFlat.File.Index input}

private theorem records (sch : SchemaBytes limits.observation.ipc s fs)
    (h : List.Forall₂ (BlockAt limits input fs) bs rs) :
    bs.mapM (MixedFlat.File.readRecord limits input fs) = .ok rs := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.mapM_cons, block_eq sch h, ih]; rfl

public theorem native (w : IndexAt limits.observation.ipc ix)
    (h : Native limits ix rs) :
    ix.footer.blocks.mapM (MixedFlat.File.readRecord limits input ix.footer.fields) = .ok rs ∧
    ∀ i, ix.readAt limits i = .ok rs[i]? := by
  have seq := records w.source.message h
  exact ⟨seq, ix.readAt_sequential seq⟩

private theorem records_back (sch : SchemaBytes limits.observation.ipc s fs)
    (fr : ∀ b ∈ bs, Framed limits input fs b)
    (read : bs.mapM (MixedFlat.File.readRecord limits input fs) = .ok rs) :
    List.Forall₂ (BlockAt limits input fs) bs rs := by
  induction bs generalizing rs with
  | nil => cases Except.ok.inj read; exact .nil
  | cons b bs ih =>
    rw [List.forall_mem_cons] at fr
    rw [List.mapM_cons] at read
    cases a : MixedFlat.File.readRecord limits input fs b with
    | error => simp [a, bind, Except.bind] at read
    | ok out =>
      cases t : bs.mapM (MixedFlat.File.readRecord limits input fs) with
      | error => simp [a, t, bind, Except.bind] at read
      | ok tail =>
        simp [a, t, bind, Except.bind, pure, Except.pure] at read
        subst rs
        exact .cons ((block_iff sch fr.1).mp a) (ih fr.2 t)

public theorem native_iff (w : IndexAt limits.observation.ipc ix)
    (fr : ∀ b ∈ ix.footer.blocks, Framed limits input ix.footer.fields b) :
    ix.footer.blocks.mapM (MixedFlat.File.readRecord limits input ix.footer.fields) = .ok rs ↔
      Native limits ix rs := by
  exact ⟨records_back w.source.message fr, records w.source.message⟩

private theorem reduce_budget {a b : Nat} (le : a ≤ b)
    (fit : Within limits.observation fs.length b) : Within limits.observation fs.length a :=
  ⟨le.trans fit.1, (Nat.mul_le_mul_left _ le).trans fit.2⟩

private theorem budget (l : ObservationLimits) (width n : Nat) :
    Body.checkBudget l width n = .ok () ↔ Within l width n := by
  simp [Body.checkBudget, Within]
  split <;> simp_all

private theorem step {b : FileBlock} {out : MixedFlat.Observed} (n prev : Nat)
    (parsed : MixedFlat.File.readRecord limits input fs b = .ok out)
    (fit : Within limits.observation fs.length (prev + out.rowCount)) :
    ∃ e, readStep limits input fs n prev b = .ok (prev + out.rowCount, e) ∧
      Agrees (schema fs) out e := by
  unfold readStep
  split
  · simp_all
  · rename_i obs decoded
    cases Except.ok.inj (decoded.symm.trans parsed)
    simp only [(budget ..).mpr fit, Except.mapError, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl, MixedFlat.Events.ofObserved_agrees ..⟩

private theorem drain (sch : SchemaBytes limits.observation.ipc s fs)
    (h : List.Forall₂ (BlockAt limits input fs) bs rs) (n prev : Nat)
    (fit : Within limits.observation fs.length (prev + rows rs)) :
    ∃ es, MixedFlat.File.Events.read.drain limits input fs n prev bs = .ok es ∧
      List.Forall₂ (Agrees (schema fs)) rs es := by
  induction h generalizing n prev with
  | nil => exact ⟨[], rfl, .nil⟩
  | @cons b out bs rs head _ ih =>
    change Within _ _ (prev + (out.rowCount + rows rs)) at fit
    rw [← Nat.add_assoc] at fit
    obtain ⟨e, first, agree⟩ := step n prev (block_eq sch head) (reduce_budget (Nat.le_add_right ..) fit)
    obtain ⟨es, rest, more⟩ := ih (n + 1) (prev + out.rowCount) fit
    exact ⟨e :: es, by simp [MixedFlat.File.Events.read.drain, first, rest, bind, Except.bind, pure, Except.pure],
      .cons agree more⟩

public theorem whole (w : IndexAt limits.observation.ipc ix)
    (h : Ordered limits ix rs) :
    ∃ es, MixedFlat.File.Events.read limits input = .ok ⟨schema ix.footer.fields, ⟨es, .eos⟩⟩ ∧
      List.Forall₂ (Agrees (schema ix.footer.fields)) rs es := by
  obtain ⟨es, done, agree⟩ := drain w.source.message h.1 0 0 (by simpa using h.2)
  refine ⟨es, ?_, agree⟩
  simp [MixedFlat.File.Events.read, index_eq w, done, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem step_back {n prev total : Nat} {b : FileBlock} {e : Batch (schema fs)}
    (success : readStep limits input fs n prev b = .ok (total, e)) :
    ∃ out, MixedFlat.File.readRecord limits input fs b = .ok out ∧ total = prev + out.rowCount ∧
      Within limits.observation fs.length total ∧ Agrees (schema fs) out e := by
  unfold readStep at success
  split at success
  · contradiction
  · rename_i out decoded
    cases fit : Body.checkBudget limits.observation fs.length (prev + out.rowCount) with
    | error => simp [fit, Except.mapError, bind, Except.bind] at success
    | ok _ =>
      simp [fit, Except.mapError, bind, Except.bind, pure, Except.pure] at success
      obtain ⟨rfl,rfl⟩ := success
      exact ⟨out, decoded, rfl, (budget ..).mp fit, MixedFlat.Events.ofObserved_agrees ..⟩

private theorem drain_back (sch : SchemaBytes limits.observation.ipc s fs)
    (fr : ∀ b ∈ bs, Framed limits input fs b) {n prev : Nat} {es : List (Batch (schema fs))}
    (before : Within limits.observation fs.length prev)
    (success : MixedFlat.File.Events.read.drain limits input fs n prev bs = .ok es) :
    ∃ out, List.Forall₂ (BlockAt limits input fs) bs out ∧
      Within limits.observation fs.length (prev + rows out) ∧
      List.Forall₂ (Agrees (schema fs)) out es := by
  induction bs generalizing n prev es with
  | nil => cases Except.ok.inj success; exact ⟨[], .nil, before, .nil⟩
  | cons b bs ih =>
    rw [List.forall_mem_cons] at fr
    cases first : readStep limits input fs n prev b with
    | error => simp [MixedFlat.File.Events.read.drain, first, bind, Except.bind] at success
    | ok pair =>
      obtain ⟨total,e⟩ := pair
      obtain ⟨out, decoded, rfl, fit, agree⟩ := step_back first
      cases rest : MixedFlat.File.Events.read.drain limits input fs (n + 1) (prev + out.rowCount) bs with
      | error => simp [MixedFlat.File.Events.read.drain, first, rest, bind, Except.bind] at success
      | ok tail =>
        simp [MixedFlat.File.Events.read.drain, first, rest, bind, Except.bind, pure, Except.pure] at success
        subst es
        obtain ⟨xs, blocks, bound, more⟩ := ih fr.2 fit rest
        refine ⟨out :: xs, .cons ((block_iff sch fr.1).mp decoded) blocks, ?_, .cons agree more⟩
        simpa only [rows, List.map_cons, List.sum_cons, Nat.add_assoc] using bound

private theorem unique_events {es other : List (Batch (schema fs))}
    (h : List.Forall₂ (Agrees (schema fs)) rs es) (k : List.Forall₂ (Agrees (schema fs)) rs other) :
    es = other := by
  induction h generalizing other with
  | nil => cases k; rfl
  | @cons out e rs es a _ ih =>
    cases k with
    | @cons _ f _ tail b more =>
      have height := a.1.symm.trans b.1
      have values : e.values = f.values := funext fun i =>
        congrArg Prod.snd (Option.some.inj ((a.2.2 i).symm.trans (b.2.2 i)))
      cases e; cases f; cases height; cases values
      rw [ih more]

public theorem whole_iff (w : IndexAt limits.observation.ipc ix)
    (fr : ∀ b ∈ ix.footer.blocks, Framed limits input ix.footer.fields b)
    (result : Σ sig : Silmaril.Relational.Scan.Schema MixedFlat.Field Unit, Trace sig) :
    MixedFlat.File.Events.read limits input = .ok result ↔
      ∃ out es, Ordered limits ix out ∧ List.Forall₂ (Agrees (schema ix.footer.fields)) out es ∧
        result = ⟨schema ix.footer.fields, ⟨es, .eos⟩⟩ := by
  constructor
  · intro success
    simp only [MixedFlat.File.Events.read, index_eq w, Except.mapError, bind, Except.bind] at success
    cases done : MixedFlat.File.Events.read.drain limits input ix.footer.fields 0 0 ix.footer.blocks with
    | error => simp [done] at success
    | ok es =>
      simp [done, pure, Except.pure] at success
      obtain ⟨out, blocks, bound, agree⟩ := drain_back w.source.message fr (by simp [Within]) done
      exact ⟨out, es, ⟨blocks, by simpa using bound⟩, agree, success.symm⟩
  · rintro ⟨out, es, member, agree, rfl⟩
    obtain ⟨events, read, exactSlots⟩ := whole w member
    rwa [unique_events exactSlots agree] at read

public theorem cuts {es : List (Batch (schema fs))} (h : List.Forall₂ (Agrees (schema fs)) rs es) :
    es.map (·.rowCount) = rs.map MixedFlat.Observed.rowCount := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp only [List.map_cons, ← head.1, ih]

variable {b : FileBlock} {tail : List FileBlock} {err : MixedFlat.File.Events.Error}

private theorem drain_error (sch : SchemaBytes limits.observation.ipc s fs)
    (h : List.Forall₂ (BlockAt limits input fs) bs rs) (n prev : Nat)
    (fit : Within limits.observation fs.length (prev + rows rs))
    (bad : readStep limits input fs (n + bs.length) (prev + rows rs) b = .error err) :
    MixedFlat.File.Events.read.drain limits input fs n prev (bs ++ b :: tail) = .error err := by
  induction h generalizing n prev with
  | nil =>
    change readStep limits input fs n prev b = .error err at bad
    simp [MixedFlat.File.Events.read.drain, bad, bind, Except.bind]
  | @cons head out bs rs ok _ ih =>
    change Within _ _ (prev + (out.rowCount + rows rs)) at fit
    rw [← Nat.add_assoc] at fit
    obtain ⟨e, first, _⟩ := step n prev (block_eq sch ok) (reduce_budget (Nat.le_add_right ..) fit)
    have more := ih (n + 1) (prev + out.rowCount) fit (by
      simpa [rows, Nat.add_assoc, Nat.add_comm 1] using bad)
    simp [MixedFlat.File.Events.read.drain, first, more, bind, Except.bind]

private theorem failure (w : IndexAt limits.observation.ipc ix)
    (split : ix.footer.blocks = bs ++ b :: tail)
    (front : List.Forall₂ (BlockAt limits input ix.footer.fields) bs rs)
    (fit : Within limits.observation ix.footer.fields.length (rows rs))
    (bad : readStep limits input ix.footer.fields bs.length (rows rs) b = .error err) :
    MixedFlat.File.Events.read limits input = .error err := by
  have done := drain_error (tail := tail) w.source.message front 0 0 (by simpa using fit) (by simpa using bad)
  simp [MixedFlat.File.Events.read, index_eq w, split, done, Except.mapError, bind, Except.bind]

public theorem record_error (w : IndexAt limits.observation.ipc ix)
    (split : ix.footer.blocks = bs ++ b :: tail)
    (front : List.Forall₂ (BlockAt limits input ix.footer.fields) bs rs)
    (fit : Within limits.observation ix.footer.fields.length (rows rs))
    {cause : MixedFlat.File.BlockError}
    (bad : MixedFlat.File.readRecord limits input ix.footer.fields b = .error cause) :
    ix.readAt limits bs.length = .error (.batch bs.length cause) ∧
    MixedFlat.File.Events.read limits input = .error (.file (.batch bs.length cause)) := by
  constructor
  · simp [MixedFlat.File.Index.readAt, split, Option.mapM, bad, Except.mapError]
  · apply failure w split front fit
    unfold readStep
    split <;> simp_all

public theorem budget_error (w : IndexAt limits.observation.ipc ix)
    (split : ix.footer.blocks = bs ++ b :: tail)
    (front : List.Forall₂ (BlockAt limits input ix.footer.fields) bs rs)
    (fit : Within limits.observation ix.footer.fields.length (rows rs))
    {out : MixedFlat.Observed} (candidate : BlockAt limits input ix.footer.fields b out)
    (bad : ¬ Within limits.observation ix.footer.fields.length (rows rs + out.rowCount)) :
    MixedFlat.File.Events.read limits input = .error (.budget bs.length
      (.limit (if rows rs + out.rowCount > limits.observation.totalRows then .totalRows else .totalCells))) := by
  apply failure w split front fit
  have parsed := block_eq w.source.message candidate
  unfold readStep
  split
  · simp_all
  · rename_i obs decoded
    cases Except.ok.inj (decoded.symm.trans parsed)
    unfold Within at bad
    by_cases over : rows rs + out.rowCount > limits.observation.totalRows
    · simp [Body.checkBudget, over, Except.mapError, bind, Except.bind]
    · have cells : ix.footer.fields.length * (rows rs + out.rowCount) > limits.observation.totalCells := by omega
      simp [Body.checkBudget, over, cells, Except.mapError, bind, Except.bind]

end Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.File
