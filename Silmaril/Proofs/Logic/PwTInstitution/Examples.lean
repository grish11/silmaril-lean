module

public import Silmaril.Logic.PwTInstitution.Draft.Thms
public import Silmaril.Semantics.PwT.Copy.Thms
public import Silmaril.Semantics.PwT.DraftFragment.Thms

/-! # Nonidentity renaming, dependency-sensitive copy and draft store -/

@[expose] public section

namespace Silmaril.Proofs.Logic.PwTInstitution.Examples

open CategoryTheory Silmaril.Semantics Silmaril.Logic.PwTInstitution

def source : Signature := ⟨fun r => r.val == 1, fun x => x.val ≤ 2⟩

def shift (p : PwT.Ident → Bool) (n : Nat) : Names p ↪ Names (fun _ => true) where
  toFun x := ⟨⟨x.val.val + n, Nat.lt_of_lt_of_le x.val.property (Nat.le_add_right ..)⟩, rfl⟩
  inj' _ _ h := Subtype.ext (Subtype.ext (Nat.add_right_cancel
    (congrArg (fun y : Names (fun _ => true) => y.val.val) h)))

def move : source ⟶ concrete := ⟨shift _ 3, shift _ 7⟩

def small : PwT.Copy :=
  ⟨PwT.initThread, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, 1, 1⟩

def large : PwT.Copy :=
  ⟨PwT.initThread, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, 1, 1⟩

def query : Sentence source := ⟨small.thread, small.prefixed 0, by decide, true⟩

theorem translated : translate move query = ofStmt large.thread (large.prefixed 0) true := rfl

theorem move_ne_inclusion : move ≠ inclusion source := by
  intro h
  have eq := congrArg (fun f : source ⟶ concrete => (translate f query).stmt) h
  exact (by decide : large.prefixed 0 ≠ small.prefixed 0) eq

/-- All named results with the indicated load, store and dependency bit. -/
def observed (b : Bool) : Model concrete :=
  ⟨inclusion concrete, {P | ∃ d e, large.Observes P d e ∧ (P.dep d e ↔ b = true)}⟩

/-- With initializer 0 and labels 1, the dependency is necessary and sufficient.
The exclusion quantifies over every complete result matching the observation. -/
theorem copy_target (b : Bool) :
    (coqInstitution.I.obj concrete).Sat (observed b) (translate move query) ↔ b = true := by
  change Satisfies coq (observed b) (translate move query) ↔ _
  rw [translated]
  have test := large.possible_iff 0 b (by decide)
  constructor
  · rintro ⟨P, ⟨d, e, obs, dep⟩, den, full⟩
    have h := test.mp ⟨P, d, e, den, full rfl, obs, dep⟩
    exact h.2.resolve_right (by decide)
  · intro hb
    obtain ⟨P, d, e, den, full, obs, dep⟩ := test.mpr ⟨rfl, Or.inl hb⟩
    exact ⟨P, ⟨d, e, obs, dep⟩, den, fun _ => full⟩

/-- Use the bundled institution's corridor, including its contravariant model map. -/
theorem copy_reduct (b : Bool) :
    (coqInstitution.I.obj source).Sat ((coqInstitution.I.map move).mod.obj (observed b)) query ↔
      b = true :=
  ((coqInstitution.I.map move).sat (observed b) query).symm.trans (copy_target b)

/-- The same surface identifier in a register expression follows the register map. -/
example : rename move (.assign small.reg (.reg small.reg)) =
    .assign large.reg (.reg large.reg) := rfl

def assignment : Sentence source :=
  ⟨small.thread, .assign small.reg (.val 1), by decide, false⟩

def assigned : PwT.Model :=
  { PwT.Model.init with transform := fun _ => PwT.Formula.substReg large.reg (.val 1) }

def single : Model concrete := ⟨inclusion concrete, {assigned}⟩

/-- Empty support in both cases. The postcondition testing register 4
distinguishes the two bindings in an all-zero world. -/
theorem assignment_bindings :
    Satisfies coq (single.reduct move) assignment ∧
      ¬ Satisfies coq (single.reduct (inclusion source)) assignment := by
  rw [← satisfaction, ← satisfaction]
  have moved : translate move assignment =
      ofStmt small.thread (.assign large.reg (.val 1)) false := rfl
  have kept : translate (inclusion source) assignment =
      ofStmt small.thread (.assign small.reg (.val 1)) false := rfl
  rw [moved, kept]
  constructor
  · apply (assign_iff small.thread large.reg (.val 1) assigned).mpr
    exact ⟨⟨rfl, fun _ _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩, rfl⟩
  · intro h
    have a := (assign_iff small.thread small.reg (.val 1) assigned).mp h
    let w : PwT.World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
    have test := a.effect.transform assigned.support (.eqEE (.reg large.reg) (.val 1)) w
    exact Bool.false_ne_true (test.mp rfl)

theorem draft_store (a : PwT.DraftRead) (k : PreScope) (α : PwT.ThreadId) :
    ((draftInstitution a k).I.obj concrete).Sat ⟨inclusion concrete, {a.initWrite α 0 1}⟩
      (ofStmt α (.write a.x .relaxed (.val 1)) false) := by
  rw [draft_ofStmt_iff]
  exact a.initWrite_stores α 0 1 a.one

/-- Transport the draft separation test with all its premises. There is
no completeness filter here and neither bracketing is normalized. -/
theorem draft_separation (a : PwT.DraftRead) (k : PreScope) (α : PwT.ThreadId)
    (r s : PwT.Reg) (x y z : PwT.Loc) (i : PwT.Value) (P : PwT.Model) (ne : x ≠ y)
    (left : PwT.DraftRead.seqSet a.SeqTotal
      (PwT.DraftRead.seqSet a.SeqTotal (a.Reads α r x) (a.Reads α s y)) (a.Stores α z i) P)
    (e : PwT.Event) (v : PwT.Value) (mem : e ∈ P.events)
    (label : P.label e = ⟨.load false .relaxed x v, α⟩)
    (w : PwT.World) (dom : a.InDomain w) (pre : (P.pre e).Holds w) (off : ¬ w.q x) :
    let A := PwT.Stmt.read r x .relaxed
    let B := PwT.Stmt.read s y .relaxed
    let C := PwT.Stmt.write z .relaxed (.val i)
    let room := (draftInstitution a k).I.obj concrete
    let M : Model concrete := ⟨inclusion concrete, {P}⟩
    room.Sat M (ofStmt α (.seq (.seq A B) C) false) ∧
      ¬ room.Sat M (ofStmt α (.seq A (.seq B C)) false) := by
  simp only [draft_ofStmt_iff]
  exact PwT.DraftRead.read_read_store_separates ne left mem label dom pre off (k.seq a)
    (by cases k <;> simp [PreScope.seq])

end Silmaril.Proofs.Logic.PwTInstitution.Examples
