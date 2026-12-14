module

public import Silmaril.Logic.WhileInstitution.PwT.Defs

public section

namespace Silmaril.Proofs.Logic.WhileInstitution.PwT

open CategoryTheory Silmaril.Logic.WhileInstitution.PwT
open Silmaril.Logic.PwTInstitution hiding rename Scoped Names results
open Silmaril.Logic.PwTInstitution.Deep (names)
open Silmaril.Semantics.PwT.Frontend (Command Term Names)
open Silmaril.Semantics.While.Syntax (PCmd)

variable {S T U : Signature}

theorem decode_encode (c : Command) : decode (encode c) = some c := by
  induction c <;> simp [encode, decode, Op.command, *]

theorem decode_sound (p : Program) (c : Command) (h : decode p = some c) :
    encode c = p := by
  induction p generalizing c with
  | skip => cases h; rfl
  | atom op => cases h; cases op <;> rfl
  | whileDo => cases h
  | seq a b ha hb | par a b ha hb | ite _ a b ha hb =>
    cases ea : decode a <;> cases eb : decode b <;> simp [decode, ea, eb] at h
    subst c
    simp only [encode, ha _ ea, hb _ eb]

theorem decode_isSome (p : Program) : (decode p).isSome ↔ LoopFree p := by
  induction p with
  | skip | atom _ | whileDo _ _ _ => simp [decode, LoopFree, PCmd.fold]
  | seq a b ha hb | par a b ha hb | ite _ a b ha hb =>
    change _ ↔ LoopFree a ∧ LoopFree b
    rw [← ha, ← hb]
    cases ea : decode a <;> cases eb : decode b <;> simp [decode, ea, eb]

theorem encode_rename (f : Names) (c : Command) :
    encode (c.rename f) = rename f (encode c) := by
  unfold rename
  induction c <;> simp only [Command.rename, encode, PCmd.map, Op.rename, *]

theorem decode_rename (f : Names) (p : Program) :
    decode (rename f p) = (decode p).map (Command.rename f) := by
  unfold rename
  induction p with
  | skip | whileDo _ _ _ => rfl
  | atom op => cases op <;> rfl
  | seq a b ha hb | par a b ha hb | ite _ a b ha hb =>
    simp only [PCmd.map, decode, ha, hb]
    cases decode a <;> cases decode b <;> rfl

theorem scoped_encode (S : Signature) (c : Command) :
    Scoped S (encode c) ↔ Deep.Scoped S c := by
  induction c with
  | assign | load | store | fence => rfl
  | skip => simp [encode, Scoped, Deep.Scoped, Command.regs, Command.cells]
  | seq | par | ite =>
    simp only [encode, Scoped, *]
    simp only [Deep.Scoped, Command.regs, Command.cells, List.append_nil, List.map_nil,
      List.map_append, List.forall_mem_append, List.not_mem_nil, false_implies, implies_true,
      and_true]
    tauto

private theorem op_rename (f : Names) (op : Op) :
    (op.rename f).command = op.command.rename f := by cases op <;> rfl

private theorem op_injective : Function.Injective Op.command := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

theorem rename_scoped (f : S ⟶ T) {p : Program} (h : Scoped S p) :
    Scoped T (rename (names f) p) := by
  induction p with
  | skip => trivial
  | atom op =>
    change Deep.Scoped T (op.rename _).command
    rw [op_rename]
    exact Deep.rename_scoped f h
  | seq _ _ ha hb | par _ _ ha hb => exact ⟨ha h.1, hb h.2⟩
  | ite _ _ _ ha hb =>
    exact ⟨Deep.rename_scoped f h.1, ha h.2.1, hb h.2.2⟩
  | whileDo _ _ ha => exact ⟨Deep.rename_scoped f h.1, ha h.2⟩

theorem rename_id (p : Program) : rename {} p = p := by
  have op (a : Op) : a.rename {} = a :=
    op_injective ((op_rename {} a).trans (Silmaril.Semantics.PwT.Frontend.command_id _))
  have term (g : Term) : g.rename {} = g :=
    (Command.ite.inj (Silmaril.Semantics.PwT.Frontend.command_id (.ite g .skip .skip))).1
  unfold rename
  induction p <;> simp only [PCmd.map, *]

theorem rename_comp (f : S ⟶ T) (g : T ⟶ U) {p : Program} (h : Scoped S p) :
    rename (names (f ≫ g)) p = rename (names g) (rename (names f) p) := by
  have guard (t : Term) (ht : Deep.Scoped S (.ite t .skip .skip)) :
      t.rename (names (f ≫ g)) = (t.rename (names f)).rename (names g) :=
    (Command.ite.inj (Deep.rename_comp f g ht)).1
  unfold rename
  induction p with
  | skip => rfl
  | atom a =>
    apply congrArg PCmd.atom
    apply op_injective
    simp only [op_rename]
    exact Deep.rename_comp f g h
  | seq _ _ ha hb | par _ _ ha hb => simp only [PCmd.map, ha h.1, hb h.2]
  | ite t _ _ ha hb => simp only [PCmd.map, guard t h.1, ha h.2.1, hb h.2.2]
  | whileDo t _ ha => simp only [PCmd.map, guard t h.1, ha h.2]

theorem check_eq_some_iff (α) (p : Program) (full : Bool)
    (φ : Deep.Sentence S) :
    check S α p full = some φ ↔
      α = φ.thread ∧ p = encode φ.command ∧ full = φ.complete := by
  constructor
  · cases h : decode p with
    | none => simp [check, h]
    | some c =>
      by_cases hs : Deep.Scoped S c
      · simp [check, h, hs]
        rintro rfl
        exact ⟨rfl, (decode_sound p c h).symm, rfl⟩
      · simp [check, h, hs]
  · rintro ⟨rfl, rfl, rfl⟩
    simp [check, decode_encode, φ.scope]

theorem results_isSome (M : Model S) (q : Query S) :
    (results M q).isSome ↔ LoopFree q.program := by
  rw [← decode_isSome]
  unfold results Query.deep? check
  cases h : decode q.program with
  | none => rfl
  | some c =>
    have hs := (scoped_encode S c).mp ((decode_sound _ _ h).symm ▸ q.scope)
    simp [hs]

theorem check_rename (f : S ⟶ T) (α) (p : Program) (full : Bool) (hp : Scoped S p) :
    check T α (rename (names f) p) full =
      (check S α p full).map (Deep.translate f) := by
  cases h : decode p with
  | none => simp [check, decode_rename, h]
  | some c =>
    rw [← decode_sound p c h, scoped_encode] at hp
    simp [check, decode_rename, h, hp, Deep.rename_scoped f hp,
      Deep.translate]

end Silmaril.Proofs.Logic.WhileInstitution.PwT
