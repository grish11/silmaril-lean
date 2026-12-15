module

public import Silmaril.Logic.PwTInstitution.Sparc.Defs

public section

namespace Silmaril.Proofs.Logic.PwTInstitution.Sparc

open CategoryTheory Silmaril.Semantics Silmaril.Logic.PwTInstitution
open Silmaril.Logic.PwTInstitution.Sparc
open PwT.Frontend (Shared Term)
open SparcTso (VExp)

theorem decode_sound (scratch : List Bool → PwT.Reg) (p : Program) (s : Shared)
    (h : decode scratch p = some s) : program s = p := by
  induction p generalizing scratch s with
  | skip => cases h; rfl
  | assign x e =>
    cases e with
    | var _ => cases h; rfl
    | bin => cases h
    | val n =>
      simp only [decode] at h
      split at h
      · cases h
        simp only [program, *]
      · cases h
  | seq a b ha hb | par a b ha hb =>
    simp only [decode, bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, v, hv, eq⟩ := h
    cases eq
    simp only [program, ha _ _ hu, hb _ _ hv]
  | ite | whileDo => cases h

theorem decode_program (scratch : List Bool → PwT.Reg) (s : Shared) :
    ∃ t, decode scratch (program s) = some t := by
  induction s generalizing scratch with
  | skip | copy => exact ⟨_, rfl⟩
  | put x b =>
    refine ⟨.put x b, ?_⟩
    simp [decode, program, integer]
  | seq a b ha hb | par a b ha hb =>
    obtain ⟨u, hu⟩ := ha (fun p => scratch (false :: p))
    obtain ⟨v, hv⟩ := hb (fun p => scratch (true :: p))
    simp only [program, decode, hu, hv]
    exact ⟨_, rfl⟩

theorem decode_rename {S T : Signature} (f : S ⟶ T) (scratch : List Bool → PwT.Reg) (p : Program) :
    decode (resolve f.reg ∘ scratch) (p.rename (resolve f.loc)) =
      (decode scratch p).map (renameShared f) := by
  induction p generalizing scratch with
  | skip | ite | whileDo => rfl
  | assign x e =>
    cases e with
    | var | bin => rfl
    | val n =>
      simp only [SparcTso.Cmd.rename, VExp.rename, decode]
      split <;> rfl
  | seq a b ha hb | par a b ha hb =>
    have hl := ha (fun p => scratch (false :: p))
    have hr := hb (fun p => scratch (true :: p))
    simp only [SparcTso.Cmd.rename, decode, Function.comp_def] at *
    rw [hl, hr]
    cases decode (fun p => scratch (false :: p)) a <;>
      cases decode (fun p => scratch (true :: p)) b <;> rfl

theorem rename_source {S T : Signature} (f : S ⟶ T) (s : Shared) :
    (renameShared f s).source = rename f s.source := by
  induction s <;> simp [renameShared, Shared.source, rename, renameExpr, *]

theorem rename_program {S T : Signature} (f : S ⟶ T) (s : Shared) :
    program (renameShared f s) = (program s).rename (resolve f.loc) := by
  induction s <;> simp [renameShared, program, SparcTso.Cmd.rename, SparcTso.VExp.rename, *]

theorem query_iff (α : PwT.ThreadId) (s : Shared) (K : Set PwT.Model) :
    Deep.Satisfies ⟨inclusion concrete, K⟩ (query α s) ↔
      ∃ P ∈ K, PwT.Denotes α s.source P ∧ P.Complete := by
  change (Deep.commandInstitution.I.obj concrete).Sat _ _ ↔ _
  rw [query, Deep.ofCommand_iff]
  simp only [PwT.Frontend.shared_result, true_implies]

theorem put_pwt (α : PwT.ThreadId) (x : PwT.Loc) (i : UInt8) (v : Nat) :
    Deep.Satisfies (storeModels α x v) (query α (.put ⟨x⟩ i)) ↔ v = i.toNat := by
  rw [storeModels, query_iff]
  constructor
  · rintro ⟨P, ⟨e, he, hl⟩, den, _⟩
    cases den with
    | write h =>
      have eq := (h.label e he).symm.trans hl
      obtain ⟨w, hw⟩ := h.possible e he
      simp [PwT.Formula.Holds, PwT.Formula.eval, PwT.Expr.eval] at hw
      simp [← hw] at eq
      exact eq.symm
  · rintro rfl
    exact ⟨_, ⟨0, List.mem_singleton_self _, rfl⟩, PwT.literal_store 0 α x i.toNat,
      PwT.literal_complete [0] α x i.toNat⟩

theorem initialized_pwt (c : PwT.Copy) (i : UInt8) (edge : Bool) (h : c.src ≠ c.dst) :
    Deep.Satisfies (copyModels c edge) (query c.thread (initialized c i)) ↔
      c.loaded = c.stored ∧ (edge = true ∨ i.toNat = c.stored) := by
  rw [copyModels, query_iff, ← c.possible_iff i.toNat edge h]
  constructor
  · rintro ⟨P, ⟨d, e, obs, dep⟩, den, full⟩
    exact ⟨P, d, e, den, full, obs, dep⟩
  · rintro ⟨P, d, e, den, full, obs, dep⟩
    exact ⟨P, ⟨d, e, obs, dep⟩, den, full⟩

theorem snapshot_add_iff (x : PwT.Loc) (r : PwT.Reg) (m : PwT.Loc → Int)
    (w : PwT.World) (a k : UInt8) (outside : Term)
    (mem : m x = integer a) (reg : w.reg r = a.toNat) :
    let e : VExp PwT.Loc Int := .bin (· + ·) (.var x) (.val (integer k))
    (e.evalPo (e.snapshot m)).2 = Int.ofNat (((Term.var r).byteAdd k outside).eval w) ↔
      a.toNat + k.toNat < 256 := by
  change m x + integer k = _ ↔ _
  rw [mem, PwT.Frontend.eval_byteAdd]
  change _ = Int.ofNat (if w.reg r < 256 then _ else _) ↔ _
  have h : (Term.var r).eval w = a.toNat := reg
  have bound : a.toNat < 256 := a.toNat_lt
  simp [reg, h, integer, UInt8.toNat_add, bound]
  omega

theorem assign_no_store (α : PwT.ThreadId) (r : PwT.Reg) (t : Term) (x : PwT.Loc) (v : Nat) :
    ¬ Deep.Satisfies (storeModels α x v) (Deep.ofCommand α (.assign r t) false) := by
  change ¬ (Deep.commandInstitution.I.obj concrete).Sat _ _
  rw [storeModels, Deep.ofCommand_iff]
  rintro ⟨P, ⟨e, he, _⟩, den, _⟩
  rw [(PwT.Frontend.assign_effect den).1] at he
  cases he

end Silmaril.Proofs.Logic.PwTInstitution.Sparc
