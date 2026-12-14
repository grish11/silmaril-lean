module

public import Silmaril.Logic.WhileInstitution.PwT.Bytes.Defs

public section

namespace Silmaril.Proofs.Logic.WhileInstitution.PwT

open Silmaril.Logic.WhileInstitution.PwT
open Silmaril.Semantics.PwT (Reg)
open Silmaril.Semantics.PwT.Frontend (Shared)

theorem decodeBytes_sound (scratch : List Bool → Reg) (p : ByteProgram) (s : Shared)
    (h : decodeBytes scratch p = some s) : byteProgram s = p := by
  induction p generalizing scratch s with
  | skip => cases h; rfl
  | atom a =>
    cases a with
    | extra x => cases x
    | assign _ e => cases e <;> cases h <;> rfl
  | ite | whileDo => cases h
  | seq a b ha hb | par a b ha hb =>
    cases ea : decodeBytes (fun p => scratch (false :: p)) a <;>
      cases eb : decodeBytes (fun p => scratch (true :: p)) b <;>
      simp [decodeBytes, ea, eb] at h
    subst s
    simp only [byteProgram, ha _ _ ea, hb _ _ eb]

theorem decodeBytes_byteProgram (scratch : List Bool → Reg) (s : Shared) :
    ∃ t, decodeBytes scratch (byteProgram s) = some t := by
  induction s generalizing scratch with
  | skip | put | copy => exact ⟨_, rfl⟩
  | seq a b ha hb | par a b ha hb =>
    obtain ⟨l, hl⟩ := ha (fun p => scratch (false :: p))
    obtain ⟨r, hr⟩ := hb (fun p => scratch (true :: p))
    simp [byteProgram, decodeBytes, hl, hr]

end Silmaril.Proofs.Logic.WhileInstitution.PwT
