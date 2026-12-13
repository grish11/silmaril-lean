module

public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.StructMember.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Resolve.StructMember

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Resolve
open Silmaril.Wasm.Wax.Full.Resolve.StructMember

private theorem matches_iff (sp : Space) (name : String) (i : Nat) :
    ((sp.toList.zipIdx.filter (·.1 == some name)).map Prod.snd) = [i] ↔
      Slot sp (.id name) i := by
  have hd : ((sp.toList.zipIdx.filter (·.1 == some name)).map Prod.snd).Nodup := by
    apply (List.filter_sublist.map Prod.snd).nodup
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  rw [← List.perm_singleton, List.perm_ext_iff_of_nodup hd (by simp)]
  simp [Slot, List.mem_map, List.mem_filter, List.mk_mem_zipIdx_iff_getElem?]

public theorem resolve_iff (sp : Space) (what : String) (t : Target.TIdx) (i : Nat) :
    sp.resolve what t = .ok i ↔ Slot sp t i := by
  cases t with
  | num n => simp [Space.resolve, Slot, pure, Except.pure]
  | id name =>
    rw [← matches_iff]
    simp only [Space.resolve]
    generalize (sp.toList.zipIdx.filter (·.1 == some name)).map Prod.snd = hits
    split <;> simp_all [pure, Except.pure, throw]

public theorem field_iff (env : Env) (i : Nat) (f : Target.TIdx) (j : Nat) :
    field env i f = .ok j ↔ FieldSlot env i f j := by
  cases f with
  | num n => simp [field, FieldSlot, pure, Except.pure]
  | id name =>
    cases h : env.fields.find? (·.1 == i) with
    | none => simp [field, FieldSlot, h, throw]
    | some entry =>
      obtain ⟨owner, sp⟩ := entry
      have : owner = i := by simpa using List.find?_some h
      subst owner
      simp [field, FieldSlot, h, resolve_iff]

public theorem get_iff (env : Env) (ls : Labels) (s : Option Target.Signage)
    (t f : Target.TIdx) (i j : Nat) :
    plain env ls (.structGet s t f) = .ok (.structGet s i j) ↔
      Slot env.types t i ∧ FieldSlot env i f j := by
  rw [← resolve_iff env.types "type", ← field_iff]
  simp only [plain, plain.ty, bind, Except.bind, pure, Except.pure]
  grind only

public theorem set_iff (env : Env) (ls : Labels) (t f : Target.TIdx) (i j : Nat) :
    plain env ls (.structSet t f) = .ok (.structSet i j) ↔
      Slot env.types t i ∧ FieldSlot env i f j := by
  rw [← resolve_iff env.types "type", ← field_iff]
  simp only [plain, plain.ty, bind, Except.bind, pure, Except.pure]
  grind only

end Silmaril.Proofs.Wasm.Wax.Full.Resolve.StructMember
