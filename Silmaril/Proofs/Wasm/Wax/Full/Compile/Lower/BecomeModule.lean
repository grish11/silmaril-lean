module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeModule.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeBody.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Obligations.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.BecomeModule

open Silmaril.Wasm.Wax.Full Lower Lower.BecomeEnv Lower.BecomeModule
open Binary.MultiFnFrame.LocalReads Validate

private theorem erase_group (t : Signature) : eraseRec t.group = t.group := by
  simp [eraseRec, Signature.group, eraseSub, Signature.bin, Function.comp_def]

private theorem numeric (a : Param) : valIdx a.bin = [] ∧ a.bin.proposals = [] := by
  unfold Param.bin
  cases a.width <;> exact ⟨rfl, rfl⟩

private theorem groups (ts : List Signature) (E : TypeEnv) (base : Nat) :
    checkGroups E base (ts.map Signature.group) = .ok () := by
  induction ts generalizing base with
  | nil => rfl
  | cons t ts ih =>
    let s : Target.BSubType := { typ := .func t.bin, supertype := none, final := true }
    have ids : subIdx s = [] := by
      cases hr : t.hasResult <;>
        simp [s, subIdx, Signature.bin, hr, List.flatMap_map, numeric, show valIdx .i32 = [] from rfl]
    have defn : checkTypeDef E (base + 1) base s = .ok () := by
      unfold checkTypeDef
      rw [ids]
      rfl
    change (checkMembers E (base + 1) base [s] >>= _) = _
    rw [checkMembers, defn]
    have desc : checkRecGroupDescriptors base (t.group.map (·.2)) = true := by
      simp [Signature.group, checkRecGroupDescriptors, checkDescriptorClause]
    rw [desc]
    exact ih (base + 1)

private theorem types (ts : List Signature) : checkTypes (ts.map Signature.group) = .ok () := by
  rw [checkTypes_eq_checkTypeDefs, checkTypeDefs]
  simpa [Function.comp_def, erase_group] using groups ts (TypeEnv.ofGroups (ts.map Signature.group)) 0

private theorem tailProposals (xs : List Silmaril.Wasm.LocalIdx) (j : Silmaril.Wasm.FuncIdx) :
    Target.exprProposals (tailBody xs j) = [] := by
  induction xs with
  | nil => simp [tailBody, target, Target.exprProposals, Target.preorderList,
      Target.Instr.preorder, Target.Instr.ownProposals]
  | cons x xs ih =>
    change Target.exprProposals (.localGet x.toNat :: tailBody xs j) = []
    simpa [Target.exprProposals, Target.preorderList, Target.Instr.preorder,
      Target.Instr.ownProposals] using ih

private theorem proposals (ts : List Signature) (fs : List Decl) (calls : Decl → Tail) :
    (payload ts fs calls).proposals = [] := by
  have group (t : Signature) : t.group.toList.flatMap (·.2.proposals) = [] := by
    cases hr : t.hasResult <;>
      simp [Signature.group, Signature.bin, Target.SubType.proposals, Target.CompType.proposals,
        hr, List.flatMap_map, numeric, show (Target.ValType.i32 : Target.BValType).proposals = [] from rfl]
  simp [payload, sections, Target.Module.proposals, List.flatMap_map, group, Tail.entry, tailProposals]

-- A successful body check at a declared ordinal already looked up its type.
private theorem slot {m : Target.Module} {C : Ctx} {c : Target.Code} {k t : Nat}
    (ht : m.functions[k]? = some t) (ok : checkCode m C c k = .ok ()) :
    (C.funcType? t).isSome = true := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp ht
  cases h : C.funcType? t with
  | some _ => rfl
  | none => simp [checkCode, getElem!_pos m.functions k lt, eq, h] at ok

private theorem decls (ts : List Signature) (fs : List Decl) (calls : Decl → Tail) (C : Ctx)
    (slots : ∀ f ∈ fs, (C.funcType? f.slot).isSome = true) :
    checkDecls (payload ts fs calls) C = .ok () := by
  have loop (xs : List Nat) (step : Nat → PUnit → Except String (ForInStep PUnit))
      (ok : ∀ x ∈ xs, step x () = .ok (.yield ())) :
      forIn xs () step = .ok () := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forIn_cons, ok x (by simp)]
      exact ih (fun y hy => ok y (by simp [hy]))
  simp only [checkDecls, payload, sections, Target.Module.flatImports]
  rw [loop (fs.map Decl.slot)]
  · simp [bind, Except.bind, pure, Except.pure]
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    simp [slots f hf]; rfl

private theorem codes (m : Target.Module) (C : Ctx) (cs : List (Target.Code × Nat))
    (h : ∀ p ∈ cs, checkCode m C p.1 p.2 = .ok ()) :
    checkCodes m C cs = .ok () := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    rw [checkCodes, h p (by simp)]
    exact ih (fun q hq => h q (by simp [hq]))

-- Installing function bodies leaves the module context and every entry
-- check unchanged. The declaration checker also verifies the two counts.
private theorem install (m : Target.Module) (cs : List Target.Code) (c : Target.Code) (k : Nat) :
    let out := { m with code := cs }
    checkCode out (moduleCtx out false) c k = checkCode m (moduleCtx m false) c k := rfl

theorem checked (ts : List Signature) (fs : List Decl) (ord : Ordered ts fs)
    (calls : Decl → Tail) (bodies : Bodies fs calls) (R : Reuse) (L : Lower.GC.LEnv)
    (us : Resolve.TypeUses) (F : Silmaril.Wasm.Binary.Core.Forms) :
    let out := payload ts fs calls
    (∀ k f, fs[k]? = some f →
      out.code[k]? = some (calls f).entry ∧
      ∃ g, fs[(calls f).target.toNat]? = some g ∧
        BecomeBody.Compiles ts fs k (calls f).target f g (calls f).site R L us F) ∧
    Validate.checkCodes out (Validate.moduleCtx out false) out.code.zipIdx = .ok () ∧
    Validate.checkModule out false = .ok := by
  let out := payload ts fs calls
  let C := moduleCtx out false
  have each (k : Nat) (f : Decl) (hf : fs[k]? = some f) :
      ∃ g, fs[(calls f).target.toNat]? = some g ∧
        Lower.BecomeBody.Compiles ts fs k (calls f).target f g (calls f).site R L us F := by
    obtain ⟨g, hg, call, src⟩ := bodies f (List.mem_of_getElem? hf)
    exact ⟨g, hg, Lower.BecomeBody.checked ts fs ord k _ f g hf hg _ call src R L us F⟩
  have entry (k : Nat) (f : Decl) (hf : fs[k]? = some f) :
      checkCode out C (calls f).entry k = .ok () := by
    obtain ⟨g, _, _, _, tys, m, s, _, _, _, _, _, _, ok, _⟩ := each k f hf
    exact (install (sections ts fs) out.code _ k).trans ok
  have hc : checkCodes out C out.code.zipIdx = .ok () := by
    apply codes
    rintro ⟨c, k⟩ h
    have hkc := List.mk_mem_zipIdx_iff_getElem?.mp h
    simp only [out, payload, List.getElem?_map] at hkc
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hkc
    exact entry k f hf
  have hd : checkDecls out C = .ok () := by
    apply decls
    intro f hf
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hf
    exact slot (by simp [out, payload, sections, hk]) (entry k f hk)
  have ht : checkTypes out.types = .ok () := types ts
  refine ⟨fun k f hf => ⟨by simp [payload, hf], each k f hf⟩, hc, ?_⟩
  apply checkModule_ok_iff.mpr
  refine ⟨Or.inr (by simp [proposals]), ?_⟩
  change (checkTypes out.types >>= fun _ => checkDecls out C >>= fun _ =>
    checkCodes out C out.code.zipIdx) = .ok ()
  rw [ht, hd, hc]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.BecomeModule
