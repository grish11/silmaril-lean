module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Located
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerFunc.Thms
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.DResolve.Thms

@[expose] public section

/-! Signature checks, both lowering passes, and the final checks for synthesized fields. Explicit
type uses leave the remapping unchanged even at arity zero. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param NumericBody

theorem At.types {n k ts ps} (h : At n k ts ps) :
    ps.map (·.desc.2) = ts.map vt := by
  induction h <;> simp_all [paramAt]

theorem lower_vt (r) (t : Wasm.IntType) : Lower.valType r (vt t) = tval t := by cases t <;> rfl

theorem At.params {n k ts ps} (h : At n k ts ps) (r) :
    ps.map (fun p => (p.desc.1.map (·.desc), Lower.valType r p.desc.2)) =
      if n then bindings ts k else ts.map fun u => (none, tval u) := by
  induction h with
  | nil => cases n <;> rfl
  | cons x l ht ih => cases n <;> simp [paramAt, ih, bindings, lower_vt]

theorem At.lower {F : Frame} {n t ps} (h : At n 0 (F.params t) ps) (r) :
    Lower.funcType r ⟨ps, [vt t]⟩ = sigT F t n := by
  simp [Lower.funcType, sigT, h.params, lower_vt]

private theorem loop {n k ts ps} (h : At n k ts ps)
    (f : ParamAt → List String → Except String (ForInStep (List String)))
    (hf : ∀ j u x l seen, Convert.localName j ∉ seen →
      f (paramAt n j u x l) seen = .ok (.yield (if n then Convert.localName j :: seen else seen)))
    (seen : List String) (hs : ∀ j, k ≤ j → Convert.localName j ∉ seen) :
    ∃ ys, forIn ps seen f = Except.ok ys := by
  induction h generalizing seen with
  | nil => exact ⟨_, rfl⟩
  | @cons k t ts ps x l ht ih =>
    rw [List.forIn_cons, hf _ _ _ _ _ (hs _ (le_refl k))]
    apply ih
    intro j hj
    have ne : Convert.localName j ≠ Convert.localName k := fun e => by
      have := localName_injective e; omega
    cases n <;> simp [hs j (by omega), ne]

theorem At.unique {n k ts ps} (h : At n k ts ps) (rs) :
    Lower.Check.checkUniqueParams ⟨ps, rs⟩ = .ok () := by
  unfold Lower.Check.checkUniqueParams
  dsimp only
  generalize eq : forIn (m := Except String) ps ([] : List String) _ = ys
  have hh : ∃ xs, ys = .ok xs := by
    rw [← eq]
    apply loop h _ _ [] (by simp)
    intro j u x l seen hj
    cases n <;> simp [paramAt, hj] <;> rfl
  obtain ⟨xs, rfl⟩ := hh
  rfl

def typesAt (A B : TyAt) :=
  [(Convert.typeName 0, subAt .i32 A), (Convert.typeName 1, subAt .i64 B),
    ("<string>", Lower.stringType)]

def signature (F : Frame) : Elab.FuncSig := ⟨(F.params F.result).map vt, [vt F.result]⟩

def Signatures (table : List Frame) (env : Elab.ModuleEnv) : Prop :=
  ∀ (i : Nat) G, table[i]? = some G → env.functions.lookup (Convert.funcName i) = some (signature G)

def envAt (F : Frame) (A B : TyAt) : Elab.ModuleEnv :=
  { types := typesAt A B, recGroups := [[Convert.typeName 0], [Convert.typeName 1], ["<string>"]],
    functions := [(Convert.funcName 0, signature F)] }

variable (F : Frame) (name : String) (A B : TyAt) (L : FnAt)
theorem typeName_zero : Convert.typeName 0 = "t_0" := by
  simp only [Convert.typeName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

theorem typeName_one : Convert.typeName 1 = "t_1" := by
  simp only [Convert.typeName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

private theorem collect (hl : At true 0 (F.params F.result) L.params) :
    Lower.collectEnv (moduleAt F name A B L) = .ok (typesAt A B, envAt F A B) := by
  simp only [Lower.collectEnv, moduleAt, fnAt, tyAt, List.forIn_cons, List.forIn_nil,
    Lower.funcSigOf, bind, Except.bind, pure, Except.pure, Lower.sigOf, hl.types, tyNum, typeName_zero, typeName_one, envAt, typesAt]
  with_unfolding_all rfl

private theorem check (ha : At false 0 (F.params .i32) A.params)
    (hb : At false 0 (F.params .i64) B.params) (hl : At true 0 (F.params F.result) L.params) :
    Lower.Check.checkModule (moduleAt F name A B L) = .ok () := by
  have ht : Lower.Check.checkTypeNames (moduleAt F name A B L) = .ok () := by
    simp [Lower.Check.checkTypeNames, moduleAt, tyAt, subAt, fnAt, tyNum, typeName_zero, typeName_one,
      Lower.Check.reservedTypeNames, ha.unique, hb.unique]
    rfl
  unfold Lower.Check.checkModule
  rw [ht]
  simp only [moduleAt, tyAt, fnAt, attr, List.forIn_cons, List.forIn_nil, exports_kfnAt]
  simp [Lower.Check.declaredSigs, hl.unique,
    tyNum, typeName_zero, typeName_one, Lower.Check.reservedTypeNames]
  with_unfolding_all rfl

def contextAt : Lower.FieldCtx :=
  let m := moduleAt F name A B L
  let cfgOf := fun run => Elab.configWith (Lower.funcRefsOf run false) false
  let reuse := Lower.Reuse.top m []
  { types := typesAt A B, env0 := envAt F A B, cfg := cfgOf m, cfgOf,
    lanes := Lower.lanesWith {}, info := { Lower.typeInfo (typesAt A B) with remap := reuse.remap },
    opts := {}, module_ := m, selection := fun _ => none, reuse, scopeImports := [], run := 0 }

theorem remap (x) : (contextAt F name A B L).info.remap x = x := by
  unfold contextAt Lower.Reuse.remap
  dsimp only; split <;> rfl

def Lowers (C : Lower.FieldCtx) (body : List Target.TInstr) : Prop :=
  ∃ ti store cs st, Elab.run C.env0 (Elab.elabFuncWith C.cfg (L.params.map (·.desc))
      [vt F.result] L.body L.field none) = .ok (ti, store) ∧
    ((ti.mapM (Lower.lowerWith C.lanes)).run
      ⟨store, { C.info with sideRemap := fun _ _ => none }⟩).run
        (Fragment.lowerEntry none L.params) = .ok (cs, st) ∧
    cs.flatten = body ∧ st.allocated.reverse = bindings F.locals (F.params F.result).length

theorem ok_bind {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

theorem lower_typeSlot (t) (j : Nat) (T : TyAt) (h : At false 0 (F.params t) T.params)
    (st : Lower.FieldState) (C : Lower.FieldCtx) :
    Lower.lowerLocatedRec (tyAt t T j) st C =
      .ok { st with out := st.out ++ [typeT F t j], prov := st.prov ++ [.leaf C.run] } := by
  simp only [tyAt, Lower.lowerLocatedRec]
  rw [Lower.lowerField.eq_def]
  simp [Lower.recType, Lower.subType, subAt, h.lower, typeT]; rfl

theorem lower_type (t) (T : TyAt) (h : At false 0 (F.params t) T.params)
    (st : Lower.FieldState) (C : Lower.FieldCtx) :
    Lower.lowerLocatedRec (tyAt t T) st C =
      .ok { st with out := st.out ++ [typeT F t], prov := st.prov ++ [.leaf C.run] } :=
  lower_typeSlot F t _ T h st C

theorem lower_fnSlot (i j : Nat) (body) (h : At true 0 (F.params F.result) L.params)
    (C : Lower.FieldCtx) (hg : C.globalsOnly = false) (ho : C.opts.owners = none)
    (hc : C.opts.collectForms = false) (ha : C.allGlobals = []) (hm : ∀ x, C.info.remap x = x)
    (st : Lower.FieldState) (he : st.env = C.env0) (eg : C.env0.globals = [])
    (hl : Lowers F L C body) :
    Lower.lowerLocatedRec (fnAt F.result name L i j) st C =
      .ok { st with out := st.out ++ [funcT F name body i j],
                    prov := st.prov ++ [.func C.run (Lower.stmtNodes (fun _ _ => none)
                      (L.body.flatMap Conditions.instrItems))] } := by
  obtain ⟨ti, store, cs, s, hel, hcode, hcs, hs⟩ := hl
  have lo : Lower.lowerFuncWith C.lanes ⟨store, { C.info with sideRemap := fun _ _ => none }⟩
      ⟨Convert.funcName i, L.id⟩ (some ⟨Convert.typeName j, L.ty⟩)
      (some ⟨L.params, [vt F.result]⟩) ti [attr name L] none = .ok (funcT F name body i j) := by
    unfold Lower.lowerFuncWith
    simp only [Option.map_some, Option.getD_some]
    erw [hcode]
    simp only [bind, Except.bind, pure, Except.pure, Lower.index, hm, h.lower,
      attr, exports_kfnAt, hcs, hs]
    rfl
  simp only [fnAt, Lower.lowerLocatedRec]
  rw [Lower.lowerField.eq_def]
  simp only [hg, ho, hc, ha, he, eg, Bool.false_eq_true, ↓reduceIte, Lower.funcSigOf,
    ok_bind, pure_bind, List.filter_nil, List.append_nil, Lower.liftDiag]
  have update : { C.env0 with globals := [] } = C.env0 := by rw [← eg]
  erw [update]
  erw [hel]
  simp only [Except.mapError, ok_bind, lo]
  simp [attr, funcT, Lower.startFields, Lower.guardedExportFields]
  rfl

theorem lower_fn (i : Nat) (body) (h : At true 0 (F.params F.result) L.params)
    (C : Lower.FieldCtx) (hg : C.globalsOnly = false) (ho : C.opts.owners = none)
    (hc : C.opts.collectForms = false) (ha : C.allGlobals = []) (hm : ∀ x, C.info.remap x = x)
    (st : Lower.FieldState) (he : st.env = C.env0) (eg : C.env0.globals = [])
    (hl : Lowers F L C body) :
    Lower.lowerLocatedRec (fnAt F.result name L i) st C =
      .ok { st with out := st.out ++ [funcT F name body i],
                    prov := st.prov ++ [.func C.run (Lower.stmtNodes (fun _ _ => none)
                      (L.body.flatMap Conditions.instrItems))] } :=
  lower_fnSlot F name L i _ body h C hg ho hc ha hm st he eg hl

def Plain (body : List Target.TInstr) : Prop :=
  (Target.preorderList body).flatMap Lower.typeRefs = [] ∧ Lower.refFuncs (Target.preorderList body) = []

theorem binding_refs (ts : List Wasm.IntType) (k) :
    (bindings ts k).flatMap (fun p => Lower.valRef p.2) = [] := by
  have h (t : Wasm.IntType) : Lower.valRef (tval t) = [] := by cases t <;> rfl
  simp [bindings]
  rintro _ _ t _ _ rfl rfl; exact h t

private theorem refs (body) (hp : Plain body) :
    (lowered F name body).fields.flatMap
      (fun f => Lower.fieldTypeRefs f ++ (Lower.fieldInstrs f).flatMap Lower.typeRefs) =
      [Convert.typeName (tyNum F.result)] := by
  have h (t : Wasm.IntType) : Lower.valRef (tval t) = [] := by cases t <;> rfl
  simp [lowered, typeT, funcT, useT, sigT, Lower.fieldTypeRefs, Lower.fieldTypeRefsRev,
    Lower.fieldTypeRefsLeaf, Lower.fieldInstrs, Lower.fieldInstrsRev, Lower.fieldInstrsLeaf,
    List.reverseAux_eq, h, binding_refs, hp.1]

private theorem synth (body) (hp : Plain body) (r) :
    Lower.synthesizedFields r [] (lowered F name body).fields true = [] := by
  unfold Lower.synthesizedFields
  rw [refs F name body hp]
  have hn (t : Wasm.IntType) :
      ((Convert.typeName (tyNum t)).startsWith "<func:" || Convert.typeName (tyNum t) == "<string>") =
        false := by cases t <;> simp [tyNum, typeName_zero, typeName_one]
  simp [lowered, typeT, funcT, hp.2, hn, show Lower.HashOrder.foldOrder [] = [] from rfl]

theorem At.exactFalse {n k ts ps} (h : At n k ts ps) (t) :
    Lower.Check.funcUsesExact ⟨ps, [vt t]⟩ = false := by
  have hv (u) : Lower.Check.valUsesExact (vt u) = false := by cases u <;> rfl
  induction h <;> simp_all [Lower.Check.funcUsesExact, paramAt]

theorem lower (ha : At false 0 (F.params .i32) A.params)
    (hb : At false 0 (F.params .i64) B.params) (hl : At true 0 (F.params F.result) L.params)
    (body) (hp : Plain body) (h : Lowers F L (contextAt F name A B L) body) :
    Lower.lowerModule (moduleAt F name A B L) = .ok (lowered F name body) := by
  let m := moduleAt F name A B L
  let C := contextAt F name A B L
  let E := envAt F A B
  have hex : Lower.expandSplices m = .ok m := by with_unfolding_all rfl
  have hc : Lower.Check.checkModule m = .ok () := check F name A B L ha hb hl
  have hf : Lower.flattenConditionals m = m := by with_unfolding_all rfl
  have he : Lower.collectEnv m = .ok (typesAt A B, E) := collect F name A B L hl
  have hd : Lower.declaresCustomDescriptors m = false := by with_unfolding_all rfl
  have hon : Lower.customDescriptorsOn m {} = false := by with_unfolding_all rfl
  have hcf : Lower.Check.checkFeatures m false false false = .ok () := by
    simp [Lower.Check.checkFeatures, Lower.Check.usesCustomDescriptors, m, moduleAt, tyAt, subAt,
      fnAt, ha.exactFalse, hb.exactFalse, hl.exactFalse]; rfl
  have hcc : Lower.DeclaredFeatures.checkCompactImports m [] = .ok () := by with_unfolding_all rfl
  have h1 : Lower.lowerFields { C with globalsOnly := true } m { env := E } =
      .ok { env := E, out := [typeT F .i32, typeT F .i64], prov := [.leaf 0, .leaf 0] } := by
    simp only [m, moduleAt, Lower.lowerFields, Lower.lowerFieldsRec, lower_type F _ _ ha,
      lower_type F _ _ hb, ok_bind]
    with_unfolding_all rfl
  have h2 : Lower.lowerFields C m { env := E } =
      .ok { env := E, out := (lowered F name body).fields,
            prov := [.leaf 0, .leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none)
          (L.body.flatMap Conditions.instrItems))] } := by
    simp only [m, moduleAt, Lower.lowerFields, Lower.lowerFieldsRec, lower_type F _ _ ha,
      lower_type F _ _ hb, ok_bind]
    rw [lower_fn F name L 0 body hl C rfl rfl rfl rfl (remap F name A B L) _ rfl rfl h]
    rfl
  change Lower.lowerModule m = _
  unfold Lower.lowerModule Lower.lowerModuleProv Lower.lowerModuleAll
  simp only [hex, hc, hf, he, hd, hon, ok_bind, pure_bind, Option.map_none, Option.getD_none]
  erw [hcf, ok_bind, hcc, ok_bind, h1, ok_bind, h2, ok_bind]
  have hsent : (Convert.typeName (tyNum F.result)).startsWith "<rec-reuse:" = false := by
    cases F.result <;> simp [tyNum, typeName_zero, typeName_one]
  have hsig : Lower.Reuse.sigsOf m = [] := rfl
  have hcond : Lower.hasConditionalField m = false := by with_unfolding_all rfl
  simp only [refs F name body hp, List.find?_cons, hsent, List.find?_nil, hsig, hcond,
    Bool.not_false, synth F name body hp, List.append_nil]
  with_unfolding_all rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
