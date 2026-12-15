module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Module
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.PairResolve
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param NumericBody

def located (P : Pair) (A B : TyAt) (L M : FnAt) : Module Loc :=
  [tyAt .i32 A, tyAt .i64 B, fnAt .i32 (P.name .i32) L 0, fnAt .i64 (P.name .i64) M 1]

def Shaped (P : Pair) (t : Wasm.IntType) (L : FnAt) (ws : List (Instr Loc)) : Prop :=
  At true 0 (P.params t) L.params ∧
    relocInstrs Loc.dummy L.body = declsOf (P.params t).length ((P.locals t).map Wasm.NumType.int) ++ ws

theorem locate {P : Pair} {us vs p} (h : relocModule Loc.dummy p = P.ast us vs) :
    ∃ A B L M, p = located P A B L M ∧ At false 0 (P.params .i32) A.params ∧
      At false 0 (P.params .i64) B.params ∧ Shaped P .i32 L us ∧ Shaped P .i64 M vs := by
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;>
    simp [relocModule, relocLocatedFields, Pair.ast] at h
  obtain ⟨A, rfl, ha⟩ := ty_inv (P.frame .i32) .i32 a h.1
  obtain ⟨B, rfl, hb⟩ := ty_inv (P.frame .i64) .i64 b h.2.1
  obtain ⟨L, rfl, hl, he⟩ := fn_inv (P.frame .i32) 0 (P.name .i32) _ c h.2.2.1
  obtain ⟨M, rfl, hm, hf⟩ := fn_inv (P.frame .i64) 1 (P.name .i64) _ d h.2.2.2
  exact ⟨A, B, L, M, rfl, ha, hb, ⟨hl, he⟩, ⟨hm, hf⟩⟩

variable (P : Pair) (A B : TyAt) (L M : FnAt)

def env : Elab.ModuleEnv :=
  { envAt (P.frame .i32) A B with functions :=
      [(Convert.funcName 0, signature (P.frame .i32)), (Convert.funcName 1, signature (P.frame .i64))] }

private theorem distinct : Convert.funcName 1 ≠ Convert.funcName 0 :=
  fun e => Nat.one_ne_zero (funcName_inj e)

theorem signatures : Signatures P.table (env P A B) := by
  intro j G h
  rcases j with _ | _ | j <;> simp [Pair.table] at h
  all_goals subst G; simp [env, List.lookup_cons, beq_false_of_ne distinct]

private theorem collect (hl : At true 0 (P.params .i32) L.params) (hm : At true 0 (P.params .i64) M.params) :
    Lower.collectEnv (located P A B L M) = .ok (typesAt A B, env P A B) := by
  simp only [Lower.collectEnv, located, fnAt, tyAt, List.forIn_cons, List.forIn_nil, Lower.funcSigOf,
    bind, Except.bind, pure, Except.pure, Lower.sigOf, hl.types, hm.types, tyNum, typeName_zero,
    typeName_one, env, envAt, typesAt]
  with_unfolding_all rfl

private theorem check (ha : At false 0 (P.params .i32) A.params) (hb : At false 0 (P.params .i64) B.params)
    (hl : At true 0 (P.params .i32) L.params) (hm : At true 0 (P.params .i64) M.params)
    (hn : P.name .i32 ≠ P.name .i64) :
    Lower.Check.checkModule (located P A B L M) = .ok () := by
  have ht : Lower.Check.checkTypeNames (located P A B L M) = .ok () := by
    simp [Lower.Check.checkTypeNames, located, tyAt, subAt, fnAt, tyNum, typeName_zero, typeName_one,
      Lower.Check.reservedTypeNames, ha.unique, hb.unique]
    rfl
  unfold Lower.Check.checkModule
  rw [ht]
  have attrs (n l) : Lower.Check.checkAttrs ["export", "start", "priority", "optimization", "run_once"]
      [attr n l] = .ok () := by with_unfolding_all rfl
  have prio (n l) : Lower.Check.checkPriority [attr n l] = .ok () := by with_unfolding_all rfl
  simp only [located, tyAt, fnAt, List.forIn_cons, List.forIn_nil, Lower.Check.allowedAttrs, attrs, prio]
  simp only [attr, exports_kfnAt]
  simp [Lower.Check.declaredSigs, hl.unique, hm.unique, subAt, tyNum, typeName_zero, typeName_one,
    Lower.Check.reservedTypeNames, ok_bind, Lower.Check.checkModule.dup, hn]
  with_unfolding_all rfl

def fields : Lower.FieldCtx :=
  let m := located P A B L M
  let cfgOf := fun run => Elab.configWith (Lower.funcRefsOf run false) false
  let reuse := Lower.Reuse.top m []
  { types := typesAt A B, env0 := env P A B, cfg := cfgOf m, cfgOf,
    lanes := Lower.lanesWith {}, info := { Lower.typeInfo (typesAt A B) with remap := reuse.remap },
    opts := {}, module_ := m, selection := fun _ => none, reuse, scopeImports := [], run := 0 }

theorem remap (x) : (fields P A B L M).info.remap x = x := by
  unfold fields Lower.Reuse.remap
  dsimp only; split <;> rfl

private theorem refs {a b} (h : Plain a) (g : Plain b) :
    (text P a b).fields.flatMap
      (fun f => Lower.fieldTypeRefs f ++ (Lower.fieldInstrs f).flatMap Lower.typeRefs) =
      [Convert.typeName 0, Convert.typeName 1] := by
  have v (t : Wasm.IntType) : Lower.valRef (tval t) = [] := by cases t <;> rfl
  simp [text, typeT, funcT, useT, sigT, Lower.fieldTypeRefs, Lower.fieldTypeRefsRev,
    Lower.fieldTypeRefsLeaf, Lower.fieldInstrs, Lower.fieldInstrsRev, Lower.fieldInstrsLeaf,
    List.reverseAux_eq, v, binding_refs, h.1, g.1, Pair.frame, tyNum]

private theorem synth {a b} (h : Plain a) (g : Plain b) (r) :
    Lower.synthesizedFields r [] (text P a b).fields true = [] := by
  unfold Lower.synthesizedFields
  rw [refs P h g]
  simp [text, typeT, funcT, h.2, g.2, typeName_zero, typeName_one,
    show Lower.HashOrder.foldOrder [] = [] from rfl]

theorem lower (ha : At false 0 (P.params .i32) A.params) (hb : At false 0 (P.params .i64) B.params)
    (hl : At true 0 (P.params .i32) L.params) (hm : At true 0 (P.params .i64) M.params)
    (hn : P.name .i32 ≠ P.name .i64) {a b} (h : Plain a) (g : Plain b)
    (u : Lowers (P.frame .i32) L (fields P A B L M) a)
    (v : Lowers (P.frame .i64) M (fields P A B L M) b) :
    Lower.lowerModule (located P A B L M) = .ok (text P a b) := by
  let m := located P A B L M
  let C := fields P A B L M
  let E := env P A B
  have hex : Lower.expandSplices m = .ok m := by with_unfolding_all rfl
  have hc : Lower.Check.checkModule m = .ok () := check P A B L M ha hb hl hm hn
  have hf : Lower.flattenConditionals m = m := by with_unfolding_all rfl
  have he : Lower.collectEnv m = .ok (typesAt A B, E) := collect P A B L M hl hm
  have hd : Lower.declaresCustomDescriptors m = false := by with_unfolding_all rfl
  have hon : Lower.customDescriptorsOn m {} = false := by with_unfolding_all rfl
  have hcf : Lower.Check.checkFeatures m false false false = .ok () := by
    simp [Lower.Check.checkFeatures, Lower.Check.usesCustomDescriptors, m, located, tyAt, subAt,
      fnAt, ha.exactFalse, hb.exactFalse, hl.exactFalse, hm.exactFalse]; rfl
  have hcc : Lower.DeclaredFeatures.checkCompactImports m [] = .ok () := by with_unfolding_all rfl
  have ta := lower_type (P.frame .i32) .i32 A ha
  have tb := lower_type (P.frame .i64) .i64 B hb
  have h1 : Lower.lowerFields { C with globalsOnly := true } m { env := E } =
      .ok { env := E, out := [typeT (P.frame .i32) .i32, typeT (P.frame .i64) .i64],
            prov := [.leaf 0, .leaf 0] } := by
    simp only [m, located, Lower.lowerFields, Lower.lowerFieldsRec, ta, tb, ok_bind]
    with_unfolding_all rfl
  have h2 : Lower.lowerFields C m { env := E } =
      .ok { env := E, out := (text P a b).fields,
            prov := [.leaf 0, .leaf 0,
              .func 0 (Lower.stmtNodes (fun _ _ => none) (L.body.flatMap Conditions.instrItems)),
              .func 0 (Lower.stmtNodes (fun _ _ => none) (M.body.flatMap Conditions.instrItems))] } := by
    simp only [m, located, Lower.lowerFields, Lower.lowerFieldsRec, ta, tb, ok_bind]
    erw [lower_fn (P.frame .i32) _ L 0 a hl C rfl rfl rfl rfl (remap P A B L M) _ rfl rfl u,
      ok_bind, lower_fn (P.frame .i64) _ M 1 b hm C rfl rfl rfl rfl (remap P A B L M) _ rfl rfl v]
    rfl
  change Lower.lowerModule m = _
  unfold Lower.lowerModule Lower.lowerModuleProv Lower.lowerModuleAll
  simp only [hex, hc, hf, he, hd, hon, ok_bind, pure_bind, Option.map_none, Option.getD_none]
  erw [hcf, ok_bind, hcc, ok_bind, h1, ok_bind, h2, ok_bind]
  have hsig : Lower.Reuse.sigsOf m = [] := rfl
  have hcond : Lower.hasConditionalField m = false := by with_unfolding_all rfl
  have h0 : (Convert.typeName 0).startsWith "<rec-reuse:" = false := by simp [typeName_zero]
  have hx : (Convert.typeName 1).startsWith "<rec-reuse:" = false := by simp [typeName_one]
  simp only [refs P h g, List.find?_cons, h0, hx, List.find?_nil, hsig, hcond,
    Bool.not_false, synth P h g, List.append_nil]
  with_unfolding_all rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two
