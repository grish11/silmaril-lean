module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Resolve
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms

@[expose] public section

/-! Invert relocation while retaining all parser locations. Each parameter vector relates the
located syntax to its ordered integer widths. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param NumericBody

abbrev ParamAt := Located (Option Ident × ValType)

def vt (t : Wasm.IntType) := Convert.numType (.int t)

def paramAt (n : Bool) (k : Nat) (t : Wasm.IntType) (x l : Loc) : ParamAt :=
  ⟨(if n then some ⟨Convert.localName k, x⟩ else none, vt t), l⟩

inductive At (n : Bool) : Nat → List Wasm.IntType → List ParamAt → Prop
  | nil k : At n k [] []
  | cons {k t ts ps} (x l) (tail : At n (k + 1) ts ps) : At n k (t :: ts) (paramAt n k t x l :: ps)

structure TyAt where
  field : Loc
  entry : Loc
  id : Loc
  params : List ParamAt

def subAt (t : Wasm.IntType) (L : TyAt) : SubType :=
  ⟨.func ⟨L.params, [vt t]⟩, none, true, none, none⟩

def tyAt (t : Wasm.IntType) (L : TyAt) (j := tyNum t) : Located (ModuleField Loc) :=
  ⟨.type_ [⟨(⟨Convert.typeName j, L.id⟩, subAt t L), L.entry⟩], L.field⟩

structure FnAt where
  field : Loc
  id : Loc
  ty : Loc
  params : List ParamAt
  attrVal : Loc
  attrSpan : Loc
  body : List (Instr Loc)

def attr (name : String) (L : FnAt) : Attribute :=
  ⟨"export", some (.mk (.string none name.toUTF8.toList) L.attrVal {}), none, L.attrSpan⟩

def fnAt (t : Wasm.IntType) (name : String) (L : FnAt) (i : Nat := 0) (j := tyNum t) : Located (ModuleField Loc) :=
  ⟨.func ⟨Convert.funcName i, L.id⟩ (some ⟨Convert.typeName j, L.ty⟩)
    (some ⟨L.params, [vt t]⟩) (none, L.body) [attr name L], L.field⟩

def moduleAt (F : Frame) (name : String) (A B : TyAt) (L : FnAt) : Module Loc :=
  [tyAt .i32 A, tyAt .i64 B, fnAt F.result name L]

private def eraseParam (p : ParamAt) : ParamAt :=
  ⟨(p.desc.1.map (relocIdent Loc.dummy), relocValType Loc.dummy p.desc.2), Loc.dummy⟩

private def canonical (n : Bool) (ts : List Wasm.IntType) (k : Nat) :=
  (ts.zipIdx k).map fun p => paramAt n p.2 p.1 Loc.dummy Loc.dummy

private theorem ident_inv {x : Ident} {s : String} (h : relocIdent Loc.dummy x = Convert.ident s) :
    x = ⟨s, x.loc⟩ := by
  obtain ⟨d, l⟩ := x
  simp only [relocIdent, Convert.ident, Convert.L, Located.noLoc, Located.mk.injEq] at h
  simp [h.1]

private theorem valType_num {v : ValType} {t : Silmaril.Wasm.IntType}
    (h : relocValType Loc.dummy v = Convert.numType (.int t)) : v = Convert.numType (.int t) := by
  cases t <;> cases v <;> simp_all [relocValType, Convert.numType]

private theorem at_inv {n} {ts : List Wasm.IntType} {ps : List ParamAt} {k}
    (h : ps.map eraseParam = canonical n ts k) : At n k ts ps := by
  induction ts generalizing ps k with
  | nil => simp [canonical] at h; subst ps; exact .nil k
  | cons t ts ih =>
    cases ps with
    | nil => simp [canonical] at h
    | cons p ps =>
      change eraseParam p :: ps.map eraseParam = paramAt n k t _ _ :: canonical n ts (k + 1) at h
      obtain ⟨hp, ht⟩ := List.cons.inj h
      obtain ⟨⟨o, v⟩, l⟩ := p
      have hv := valType_num (congrArg (fun a => a.desc.2) hp)
      change v = vt t at hv
      subst v
      cases n <;> cases o <;> simp [eraseParam, paramAt] at hp
      · exact At.cons Loc.dummy l (ih ht)
      · rename_i x
        rw [ident_inv hp.1]
        exact At.cons x.loc l (ih ht)

theorem ty_invSlot (F : Frame) (j : Nat) (t : Wasm.IntType) (f : Located (ModuleField Loc))
    (hf : relocLocatedField Loc.dummy f = sigTypeField j (F.sig t)) :
    ∃ L, f = tyAt t L j ∧ At false 0 (F.params t) L.params := by
  obtain ⟨d, floc⟩ := f
  simp only [relocLocatedField, sigTypeField, Frame.sig, Convert.L, Located.noLoc, Located.mk.injEq] at hf
  obtain ⟨hd, -⟩ := hf
  cases d <;> simp only [relocField, reduceCtorEq, ModuleField.type_.injEq] at hd
  rename_i r
  rcases r with _ | ⟨⟨⟨x, ⟨ty, sup, fin, desc, descr⟩⟩, le⟩, _ | _⟩ <;>
    simp [relocRecType] at hd
  obtain ⟨hx, hs⟩ := hd
  have hx' := ident_inv (s := Convert.typeName j) (by simpa [Convert.ident, Convert.L,
    Located.noLoc] using hx)
  simp only [relocSubType, SubType.mk.injEq] at hs
  obtain ⟨hty, hsup, hfin, hdesc, hdescr⟩ := hs
  cases sup <;> simp at hsup
  cases desc <;> simp at hdesc
  cases descr <;> simp at hdescr
  subst hfin
  cases ty <;> simp only [relocCompType, reduceCtorEq, CompType.func.injEq] at hty
  rename_i s
  obtain ⟨ps, rs⟩ := s
  simp only [relocFuncType, FuncType.mk.injEq] at hty
  obtain ⟨hp, hr⟩ := hty
  rcases rs with _ | ⟨r, _ | _⟩ <;> simp at hr
  refine ⟨⟨floc, le, x.loc, ps⟩, ?_, at_inv ?_⟩
  · rw [hx', valType_num hr]; rfl
  · change ps.map eraseParam = _ at hp
    rw [hp]
    unfold canonical
    apply List.ext_getElem (by simp)
    intros; simp [paramAt, vt]

theorem ty_inv (F : Frame) (t : Wasm.IntType) (f : Located (ModuleField Loc))
    (hf : relocLocatedField Loc.dummy f = sigTypeField (tyNum t) (F.sig t)) :
    ∃ L, f = tyAt t L ∧ At false 0 (F.params t) L.params :=
  ty_invSlot F _ t f hf

theorem fn_invSlot (F : Frame) (i j : Nat) (name : String) (body : List (Instr Loc))
    (f : Located (ModuleField Loc))
    (hf : relocLocatedField Loc.dummy f = Convert.L (.func (Convert.ident (Convert.funcName i))
      (some (Convert.ident (Convert.typeName j))) (some (sigFuncType (F.sig F.result)))
      (none, body) [Convert.stringAttr "export" name])) :
    ∃ L, f = fnAt F.result name L i j ∧ At true 0 (F.params F.result) L.params ∧
      relocInstrs Loc.dummy L.body = body := by
  obtain ⟨d, floc⟩ := f
  simp only [relocLocatedField, sigFuncType, Frame.sig, Convert.L, Located.noLoc, Located.mk.injEq] at hf
  obtain ⟨hd, -⟩ := hf
  cases d <;> simp only [relocField, reduceCtorEq] at hd
  rename_i x ty s body as
  obtain ⟨lb, bs⟩ := body
  simp only [ModuleField.func.injEq, Prod.mk.injEq] at hd
  obtain ⟨hx, hty, hs, ⟨hlb, hbs⟩, has⟩ := hd
  have hx' := ident_inv hx
  cases ty <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at hty
  rename_i ty
  have hty' := ident_inv hty
  cases s <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at hs
  rename_i s
  cases lb <;> simp only [Option.map, reduceCtorEq] at hlb
  obtain ⟨ps, rs⟩ := s
  simp only [relocFuncType, FuncType.mk.injEq] at hs
  obtain ⟨hp, hr⟩ := hs
  rcases rs with _ | ⟨r, _ | _⟩ <;> simp at hr
  rcases as with _ | ⟨⟨an, av, ag, asp⟩, _ | _⟩ <;> simp [Convert.stringAttr] at has
  simp only [relocAttribute, Attribute.mk.injEq] at has
  obtain ⟨han, hav, hag, -⟩ := has
  subst han
  cases ag <;> simp at hag
  cases av <;> simp [relocOptInstr] at hav
  rename_i v
  obtain ⟨lv, rfl⟩ := ConstReloc.string_inv (l' := Loc.dummy)
    (by simpa [Convert.mk, Instr.noLoc, Instr.ofDesc] using hav)
  refine ⟨⟨floc, x.loc, ty.loc, ps, lv, asp, bs⟩, ?_, at_inv ?_, hbs⟩
  · rw [hx', hty', valType_num hr]; rfl
  · change ps.map eraseParam = _ at hp
    rw [hp]
    unfold canonical
    apply List.ext_getElem (by simp)
    intros; simp [paramAt, vt, Convert.L, Convert.ident, Located.noLoc]

theorem fn_inv (F : Frame) (i : Nat) (name : String) (body : List (Instr Loc))
    (f : Located (ModuleField Loc))
    (hf : relocLocatedField Loc.dummy f = Convert.L (.func (Convert.ident (Convert.funcName i))
      (some (Convert.ident (Convert.typeName (tyNum F.result)))) (some (sigFuncType (F.sig F.result)))
      (none, body) [Convert.stringAttr "export" name])) :
    ∃ L, f = fnAt F.result name L i ∧ At true 0 (F.params F.result) L.params ∧
      relocInstrs Loc.dummy L.body = body :=
  fn_invSlot F i _ name body f hf

theorem locate {F : Frame} {name ws p} (h : relocModule Loc.dummy p = F.ast name ws) :
    ∃ A B L, p = moduleAt F name A B L ∧ At false 0 (F.params .i32) A.params ∧
      At false 0 (F.params .i64) B.params ∧ At true 0 (F.params F.result) L.params ∧
      relocInstrs Loc.dummy L.body = declsOf (F.params F.result).length
        (F.locals.map Wasm.NumType.int) ++ ws := by
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;>
    simp [relocModule, relocLocatedFields, Frame.ast] at h
  obtain ⟨A, rfl, ha⟩ := ty_inv F .i32 a h.1
  obtain ⟨B, rfl, hb⟩ := ty_inv F .i64 b h.2.1
  obtain ⟨L, rfl, hl, he⟩ := fn_inv F 0 name _ c h.2.2
  exact ⟨A, B, L, rfl, ha, hb, hl, he⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
