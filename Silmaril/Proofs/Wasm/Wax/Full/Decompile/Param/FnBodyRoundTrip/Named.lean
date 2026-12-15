module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Named
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFnBodyRoundTrip

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse (attrKinds exportAttr frun_attrList_one)

private theorem spelling (t : Wasm.IntType) : (intSpelling t).name = tyName t := by
  cases t <;> rfl

private theorem named_tokens : ∀ ps, pListToks (namedItems ps) = paramsToks ps
  | [] => rfl
  | [_] => rfl
  | p :: q :: ps => by
    change p.toks ++ .comma :: pListToks (namedItems (q :: ps)) = _
    rw [named_tokens]; rfl

private theorem decl {ts : Array LToken} {i s : Nat} {f tn : String} {ps : List SParam}
    {T : SType} {r : List Token}
    (h : (KL ts).drop i = .ident f :: .colon :: .ident tn ::
      (.lparen :: (paramsToks ps ++ .rparen :: (resToks (some T) ++ .lbrace :: r)))) :
    ∃ l₁ l₂ ft, frun (funDecl ts s) i =
        .ok ((⟨f, l₁⟩, some ⟨tn, l₂⟩, some ft, false), i + 7 + (paramsToks ps).length) ∧
      ft.params.map pview = ps.map SParam.view ∧ ft.results = [T.full] := by
  obtain ⟨l₁, hi⟩ := frun_ident h
  have h1 := fdrop_succ h
  have h2 := fdrop_succ h1
  obtain ⟨l₂, hi2⟩ := frun_ident h2
  have h3 := fdrop_succ h2
  obtain ⟨ft, hft, hp, hr⟩ := frun_funcType h3
  rw [show i + 1 + 1 + 1 + 1 + (paramsToks ps).length + 1 + (resToks (some T)).length =
    i + 7 + (paramsToks ps).length by simp [resToks]; omega] at hft
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 7 + (paramsToks ps).length)
  refine ⟨l₁, l₂, ft, ?_, hp, hr⟩
  simp only [funDecl, frun_bind, hi, frun_accept_no (u := .bang) h1 (by simp),
    frun_accept_yes h1, frun_accept_no (u := .bang) h2 (by simp), hi2, Bool.false_eq_true,
    ↓reduceIte, frun_pure, frun_peek h3, beq_self_eq_true, frun_map, hft, hsp, Bool.and_false,
    declSign, liftE, Bool.or_false]

private theorem signature {ft : FuncType} {ps : List SParam} {t : SType}
    (hp : ft.params.map pview = ps.map SParam.view) (hr : ft.results = [t.full]) :
    relocFuncType Loc.dummy ft = funcTypeP (namedItems ps) [t] := by
  let loc (p : Option String × ValType) : Located (Option Ident × ValType) :=
    Convert.L (p.1.map Convert.ident, relocValType Loc.dummy p.2)
  have eq := congrArg (List.map loc) hp
  simp only [List.map_map, Function.comp_def, loc, pview, SParam.view, Option.map_map] at eq
  have fix (s : SType) : relocValType Loc.dummy s.full = s.full := by cases s <;> rfl
  simp only [fix] at eq
  unfold relocFuncType funcTypeP namedItems
  simp only [hr, List.map_cons, List.map_nil, fix, List.map_map]
  exact congrArg (fun p => FuncType.mk p [t.full]) eq

private def tokens (name f tn : String) (ps : List SParam) (t : Wasm.IntType)
    (s : BodyStmt) (ss : List BodyStmt) :=
  expToks (some name) ++ .fn :: headKinds f tn (namedItems ps) t ++ fbKinds s ss ++ [.rbrace]

private theorem cursor (name f tn : String) (ps : List SParam) (t : Wasm.IntType)
    (s : BodyStmt) (ss : List BodyStmt) (hs : ∀ x ∈ s :: ss, StmtRT x) :
    FieldCursor (tokens name f tn ps t s ss) (fbFuel s ss + 5)
      (namedTarget name f tn ps t (fbWax s ss)) := by
  intro ts i k r h
  let n := k + fbFuel s ss
  let b := i + 6 + 1 + 7 + (paramsToks ps).length
  have h0 : (KL ts).drop i = attrKinds name.toUTF8.toList ++ .fn :: .ident f :: .colon ::
      .ident tn :: .lparen :: (paramsToks ps ++ .rparen :: (resToks (some (intSpelling t)) ++
        .lbrace :: (fbKinds s ss ++ .rbrace :: r))) := by
    rw [h]; simp [tokens, headKinds, named_tokens, expToks, ExportGlobalParse.exportToks,
      attrKinds, resToks, spelling]
  obtain ⟨l₃, l₄, hal⟩ := frun_attrList_one (n := n) h0
  have hd := fdrop_add (l := attrKinds name.toUTF8.toList) h0
  simp only [attrKinds, List.length_cons, List.length_nil] at hd
  obtain ⟨start, hstart⟩ := frun_startPos ts i
  obtain ⟨ds, hds⟩ := frun_startPos ts (i + 6)
  obtain ⟨l₁, l₂, ft, hfd, hp, hrr⟩ := decl (s := ds) (fdrop_succ hd)
  have hb : (KL ts).drop b = .lbrace :: (fbKinds s ss ++ .rbrace :: r) := by
    have eq := fdrop_add (l := [.fn, .ident f, .colon, .ident tn, .lparen] ++ paramsToks ps ++
      [.rparen, .arrow, .ident (tyName t)]) (r := .lbrace :: (fbKinds s ss ++ .rbrace :: r))
      (ts := ts) (i := i + 6) (by rw [hd]; simp [resToks, spelling])
    rw [← eq]; congr 1; simp [b]; omega
  obtain ⟨ys, hsl, hw, hr⟩ := stmtList_body (n := n + 2) (fun x hx => (hs x hx).2.2.2)
    (by omega) (fdrop_succ hb)
  obtain ⟨sp, hdef⟩ := BoundBlkParse.frun_definition_list (n := n + 2) (s := start)
    (attrs := [exportAttr name.toUTF8.toList l₃ l₄]) hd hds hfd hb hsl hr
  simp only [attrKinds, List.cons_append, List.nil_append] at h0
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
  refine ⟨⟨.func ⟨f, l₁⟩ (some ⟨tn, l₂⟩) (some ft) (none, ys)
    [exportAttr name.toUTF8.toList l₃ l₄], sp⟩, ?_, ?_⟩
  · rw [show k + (fbFuel s ss + 5) = n + 4 + 1 by omega]
    have hal' : frun (attrList ts (n + 4)) i = _ := hal
    have hdef' : frun (definition ts (n + 4) start [exportAttr name.toUTF8.toList l₃ l₄])
        (i + 6) = _ := hdef
    simp only [moduleField, frun_bind, hstart, frun_peek h0, frun_peek2 h0, hpk2, htok2,
      hal', hdef', frun_pure]
    congr 2
    simp [tokens, expToks, ExportGlobalParse.exportToks, headKinds, named_tokens, b]; omega
  · simp only [relocLocatedField, relocField, Option.map_some, signature hp hrr, List.map_cons,
      List.map_nil, reloc_exportAttr, BodyModuleParse.relocInstrs_eq_map, hw]
    rfl

open Silmaril.Wasm.Wax.Full.LexInt

private def line (name f tn : String) (ps : List SParam) (t : Wasm.IntType)
    (s : BodyStmt) (ss : List BodyStmt) :=
  expText (some name) ++ "fn " ++ f ++ ": " ++ tn ++ "(" ++ pListText (namedItems ps) ++
    ") -> " ++ tyName t ++ " {\n    " ++ String.ofList (fbLit s ss) ++ ";\n}\n"

private theorem line_toList (name f tn : String) (ps : List SParam) (t : Wasm.IntType) (s : BodyStmt)
    (ss : List BodyStmt) :
    (line name f tn ps t s ss).toList = (expText (some name)).toList ++ (['f', 'n', ' '] ++ f.toList ++
      [':', ' '] ++ tn.toList ++ ['('] ++
      (pListText (namedItems ps)).toList ++
      [')', ' ', '-', '>', ' '] ++ (tyName t).toList ++ [' ', '{'] ++
      '\n' :: (List.replicate 4 ' ' ++ fbLit s ss ++ ";\n}\n".toList)) := by
  simp [line, String.toList_append, List.replicate]

private theorem lex_line (name f tn : String) (ps : List SParam) (t : Wasm.IntType) (s : BodyStmt)
    (ss : List BodyStmt) (hn : NamesOk (namedItems ps)) (hf : IdentOk f ':' = true) (htn : IdentOk tn '(' = true)
    (hs : ∀ x ∈ s :: ss, StmtLex x.lex) :
    TextSeg (line name f tn ps t s ss) (tokens name f tn ps t s ss) := by
  intro src pre X hX
  rw [line_toList] at hX
  have hlen : (line name f tn ps t s ss).length = (line name f tn ps t s ss).toList.length :=
    String.length_toList.symm
  rw [hlen, line_toList]
  obtain ⟨n1, s1⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.seg_exportLine
    (src := src) name (pre := pre) (by rw [hX]; simp [expText]; rfl)
  obtain ⟨n2, s2⟩ := seg_fnRestP (src := src) f tn t (namedItems ps) hn s ss hf htn hs
    (pre := pre ++ (ExportGlobalRoundTrip.exportText name).toList) (X := X)
    (by rw [hX]; simp [expText])
  have hEL : (ExportGlobalRoundTrip.exportText name).toList.length =
      (ExportGlobalRoundTrip.exportText name).length := String.length_toList
  simp only [List.length_append, hEL] at s2
  refine ⟨_, (RunSeg.seq s1 s2 rfl).congr rfl ?_ rfl ?_⟩
  · simp [expText, hEL]; omega
  · simp [tokens, expToks]

open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip in
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip in
private theorem ascii_line (name f tn : String) (ps : List SParam) (t : Wasm.IntType) (s : BodyStmt)
    (ss : List BodyStmt) (hn : NamesOk (namedItems ps)) (hf : IdentOk f ':' = true) (htn : IdentOk tn '(' = true)
    (hs : ∀ x ∈ s :: ss, StmtLex x.lex) :
    ∀ c ∈ (line name f tn ps t s ss).toList, c.toNat < 128 := by
  have hE : ∀ c ∈ (expText (some name)).toList, c.toNat < 128 :=
    asc_append (asc_append (by decide) (StringLit.stringLit_ascii _)) (by decide)
  have hP := FuncTypeParamsRoundTrip.asc_pList _ hn
  have hT : ∀ c ∈ (tyName t).toList, c.toNat < 128 := by cases t <;> decide
  have hL : ∀ c ∈ fbLit s ss, c.toNat < 128 :=
    Proofs.Wasm.Wax.Full.LexInt.StmtRun.stmtsLit_ascii s.lex (ss.map BodyStmt.lex) (hs s (by simp))
      (fun e he => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        exact hs x (by simp [hx]))
  have hF := identOk_ascii hf
  have hN := identOk_ascii htn
  intro c hc
  simp only [line, String.toList_append, String.toList_ofList, List.mem_append] at hc
  rcases hc with (((((((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc)

  all_goals first
    | exact hP c hc | exact hE c hc | exact hF c hc | exact hN c hc | exact hT c hc | exact hL c hc
    | (revert c; decide)

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip in
private theorem render_line (name f tn : String) (ps : List SParam) (t : Wasm.IntType)
    (s : BodyStmt) (ss : List BodyStmt) (hs : ∀ x ∈ s :: ss, StmtRT x) :
    Render.field (namedTarget name f tn ps t (fbWax s ss)).desc = .ok (line name f tn ps t s ss) := by
  have h := stmts_fb ss s (fun x hx => (hs x hx).1)
  have hne : ("    " ++ String.ofList (fbLit s ss) ++ ";\n") ≠ "" := by
    rw [ne_eq, ← String.toList_inj]; simp
  simp only [namedTarget, Render.field, Convert.L, Located.noLoc, Convert.ident, attributes_exp,
    Render.funcType, funcTypeP, Render.braced, h, Render.resultType, List.map_cons, List.map_nil,
    valType_sType, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
    List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  rw [FuncTypeParamsRoundTrip.mapM_pItems _ (fun p => by
    obtain ⟨x, T⟩ := p
    cases x <;> simp [pItemLoc, pItemText, valType_sType, toString])]
  simp only [bind, Except.bind, pure, Except.pure, hne, String.isEmpty_iff, ↓reduceIte]
  apply congrArg Except.ok
  apply String.ext
  simp [line, Render.indent, pListText, String.toList_append, toString, spelling]

theorem named_field (name f tn : String) (ps : List SParam) (t : Wasm.IntType)
    (s : BodyStmt) (ss : List BodyStmt) (hn : NamesOk (namedItems ps))
    (hf : IdentOk f ':' = true) (ht : IdentOk tn '(' = true) (hs : ∀ x ∈ s :: ss, StmtRT x) :
    ∃ seg text, FieldRT seg text ∧ seg.target = namedTarget name f tn ps t (fbWax s ss) := by
  refine ⟨⟨tokens name f tn ps t s ss, fbFuel s ss + 5, _⟩, _, ⟨render_line _ _ _ _ _ _ _ hs,
    ascii_line _ _ _ _ _ _ _ hn hf ht (fun x hx => (hs x hx).2.1),
    lex_line _ _ _ _ _ _ _ hn hf ht (fun x hx => (hs x hx).2.1),
    ⟨.sharp, _, rfl, by decide, by decide⟩, ?_, cursor _ _ _ _ _ _ _ hs⟩, rfl⟩
  have hb := fbFuel_le ss s (fun x hx => (hs x hx).2.2.1)
  simp only [tokens, List.length_append, List.length_cons, List.length_nil]
  omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
