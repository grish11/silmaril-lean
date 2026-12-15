module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.Names
import all Init.Data.Range.Basic

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile.StructPair.Source
open Silmaril.Wasm.Wax.Full.Decompile.Convert (typeName)
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

private def link (j : Nat) (loc : Loc) : FieldType :=
  ⟨false, .value (.ref ⟨true, .type_ ⟨typeName j, loc⟩⟩)⟩

private theorem field_read {ts : Array LToken} {i j : Nat} {r : List Token}
    (h : (KL ts).drop i = .ampersand :: .questionmark :: .ident (typeName j) :: r) :
    ∃ loc, frun (fieldType ts) i = .ok (link j loc, i + 3) := by
  have h1 := fdrop_succ h
  have h2 := fdrop_succ h1
  obtain ⟨_, hs⟩ := frun_startPos ts i
  obtain ⟨_, ha⟩ := frun_expect (w := "a reference type") h
  obtain ⟨l, hl⟩ := frun_ident h2
  refine ⟨l, ?_⟩
  simp only [fieldType, storageType, refType, heapType, frun_bind, frun_pure, hs, ha,
    frun_accept_no (u := .mut_) h (by simp), frun_peek h, frun_accept_yes h1,
    frun_accept_no (u := .bang) h2 (by simp), frun_peek h2, beq_iff_eq, reduceCtorEq,
    Bool.false_eq_true, ↓reduceIte, hl, concrete, Option.getD_none]
  rfl

private theorem range_size (n : Nat) :
    ([:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]

private theorem struct_read {ts : Array LToken} {i j : Nat} {r : List Token}
    (h : (KL ts).drop i = .lbrace :: .ident "next" :: .colon :: .ampersand ::
      .questionmark :: .ident (typeName j) :: .rbrace :: r) :
    ∃ a b c, frun (structType ts) i = .ok ([⟨(⟨"next", a⟩, link j b), c⟩], i + 7) := by
  have h1 := fdrop_succ h
  have h2 := fdrop_succ h1
  have h3 := fdrop_succ h2
  have h6 := fdrop_succ (fdrop_succ (fdrop_succ h3))
  obtain ⟨_, hs⟩ := frun_startPos ts i
  obtain ⟨_, ho⟩ := frun_expect (w := "'{'") h
  obtain ⟨s, hs'⟩ := frun_startPos ts (i + 1)
  obtain ⟨a, ha⟩ := frun_ident h1
  obtain ⟨_, hc⟩ := frun_expect (w := "':'") h2
  obtain ⟨b, hb⟩ := field_read h3
  obtain ⟨c, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1 + 3)
  change (KL ts).drop (i + 1 + 1 + 1 + 3) = _ at h6
  obtain ⟨_, he⟩ := frun_expect (w := "',' or '}'") h6
  refine ⟨a, b, c, ?_⟩
  simp only [structType, frun_bind, frun_pure, hs, ho, frun_peek h1, beq_iff_eq, reduceCtorEq,
    ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range', range_size, List.range'_succ,
    frun_forIn_cons, hs', ha, hc, hb, hsp, frun_accept_no (u := .comma) h6 (by simp),
    Bool.not_false, he, Bool.false_eq_true]
  rfl

private def located (x y : Nat) (a b c d e : Loc) : Located (Ident × SubType) :=
  ⟨(⟨typeName x, a⟩, ⟨.struct [⟨(⟨"next", b⟩, link y c), d⟩], none, true, none, none⟩), e⟩

private theorem decl_read {ts : Array LToken} {i x y : Nat} {r : List Token}
    (h : (KL ts).drop i = decl x y ++ r) :
    ∃ a b c d e, frun (typeDef ts) i = .ok (located x y a b c d e, i + 11) := by
  simp only [decl, List.cons_append, List.nil_append] at h
  have h1 := fdrop_succ h
  have h2 := fdrop_succ h1
  have h3 := fdrop_succ h2
  have h10 : (KL ts).drop (i + 1 + 1 + 1 + 7) = .semi :: r := by
    have := congrArg (List.drop 10) h
    simpa [List.drop_drop, Nat.add_assoc] using this
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨_, ht⟩ := frun_expect (w := "'type'") h
  obtain ⟨a, ha⟩ := frun_ident h1
  obtain ⟨_, he⟩ := frun_expect (w := "'='") h2
  obtain ⟨b, c, d, hb⟩ := struct_read h3
  obtain ⟨_, hsemi⟩ := frun_expect (w := "';'") h10
  obtain ⟨e, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1 + 7 + 1)
  refine ⟨a, b, c, d, e, ?_⟩
  simp only [typeDef, frun_bind, hs, ht, ha, frun_accept_no (u := .colon) h2 (by simp),
    typeDefRest, he, frun_accept_no (u := .open_) h3 (by simp),
    frun_accept_no (u := .describes) h3 (by simp), frun_accept_no (u := .descriptor) h3 (by simp),
    Bool.false_eq_true, ↓reduceIte, compType, frun_peek h3, hb, hsemi, hsp, frun_pure]
  rfl

public theorem pair_cursor (n : Nat) :
    FieldCursor (tokens n) 1 (Decompile.Convert.L (.type_ (Decompile.StructPair.pair n))) := by
  intro ts i k r h
  have h0 : (KL ts).drop i = .rec_ :: .lbrace ::
      (decl n (n + 1) ++ (decl (n + 1) n ++ .rbrace :: r)) := by simpa [tokens] using h
  have h1 := fdrop_succ h0
  have h2 := fdrop_succ h1
  have h13 := fdrop_add h2
  have h24 := fdrop_add h13
  change (KL ts).drop (i + 1 + 1 + 11) = _ at h13
  change (KL ts).drop (i + 1 + 1 + 11 + 11) = _ at h24
  obtain ⟨_, hs⟩ := frun_startPos ts i
  obtain ⟨_, hp, _⟩ := frun_tokAt (k := 2) h0 rfl
  obtain ⟨rt, ha, _⟩ := frun_advance h0
  obtain ⟨_, ho⟩ := frun_expect (w := "'{'") h1
  obtain ⟨a, b, c, d, e, hl⟩ := decl_read h2
  obtain ⟨f, g, u, v, w, hr⟩ := decl_read h13
  obtain ⟨_, he⟩ := frun_expect (w := "'type' or '}'") h24
  -- Two declarations and the break at the closing brace fit in the production loop.
  have ht : 2 ≤ ts.size := by
    have hh := congrArg List.length h0
    simp [KL] at hh
    omega
  obtain ⟨m, hm⟩ : ∃ m, ts.size = m + 2 := ⟨ts.size - 2, by omega⟩
  simp only [decl, List.cons_append, List.nil_append] at h2 h13
  refine ⟨⟨.type_ [located n (n + 1) a b c d e, located (n + 1) n f g u v w], rt.loc⟩, ?_, ?_⟩
  · simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hp, ha, ho,
      Std.Legacy.Range.forIn_eq_forIn_range', range_size,
      show ts.size + 1 = (m + 1 + 1) + 1 by omega, List.range'_succ,
      frun_forIn_cons, frun_peek h2, frun_peek h13, frun_peek h24, hl, hr, he, frun_pure,
      bne_iff_ne, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    rfl
  · rw [relocLocatedField, relocField]
    rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source
