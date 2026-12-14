module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.Names

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Convert (typeName)
open Silmaril.Wasm.Wax.Full.Decompile.StructPair.Source
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps

/-- No keyword or longer fixed token starts with the generated prefix. -/
public theorem typeName_ok (i : Nat) : IdentOk (typeName i) ' ' = true := by
  have noPrefix : fixedTokens.all (fun p => !(p.1.toList.take 2 == ['t', '_'])) = true := by decide
  have free : (fixedTokens.map (·.1)).contains (typeName i) = false := by
    rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map]
    rintro ⟨p, hp, he⟩
    have h := List.all_eq_true.mp noPrefix p hp
    rw [he, chars] at h
    simp at h
  have longer : NoLonger ('t' :: '_' :: Nat.toDigits 10 i) ' ' = true := by
    unfold NoLonger
    rw [List.all_eq_true]
    intro p hp
    have h := List.all_eq_true.mp noPrefix p hp
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    right
    rw [Bool.eq_false_iff]
    intro hh
    obtain ⟨_, hx⟩ := List.isPrefixOf_iff_prefix.mp hh
    rw [← hx] at h
    simp at h
  simp only [IdentOk, chars, free, longer, show idCont ' ' = false by decide]
  simp [List.all_eq_true, PlainStart]
  exact ⟨⟨⟨by decide, by decide⟩, by decide, (fun x hx => (digit i x hx).1)⟩,
    (fun x hx => (digit i x hx).2)⟩

public theorem pair_ascii (n : Nat) : ∀ c ∈ (text n).toList, c.toNat < 128 := by
  have h (i : Nat) : ∀ d ∈ (typeName i).toList, d.toNat < 128 := by
    simp [chars]
    exact fun d hd => (digit i d hd).2
  simp only [text, line, String.toList_append, List.forall_mem_append]
  repeat' apply And.intro
  all_goals first | exact h _ | simp

private theorem spaces (n : Nat) (c : Char) (h : 0 < n ∧ c ≠ ' ' ∧ c ≠ '\t') :
    Before (List.replicate n ' ') [] c := by
  intro src pre post hp
  rw [List.length_replicate]
  exact ⟨1, RunSeg.skip (step_spaces h.1 hp h.2.1 h.2.2) (by omega)⟩

private theorem newline (c : Char) : Before ['\n'] [] c := fun _ _ _ h =>
  ⟨1, RunSeg.skip (step_newline h) (by simp)⟩

open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs in
open PF PF2 PF3 PF4 PF5 PF8 PR in
/-- The generic identifier lemma excludes initial 'n' because of 'nan:0x'.
The second scalar in 'next' rules that literal out. -/
private theorem next_before : Before ['n','e','x','t'] [.ident "next"] ':' := by
  intro src pre post h
  have h1 : src.chars[pre.length + 1]? = some 'e' := at_second h
  have hst : Start src.chars pre.length 'n' :=
    ⟨at_first h, by decide, by decide, by decide, by simp, by simp [h1], by simp⟩
  have hnan : Re.lit "nan:0x" src.chars pre.length = [] :=
    lit_nil_of_ne (k := 1) (by decide) (by rw [h1]; decide)
  have hb : best src.chars pre.length = some (.ident, 4) := by
    apply best_of_split (pre := [.white, .newline, .lineComment, .blockComment] ++
        fixedTokens.map fx ++ [.int, .float])
      (post := [.string, .charPlain, .charEscape, .charUnicode, .charHex, .eof, .complX, .any])
      (by rw [rules_eq]; simp) (ident_run h (by decide) (by decide) (by decide))
    · intro r hr m hm
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
      rcases hr with ((rfl | rfl | rfl | rfl) | ⟨⟨s, t⟩, hmem, rfl⟩) | rfl | rfl
      · rw [white_none hst] at hm; cases hm
      · rw [newline_none hst] at hm; cases hm
      · rw [lineComment_none hst] at hm; cases hm
      · rw [blockComment_none hst] at hm; cases hm
      · obtain ⟨hle, heq⟩ := fixed_bound h (by decide) hmem hm
        have hns : String.ofList ['n','e','x','t'] ∉ fixedTokens.map (·.1) := by decide
        refine Nat.lt_of_le_of_ne hle fun e => hns ?_
        rw [← heq e, String.ofList_toList]
        exact List.mem_map.mpr ⟨_, hmem, rfl⟩
      · rw [int_none hst] at hm; cases hm
      · rw [PF3.float_none hst hnan] at hm; cases hm
    · intro r hr m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [string_none hst] at hm; cases hm
      · rw [charPlain_none hst] at hm; cases hm
      · rw [charEscape_none hst] at hm; cases hm
      · rw [charUnicode_none hst] at hm; cases hm
      · rw [charHex_none hst] at hm; cases hm
      · rw [eof_none hst] at hm; cases hm
      · exact Nat.le_trans (complX_le hm) (by decide)
      · exact Nat.le_trans (any_le hm) (by decide)
  have hext := extract_of_list (post := ':' :: post) h
  have hs : Lex.step src pre.length =
      .ok (some ⟨.ident "next", src.loc pre.length (pre.length + 4)⟩, pre.length + 4) := by
    simp only [List.length_cons, List.length_nil] at hext
    simp only [Lex.step, hb, hext]
    rfl
  exact ⟨1, RunSeg.tok hs (by omega) (by simp)⟩

private theorem line_before (i j : Nat) (c : Char) : Before (line i j).toList (decl i j) c := by
  have h := spaces 4 't' (by decide)
  have h := h.then (fixed 't' ['y','p','e'] .type_ ' ' (by decide))
  have h := h.then (spaces 1 't' (by decide))
  have h := h.then (ident (typeName i) ' ' (typeName_ok i)) (by simp [chars])
  have h := h.then (spaces 1 '=' (by decide))
  have h := h.then (fixed '=' [] .equal ' ' (by decide))
  have h := h.then (spaces 1 '{' (by decide))
  have h := h.then (fixed '{' [] .lbrace ' ' (by decide))
  have h := h.then (spaces 1 'n' (by decide))
  have h := h.then next_before
  have h := h.then (fixed ':' [] .colon ' ' (by decide))
  have h := h.then (spaces 1 '&' (by decide))
  have h := h.then (fixed '&' [] .ampersand '?' (by decide))
  have h := h.then (fixed '?' [] .questionmark 't' (by decide))
  have h := h.then (ident (typeName j) ' ' (typeName_ok j)) (by simp [chars])
  have h := h.then (spaces 1 '}' (by decide))
  have h := h.then (fixed '}' [] .rbrace ';' (by decide))
  have h := h.then (fixed ';' [] .semi '\n' (by decide))
  have h := h.then (newline c)
  simpa [line, decl] using h

/-- The final newline closes the group regardless of the next field or EOF. -/
public theorem pair_lex (n : Nat) : TextSeg (text n) (tokens n) := by
  have h := fixed 'r' ['e','c'] .rec_ ' ' (by decide)
  have h := h.then (spaces 1 '{' (by decide))
  have h := h.then (fixed '{' [] .lbrace '\n' (by decide))
  have h := h.then (newline ' ')
  have h := h.then (line_before n (n + 1) ' ') (by simp [line])
  have h := h.then (line_before (n + 1) n '}') (by simp [line])
  have h := h.then (fixed '}' [] .rbrace '\n' (by decide))
  let cs := ("rec {\n" ++ line n (n + 1) ++ line (n + 1) n ++ "}").toList
  have seg : Before cs (tokens n) '\n' := by simpa [cs, tokens] using h
  have txt : (text n).toList = cs ++ ['\n'] := by simp [text, cs]
  intro src pre rest hp
  rw [txt] at hp
  obtain ⟨k, hk⟩ := seg src pre rest (by rw [hp]; simp)
  have hl := step_newline (pre := pre ++ cs) (post := rest) (by rw [hp]; simp)
  have hs := RunSeg.seq hk (RunSeg.skip hl (by omega)) (by simp)
  refine ⟨k + 1, ?_⟩
  simpa [← String.length_toList, txt, Nat.add_assoc] using hs

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source
