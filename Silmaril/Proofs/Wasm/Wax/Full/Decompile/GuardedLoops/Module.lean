module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Sequence
import Silmaril.Wasm.Wax.Full.Decompile.Param.LabelBlockParse.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops

namespace Source

open GuardedLoops.Source
open GuardedLoops.Source (beginKinds funcSign)
open Parse Fragment.ParseGrammar.Proofs.GL

private theorem param_shape (p : Located (Option Ident × ValType)) (x : String)
    (h : pview p = (some x, .i32)) : ∃ a b, p = ⟨(some ⟨x, a⟩, .i32), b⟩ := by
  rcases p with ⟨⟨_ | ⟨nm, a⟩, t⟩, b⟩ <;> simp [pview] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨a, b, rfl⟩

theorem signatureCursor {ts : Array LToken} {tail : List Token} (z : Nat)
    (h : KL ts = beginKinds.take 12 ++ tail) :
    ∃ f a b c d, frun (funDecl ts z) 1 =
      .ok ((⟨"f", f⟩, none, some (funcSign a b c d), false), 11) := by
  have h1 := congrArg (List.drop 1) h
  change (KL ts).drop 1 = .ident "f" :: .lparen :: _ at h1
  have h2 := fdrop_succ h1
  obtain ⟨f, hf⟩ := frun_ident h1
  obtain ⟨ft, ht, hp, hr⟩ := frun_funcType (ps := [⟨"n", .i32⟩, ⟨"k", .i32⟩]) (res := none) h2
  change ft.params.map pview = [(some "n", .i32), (some "k", .i32)] at hp
  obtain ⟨u, us, hu, eu, ev⟩ := List.map_eq_cons_iff.mp hp
  obtain ⟨v, vs, hv, ev, endv⟩ := List.map_eq_cons_iff.mp ev
  obtain ⟨a, b, rfl⟩ := param_shape u "n" eu
  obtain ⟨c, d, rfl⟩ := param_shape v "k" ev
  have eq : ft = funcSign a b c d := by cases ft; simp_all [funcSign]
  rw [eq] at ht
  change frun (funcType ts) 2 = .ok (funcSign a b c d, 11) at ht
  obtain ⟨_, hsp⟩ := frun_spanFrom ts z 11
  refine ⟨f, a, b, c, d, ?_⟩
  simp only [funDecl, frun_bind, hf, frun_accept_no (u := .bang) h2 (by simp),
    frun_accept_no (u := .colon) h2 (by simp), Bool.false_eq_true, ↓reduceIte, frun_pure,
    frun_peek h2, beq_self_eq_true, frun_map, ht, hsp, Bool.and_false, declSign, liftE, Bool.or_false]

end Source

open GuardedLoops.Source (assignment beginKinds)
open Parse Fragment.ParseGrammar.Proofs.GL Param.StmtBlockParse

theorem blockCursor {ts : Array LToken} {k : Nat} {xs : Plan} (h : KL ts = tokens xs) (lim : 3 * depth xs ≤ k) :
    ∃ ys post x y z l j, Body xs ys ∧ (KL ts).drop j = [.rbrace, .eof] ∧
      frun (stmtList ts (k + 13)) 12 = .ok ([block ys x y z l, assignment (.k, post)], j) := by
  have start := congrArg (List.drop 12) h
  change (KL ts).drop 12 = .quote :: .ident "e" :: .colon :: .do_ :: .lbrace :: _ at start
  have wh := congrArg (List.drop 17) h
  simp only [tokens, beginKinds, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero] at wh
  obtain ⟨ys, l, hx, hr, hw⟩ := whileCursor (i := 17) (k := k) (ts := ts)
    xs (sequence xs k lim) (r := .rbrace :: (Source.kinds .k ++ [.rbrace, .eof]))
    (by simpa [header, beginKinds, Source.closeKinds, List.append_assoc] using wh)
  let j := 17 + 9 + (items xs).length + 1
  have lt : 17 < j := by omega
  have inner := stmtList_blk (.block wh rfl lt hw hr rfl (by simp) (.nil j)) hr
  obtain ⟨x, y, z, hb⟩ := Param.LabelBlockParse.blockInstr_label_do (l := "e") start rfl inner hr
  have next := fdrop_succ hr
  obtain ⟨post, ha, _⟩ := Source.moveCursor (k := k + 9) .k next
  change (KL ts).drop (j + 1) = .ident "k" :: .equal :: .ident "n" :: .semi :: [.rbrace, .eof] at next
  have sep := fdrop_succ (fdrop_succ (fdrop_succ next))
  have last := fdrop_succ sep
  refine ⟨ys, post, x, y, z, l, j + 5, hx, last, ?_⟩
  exact stmtList_blk (.block start rfl (by omega) hb next rfl (by simp)
    (.stmt next ⟨by simp, by simp, rfl, rfl⟩ (by omega) ha sep (.nil _))) last

open GuardedLoops.Source (assignment funcSign)
open Parse Fragment.ParseGrammar.Proofs.GL

private theorem field {ts : Array LToken} {xs : Plan} {k : Nat}
    (h : KL ts = tokens xs) (lim : 3 * depth xs ≤ k) :
    ∃ ys post l j f, Body xs ys ∧ moduleAST ys post l = [f] ∧ (KL ts).drop j = [.eof] ∧
      frun (moduleField ts (k + 15)) 0 = .ok (.plain f, j) := by
  have h0 := congrArg (List.drop 0) h
  change (KL ts).drop 0 = .fn :: .ident "f" :: .lparen :: _ at h0
  have h11 := congrArg (List.drop 11) h
  change (KL ts).drop 11 = .lbrace :: _ at h11
  obtain ⟨z, hz⟩ := frun_startPos ts 0
  obtain ⟨_, hp, ht⟩ := frun_tokAt (k := 0) h0 rfl
  obtain ⟨_, hp2, ht2⟩ := frun_tokAt (k := 2) h0 rfl
  obtain ⟨_, ha, _⟩ := frun_advance h0
  obtain ⟨name, a, b, c, d, hfd⟩ := Source.signatureCursor (tail := (tokens xs).drop 12) z (by rw [h]; rfl)
  obtain ⟨_, hl⟩ := frun_expect (w := "'{'") h11
  obtain ⟨ys, post, x, y, o, l, j, hy, hr, hb⟩ := blockCursor (k := k) h lim
  obtain ⟨_, he⟩ := frun_expect (w := "'}'") hr
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts z (j + 1)
  let f : Located (ModuleField Loc) := ⟨.func ⟨"f", name⟩ none (some (funcSign a b c d))
    (none, [block ys x y o l, assignment (.k, post)]) [], sp⟩
  have hd : frun (definition ts (k + 14) z []) 0 = .ok (f, j + 1) := by
    simp only [definition, frun_bind, hz, hp, ht, ha, hfd, frun_peek h11,
      show (Token.lbrace == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte,
      frun_pure, hl, hb, he, List.isEmpty_nil, hsp, f]
  refine ⟨ys, post, ⟨sp, name, a, b, c, d, x, y, o, l⟩, j + 1, f, hy, rfl, fdrop_succ hr, ?_⟩
  simp only [moduleField, frun_bind, hz, frun_peek h0, frun_peek2 h0, hp2,
    frun_attrList_none (n := k + 13) h0 (by simp), hd, frun_pure]

theorem parse_tokens {ts : Array LToken} {xs : Plan}
    (h : KL ts = tokens xs) :
    ∃ ys post l, Body xs ys ∧ parseTokens ts = .ok (moduleAST ys post l) := by
  have h0 := congrArg (List.drop 0) h
  change (KL ts).drop 0 = .fn :: _ at h0
  have hlen : ts.size > 0 := by have := congrArg List.length h0; simp [KL] at this; omega
  let k := 64 * ts.size + 48
  have lim : 3 * depth xs ≤ k := by
    have t := room xs
    have e := congrArg List.length h
    simp only [KL, tokens, List.length_map, Array.length_toList, List.length_append] at e
    omega
  obtain ⟨ys, post, l, j, f, hy, ha, hend, hf⟩ := field (k := k) h lim
  have loop : frun (forIn (List.range' 0 (ts.size + 1)) #[] (flBody ts (k + 15))) 0 =
      .ok (#[.plain f], j) := by
    obtain ⟨m, hm⟩ : ∃ m, ts.size = m + 1 := ⟨ts.size - 1, by omega⟩
    rw [hm]
    simp [List.range'_succ, flBody, frun_bind, frun_peek h0,
      frun_peek hend, startsField?, hf, frun_pure]
  obtain ⟨_, he⟩ := frun_expect (w := "a module field or the end of the file") hend
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by simp [Std.Legacy.Range.size]
  have hrun : frun (parseModule ts) 0 = .ok ([f], j + 1) := by
    simp only [parseModule, frun_bind, show 64 * (ts.size + 1) = (k + 15) + 1 by omega,
      fieldList_eq, Std.Legacy.Range.forIn_eq_forIn_range', hrs, loop]
    rw [show liftE (lowerFields #[RawField.plain f].toList) = pure [f] by rfl]
    simp only [frun_pure, he]
  refine ⟨ys, post, l, hy, ?_⟩
  rw [ha]; change (frun (parseModule ts) 0).map Prod.fst = _
  rw [hrun]; rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
