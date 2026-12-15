module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Sequence
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Module

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open GuardedLoops.Source (assignment beginKinds funcSign)
open Parse Fragment.ParseGrammar.Proofs.GL Param.StmtBlockParse

private def prefixKinds (w : Root) (v : Token) : List Token :=
  match w with | .wrapped => opening v | .bare => header

private def suffixKinds (w : Root) : List Token :=
  match w with | .wrapped => Source.closeKinds | .bare => Source.closeKinds.drop 1

private theorem top {ts : Array LToken} {k : Nat} {w : Root} {p v x body}
    (ok : w = .wrapped → identOrKeyword? v = some x) (s : Lines (w.names x) p body)
    (h : KL ts = beginKinds.take 12 ++ (prefixKinds w v ++ (body ++ suffixKinds w)))
    (lim : 6 * depth p.layout ≤ k) :
    ∃ ys post z l j, Arm (w.names x) p ys ∧ (KL ts).drop j = [.rbrace, .eof] ∧
      frun (stmtList ts (k + 13)) 12 = .ok ([sourceRoot w x z l ys, assignment (.k, post)], j) := by
  have start := congrArg (List.drop 12) h
  cases w
  case' wrapped =>
    change (KL ts).drop 12 = opening v ++ (body ++ .rbrace :: .rbrace :: (Source.kinds .k ++ [.rbrace, .eof])) at start
    obtain ⟨bs, z, l, hx, next, hb⟩ := scopeCursor (ok rfl) (sequence s k lim) start
    let j := 12 + 14 + body.length + 2
  case' bare =>
    change (KL ts).drop 12 = header ++ (body ++ .rbrace :: (Source.kinds .k ++ [.rbrace, .eof])) at start
    obtain ⟨bs, l, hx, next, hb⟩ := bareCursor (sequence s (k + 3) (by omega)) start
    let z := l.step
    let j := 12 + 9 + body.length + 1
  all_goals
    obtain ⟨post, ha, _⟩ := Source.moveCursor (k := k + 9) .k next
    change (KL ts).drop j = .ident "k" :: .equal :: .ident "n" :: .semi :: [.rbrace, .eof] at next
    have sep := fdrop_succ (fdrop_succ (fdrop_succ next))
    have last := fdrop_succ sep
    refine ⟨bs, post, z, l, j + 4, hx, last, ?_⟩
    exact stmtList_blk (.block start rfl (by omega) hb next rfl (by simp)
      (.stmt next ⟨by simp, by simp, rfl, rfl⟩ (by omega) ha sep (.nil _))) last

private theorem field {ts : Array LToken} {xs : Tree} {w : Root} {v x body} {k : Nat}
    (ok : w = .wrapped → identOrKeyword? v = some x) (s : Lines (w.names x) xs body)
    (h : KL ts = beginKinds.take 12 ++ (prefixKinds w v ++ (body ++ suffixKinds w))) (lim : 6 * depth xs.layout ≤ k) :
    ∃ ys post l j f, Arm (w.names x) xs ys ∧ located x ys post l w = [f] ∧ (KL ts).drop j = [.eof] ∧
      frun (moduleField ts (k + 15)) 0 = .ok (.plain f, j) := by
  have h0 := congrArg (List.drop 0) h
  change (KL ts).drop 0 = .fn :: .ident "f" :: .lparen :: _ at h0
  have h11 := congrArg (List.drop 11) h
  change (KL ts).drop 11 = .lbrace :: _ at h11
  obtain ⟨z, hz⟩ := frun_startPos ts 0
  obtain ⟨_, hp, ht⟩ := frun_tokAt (k := 0) h0 rfl
  obtain ⟨_, hp2, ht2⟩ := frun_tokAt (k := 2) h0 rfl
  obtain ⟨_, ha, _⟩ := frun_advance h0
  obtain ⟨name, a, b, c, d, hfd⟩ := Source.signatureCursor z h
  obtain ⟨_, hl⟩ := frun_expect (w := "'{'") h11
  obtain ⟨ys, post, site, l, j, hy, hr, hb⟩ := top (k := k) ok s h lim
  obtain ⟨_, he⟩ := frun_expect (w := "'}'") hr
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts z (j + 1)
  let f : Located (ModuleField Loc) := ⟨.func ⟨"f", name⟩ none (some (funcSign a b c d))
    (none, [sourceRoot w x site l ys, assignment (.k, post)]) [], sp⟩
  have hd : frun (definition ts (k + 14) z []) 0 = .ok (f, j + 1) := by
    simp only [definition, frun_bind, hz, hp, ht, ha, hfd, frun_peek h11,
      show (Token.lbrace == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte,
      frun_pure, hl, hb, he, List.isEmpty_nil, hsp, f]
  refine ⟨ys, post, ⟨sp, name, a, b, c, d, site.left, site.right, site.whole, l⟩, j + 1, f, hy, rfl, fdrop_succ hr, ?_⟩
  simp only [moduleField, frun_bind, hz, frun_peek h0, frun_peek2 h0, hp2,
    frun_attrList_none (n := k + 13) h0 (by simp), hd, frun_pure]

private theorem parse_tokens {ts : Array LToken} {xs : Tree} {w : Root} {v x body}
    (ok : w = .wrapped → identOrKeyword? v = some x) (s : Lines (w.names x) xs body)
    (h : KL ts = beginKinds.take 12 ++ (prefixKinds w v ++ (body ++ suffixKinds w))) :
    ∃ ys post l, Arm (w.names x) xs ys ∧ parseTokens ts = .ok (located x ys post l w) := by
  have h0 := congrArg (List.drop 0) h
  change (KL ts).drop 0 = .fn :: _ at h0
  have hlen : ts.size > 0 := by have := congrArg List.length h0; simp [KL] at this; omega
  let k := 64 * ts.size + 48
  have lim : 6 * depth xs.layout ≤ k := by
    have t := tokenBound s
    have e := congrArg List.length h
    simp only [KL, List.length_map, Array.length_toList, List.length_append] at e
    omega
  obtain ⟨ys, post, l, j, f, hy, ha, hend, hf⟩ := field (k := k) ok s h lim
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

theorem parseScript {ts : Array LToken} {p w} (s : Script p (KL ts) w) :
    ∃ m, Member p m w ∧ parseTokens ts = .ok m := by
  cases w with
  | wrapped =>
    obtain ⟨v, x, body, ok, g, eq⟩ := s
    simp only [List.append_assoc] at eq
    obtain ⟨bs, post, l, h, out⟩ := parse_tokens (w := .wrapped) (fun _ => ok) g eq
    exact ⟨_, ⟨x, bs, post, l, h, rfl⟩, out⟩
  | bare =>
    obtain ⟨body, g, eq⟩ := s
    simp only [List.append_assoc] at eq
    obtain ⟨bs, post, l, h, out⟩ := parse_tokens (w := .bare) (v := .while_) (x := "") (by simp) g eq
    exact ⟨_, ⟨"", bs, post, l, h, rfl⟩, out⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
