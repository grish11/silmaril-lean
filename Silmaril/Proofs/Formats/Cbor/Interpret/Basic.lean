module

public import Silmaril.Formats.Cbor.Interpret.Defs
import Silmaril.Formats.Cbor.Events.Thms
import Silmaril.Formats.Cbor.WellFormed.Thms

/-! # Interpreting items, independent of argument width and container framing -/

namespace Silmaril.Proofs.Formats.Cbor.Interpret

open Silmaril.Formats.Cbor Silmaril.Formats.Cbor.Interpret

/-- A complete run of events prepends its values without touching any outer frame. -/
def Push (es : List Event) (vs : List Value) : Prop :=
  ∀ xs s, es.foldr step (xs :: s) = (vs ++ xs) :: s

theorem Push.append {es fs vs ws} (h : Push es vs) (k : Push fs ws) :
    Push (es ++ fs) (vs ++ ws) := by
  intro xs s
  rw [List.foldr_append, k, h, List.append_assoc]

theorem Push.array {es vs} (h : Push es vs) (len : Option Nat) :
    Push (.beginArray len :: es ++ [.endArray len]) [.array vs] := by
  intro xs s
  simp [List.foldr_append, step, h [] (xs :: s)]

theorem Push.map {es vs} (h : Push es vs) (len : Option Nat) :
    Push (.beginMap len :: es ++ [.endMap len]) [.map (pairs vs)] := by
  intro xs s
  simp [List.foldr_append, step, h [] (xs :: s)]

theorem Push.tag {es v} (h : Push es [v]) (n : Nat) : Push (.tag n :: es) [.tag n v] := by
  intro xs s
  simp [step, h xs s]

def unpair (kvs : List (Value × Value)) := kvs.flatMap fun (k, v) => [k, v]

theorem pairs_unpair (kvs : List (Value × Value)) : pairs (unpair kvs) = kvs := by
  induction kvs with
  | nil => rfl
  | cons kv kvs ih => cases kv; simpa [pairs, unpair] using ih

mutual
theorem pushValue (v : Value) : Push v.toEvents [v] := by
  match v with
  | .array xs => exact (pushList xs).array _
  | .map kvs => simpa [Value.toEvents, pairs_unpair] using (pushMap kvs).map (some kvs.length)
  | .tag n v => exact (pushValue v).tag n
  | .uint _ | .nint _ | .bytes _ | .text _ | .simple _ | .float _ _ => exact fun _ _ => rfl

theorem pushList (xs : List Value) : Push (listEvents xs) xs := by
  match xs with
  | [] => exact fun _ _ => rfl
  | v :: vs => exact (pushValue v).append (pushList vs)

theorem pushMap (kvs : List (Value × Value)) : Push (mapEvents kvs) (unpair kvs) := by
  match kvs with
  | [] => exact fun _ _ => rfl
  | (k, v) :: rest => exact ((pushValue k).append (pushValue v)).append (pushMap rest)
end

public theorem hasValue_encode (v : Value) (h : v.Encodable) : HasValue v.encode v := by
  refine ⟨encode_mem_wellFormed v h, ?_⟩
  rw [← encodeEvents_toEvents, decodeEvents_encode (itemEv_toEvents v h), Option.map_some,
    pushValue v [] []]
  rfl

public theorem item_prefix {x y r t : List UInt8} (hx : Item x) (hy : Item y)
    (eq : x ++ r = y ++ t) : x = y ∧ r = t := by
  let n := 2 * (x.length + y.length)
  have a := item_skip hx (n := n) r (by unfold n; omega)
  have b := item_skip hy (n := n) t (by unfold n; omega)
  rw [eq, b] at a
  cases Option.some.inj a
  exact ⟨List.append_cancel_right eq, rfl⟩

/-! ## Completeness on arbitrary heads and indefinite items

Follow a successful run of the grammar's skip procedure at the same fuel.
Each complete item leaves exactly one value on the event fold's current frame.
-/

theorem pushChunks (cs : List (List UInt8)) :
    Push (cs.map Event.bytes) (cs.map Value.bytes) ∧
    Push (cs.map Event.text) (cs.map Value.text) := by
  induction cs with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons b cs ih => exact ⟨(pushValue (.bytes b)).append ih.1, (pushValue (.text b)).append ih.2⟩

theorem chunks : ∀ n mt w r, skipChunks n mt w = some r → ∃ cs, decodeChunks n mt w = some (cs, r)
  | 0, _, _, _, h => by simp [skipChunks] at h
  | _ + 1, _, [], _, h => by simp [skipChunks] at h
  | n + 1, mt, b :: w, r, h => by
    simp only [skipChunks, decodeChunks] at h ⊢
    split_ifs at h ⊢ with hb hc
    · exact ⟨[], congrArg (Option.map ([], ·)) h⟩
    · obtain ⟨⟨a, t⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      split_ifs at h with hl
      obtain ⟨cs, hs⟩ := chunks n mt _ r h
      exact ⟨t.take a :: cs, by simp [ha, hl, hs]⟩

theorem readArg_lt {ai a w t} (h : readArg ai w = some (a, t)) : ai < 28 := by
  unfold readArg argWidth at h
  split at h
  · omega
  · split at h
    · rename_i k hk; split at hk <;> first | omega | contradiction
    · contradiction

mutual
theorem item : ∀ n w r, skip n w = some r →
    ∃ es v, decodeEv n w = some (es, r) ∧ Push es [v]
  | 0, _, _, h => by simp [skip] at h
  | _ + 1, [], _, h => by simp [skip] at h
  | n + 1, b :: w, r, h => by
    simp only [skip, decodeEv] at h ⊢
    generalize b.toNat % 32 = ai, b.toNat / 32 = mt at h ⊢
    by_cases hi : ai = 31
    · simp only [hi, ↓reduceIte] at h ⊢
      split_ifs at h with hs ha hm
      · obtain ⟨cs, hx⟩ := chunks n mt w r h
        rcases hs with rfl | rfl
        · refine ⟨.beginIndefBytes :: cs.map .bytes ++ [.endIndefString],
            .bytes ((cs.map Value.bytes).flatMap payload), by simp [hx], ?_⟩
          intro xs s
          simp [List.foldr_append, step, (pushChunks cs).1 [] (xs :: s)]
        · refine ⟨.beginIndefText :: cs.map .text ++ [.endIndefString],
            .text ((cs.map Value.text).flatMap payload), by simp [hx], ?_⟩
          intro xs s
          simp [List.foldr_append, step, (pushChunks cs).2 [] (xs :: s)]
      · obtain ⟨es, vs, he, hv⟩ := untilBreak n w r h
        exact ⟨_, _, by simp [ha, he], hv.array none⟩
      · obtain ⟨es, vs, he, hv⟩ := untilPairs n w r h
        exact ⟨_, _, by simp [hm, he], hv.map none⟩
    simp only [hi, ↓reduceIte] at h ⊢
    by_cases hm : mt = 7
    · simp only [hm, ↓reduceIte] at h ⊢
      split_ifs at h with hl he
      · cases Option.some.inj h
        exact ⟨_, _, by simp [Value.toEvents, hl, show ¬ 28 ≤ ai by omega], pushValue (.simple ai)⟩
      · cases w with
        | nil => contradiction
        | cons v t =>
          simp only at h
          split_ifs at h with hv
          cases Option.some.inj h
          exact ⟨_, _, by simp [Value.toEvents, he, readArg, argWidth, beNat, hv], pushValue (.simple v.toNat)⟩
      · obtain ⟨⟨a, t⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨_, _, by simp [Value.toEvents, hl, he, hr, Nat.not_le.mpr (readArg_lt hr)],
          pushValue (.float (aiWidth ai) a)⟩
    simp only [hm, ↓reduceIte] at h ⊢
    obtain ⟨⟨a, t⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [hr, Nat.not_le.mpr (readArg_lt hr), ↓reduceIte, Option.bind_some]
    split_ifs at h with hn hs hl ha hp
    · cases Option.some.inj h
      rcases hn with rfl | rfl
      · exact ⟨_, _, rfl, pushValue (.uint a)⟩
      · exact ⟨_, _, rfl, pushValue (.nint a)⟩
    · cases Option.some.inj h
      rcases hs with rfl | rfl
      · exact ⟨_, _, by simp [Value.toEvents, hl], pushValue (.bytes (t.take a))⟩
      · exact ⟨_, _, by simp [Value.toEvents, hl], pushValue (.text (t.take a))⟩
    · obtain ⟨es, vs, he, hv⟩ := items n a t r h
      exact ⟨_, _, by simp [ha, he], hv.array (some a)⟩
    · obtain ⟨es, vs, he, hv⟩ := items n (2 * a) t r h
      exact ⟨_, _, by simp [hp, he], hv.map (some a)⟩
    · obtain ⟨es, v, he, hv⟩ := item n t r h
      simp only [not_or] at hn hs
      exact ⟨_, _, by simp [hn, hs, ha, hp, he], hv.tag a⟩

theorem items : ∀ n k w r, skipN n k w = some r →
    ∃ es vs, decodeEvN n k w = some (es, r) ∧ Push es vs
  | _, 0, _, _, h => by
    simp only [skipN, Option.some.injEq] at h
    exact ⟨[], [], by simp [decodeEvN, h], fun _ _ => rfl⟩
  | 0, _ + 1, _, _, h => by simp [skipN] at h
  | n + 1, k + 1, w, r, h => by
    obtain ⟨t, h, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨es, v, he, hv⟩ := item n w t h
    obtain ⟨fs, vs, hf, hvs⟩ := items n k t r ht
    exact ⟨_, _, by simp [decodeEvN, he, hf], hv.append hvs⟩

theorem untilBreak : ∀ n w r, skipUntilBreak n w = some r →
    ∃ es vs, decodeEvUntilBreak n w = some (es, r) ∧ Push es vs
  | 0, _, _, h => by simp [skipUntilBreak] at h
  | _ + 1, [], _, h => by simp [skipUntilBreak] at h
  | n + 1, b :: w, r, h => by
    simp only [skipUntilBreak, decodeEvUntilBreak] at h ⊢
    split_ifs at h ⊢ with hb
    · exact ⟨[], [], congrArg (Option.map ([], ·)) h, fun _ _ => rfl⟩
    · obtain ⟨t, h, ht⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨es, v, he, hv⟩ := item n _ t h
      obtain ⟨fs, vs, hf, hvs⟩ := untilBreak n t r ht
      exact ⟨_, _, by simp [he, hf], hv.append hvs⟩

theorem untilPairs : ∀ n w r, skipPairsUntilBreak n w = some r →
    ∃ es vs, decodeEvPairsUntilBreak n w = some (es, r) ∧ Push es vs
  | 0, _, _, h => by simp [skipPairsUntilBreak] at h
  | _ + 1, [], _, h => by simp [skipPairsUntilBreak] at h
  | n + 1, b :: w, r, h => by
    simp only [skipPairsUntilBreak, decodeEvPairsUntilBreak] at h ⊢
    split_ifs at h ⊢ with hb
    · exact ⟨[], [], congrArg (Option.map ([], ·)) h, fun _ _ => rfl⟩
    · obtain ⟨t, h, ht⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, ht, hu⟩ := Option.bind_eq_some_iff.mp ht
      obtain ⟨ks, k, hk, hvk⟩ := item n _ t h
      obtain ⟨es, v, he, hv⟩ := item n t u ht
      obtain ⟨fs, vs, hf, hvs⟩ := untilPairs n u r hu
      exact ⟨_, _, by simp [hk, he, hf], (hvk.append hv).append hvs⟩
end

public theorem exists_value {w} (h : w ∈ wellFormed) : ∃ v, HasValue w v := by
  have hw := item_skip h (n := 2 * w.length + 2) [] (by omega)
  rw [List.append_nil] at hw
  obtain ⟨es, v, he, hv⟩ := item _ w [] hw
  exact ⟨v, h, by simp [decodeEvents, he, hv [] []]⟩

end Silmaril.Proofs.Formats.Cbor.Interpret
