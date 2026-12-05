module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Decl.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Body.Thms

public section

/-! # Declarative typing: soundness and completeness of the straight-line checker -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

/-! ## Stack representation -/

theorem vals_snoc (xs : List BValType) (t : BValType) : vals (xs ++ [t]) = .val t :: vals xs := by
  simp [vals]

theorem vals_append (xs ys : List BValType) : vals (xs ++ ys) = vals ys ++ vals xs := by
  simp [vals]

theorem vals_inj {xs ys : List BValType} (h : vals xs = vals ys) : xs = ys := by
  have h' : xs.reverse.map Opd.val = ys.reverse.map Opd.val := h
  have := List.map_inj_right (f := Opd.val) (fun a b (e : Opd.val a = Opd.val b) => by
    cases e; rfl) |>.mp h'
  simpa using this

theorem stOf_inj {xs ys : List BValType} {ι ι' : Init} (h : stOf xs ι = stOf ys ι') :
    xs = ys ∧ ι = ι' := by
  simp only [stOf, St.mk.injEq] at h
  exact ⟨vals_inj h.1, h.2.2⟩

theorem push_stOf (xs ts : List BValType) (ι : Init) : (stOf xs ι).push ts = stOf (xs ++ ts) ι := by
  simp [St.push, stOf, vals]

/-- The last element of a list, split off. -/
theorem eq_nil_or_snoc (xs : List BValType) : xs = [] ∨ ∃ pre u, xs = pre ++ [u] := by
  rcases h : xs.reverse with _ | ⟨u, r⟩
  · exact .inl (List.reverse_eq_nil_iff.mp h)
  · exact .inr ⟨r.reverse, u, by rw [← List.reverse_reverse xs, h]; simp⟩

theorem pop_stOf_snoc (xs : List BValType) (t : BValType) (ι : Init) :
    (stOf (xs ++ [t]) ι).pop = .ok (.val t, stOf xs ι) := by
  simp [St.pop, stOf, vals_snoc]

theorem pop_stOf_nil (ι : Init) : ∃ e, (stOf [] ι).pop = .error e := by
  simp [St.pop, stOf, vals, bad]

/-! ## Popping, soundly -/

theorem popT_sound {C : Ctx} {t : BValType} {xs : List BValType} {ι : Init} {s : St}
    (h : C.popT t (stOf xs ι) = .ok s) :
    ∃ pre u, xs = pre ++ [u] ∧ C.sub u t = true ∧ s = stOf pre ι := by
  rcases eq_nil_or_snoc xs with rfl | ⟨pre, u, rfl⟩
  · obtain ⟨e, he⟩ := pop_stOf_nil ι
    simp [Ctx.popT, he] at h
    cases h
  · simp only [Ctx.popT, pop_stOf_snoc, bind, Except.bind] at h
    split at h
    · exact ⟨pre, u, rfl, by assumption, by cases h; rfl⟩
    · cases h

theorem popTs_cons (C : Ctx) (t : BValType) (ts : List BValType) (s : St) :
    C.popTs (t :: ts) s = (C.popTs ts s >>= C.popT t) := rfl

theorem popTs_sound {C : Ctx} {ts : List BValType} {xs : List BValType} {ι : Init} {s : St}
    (h : C.popTs ts (stOf xs ι) = .ok s) :
    ∃ pre a', xs = pre ++ a' ∧ C.subs a' ts = true ∧ s = stOf pre ι := by
  induction ts generalizing s with
  | nil => exact ⟨xs, [], by simp, rfl, by cases h; rfl⟩
  | cons t ts ih =>
    rw [popTs_cons] at h
    cases h₁ : C.popTs ts (stOf xs ι) with
    | error e => simp [h₁, bind, Except.bind] at h
    | ok s₁ =>
      simp only [h₁, bind, Except.bind] at h
      obtain ⟨pre₁, a₁, rfl, hs₁, rfl⟩ := ih h₁
      obtain ⟨pre, u, rfl, hu, rfl⟩ := popT_sound h
      exact ⟨pre, u :: a₁, by simp, by simp [Ctx.subs, hu, hs₁], rfl⟩

theorem subs_matchesL {C : Ctx} : ∀ {as bs : List BValType}, C.subs as bs = true → C.MatchesL as bs
  | [], [], _ => trivial
  | a :: as, b :: bs, h => by
    simp only [Ctx.subs, Bool.and_eq_true] at h
    exact ⟨.inr h.1, subs_matchesL h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [Ctx.subs] at h

theorem apply_sound {C : Ctx} {sig : Sig} {xs : List BValType} {ι : Init} {s : St}
    (h : C.apply sig (stOf xs ι) = .ok s) :
    ∃ pre a', xs = pre ++ a' ∧ C.MatchesL a' sig.1 ∧ s = stOf (pre ++ sig.2) ι := by
  simp only [Ctx.apply, bind, Except.bind] at h
  cases h₁ : C.popTs sig.1 (stOf xs ι) with
  | error e => simp [h₁] at h
  | ok s₁ =>
    simp only [h₁, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨pre, a', rfl, hs, rfl⟩ := popTs_sound h₁
    exact ⟨pre, a', rfl, subs_matchesL hs, by rw [← h, push_stOf]⟩

/-! ## One step -/

theorem matchesL_refl (C : Ctx) : ∀ xs : List BValType, C.MatchesL xs xs
  | [] => trivial
  | _ :: xs => ⟨.inl rfl, matchesL_refl C xs⟩

theorem matchesL_append {C : Ctx} : ∀ {a b c d : List BValType},
    C.MatchesL a b → C.MatchesL c d → C.MatchesL (a ++ c) (b ++ d)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨h₁, h₂⟩, h => ⟨h₁, matchesL_append h₂ h⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim

/-- The result of a sound step: the declarative instruction type, the matched operands and
the new state. -/
def StepT (C : Ctx) (ι : Init) (i : BInstr) (xs : List BValType) (s : St) : Prop :=
  ∃ pre a a' b ι', InstrT C ι i a b ι' ∧ C.MatchesL a' a ∧ xs = pre ++ a' ∧ s = stOf (pre ++ b) ι'

theorem step_sound_ext {C : Ctx} {i : BInstr} (he : inScope i = true) {xs : List BValType}
    {ι : Init} {s : St} (h : checkInstr C (stOf xs ι) i = .ok s) : StepT C ι i xs s := by
  rw [checkInstr_ext he] at h
  split at h
  · rename_i sig hsig
    obtain ⟨pre, a', rfl, hm, rfl⟩ := apply_sound h
    exact ⟨pre, sig.1, a', sig.2, ι, .ext (instrType?_eq_some_iff.mp hsig), hm, rfl, rfl⟩
  · cases h

theorem step_sound_plain {C : Ctx} {i : BInstr} (hp : plainScope i = true) {xs : List BValType}
    {ι : Init} {s : St} (h : checkInstr C (stOf xs ι) i = .ok s) : StepT C ι i xs s := by
  rw [checkInstr_plain hp] at h
  split at h
  · rename_i sig hsig
    obtain ⟨pre, a', rfl, hm, rfl⟩ := apply_sound h
    exact ⟨pre, sig.1, a', sig.2, ι, .plain hp hsig, hm, rfl, rfl⟩
  · cases h

theorem step_sound_nop {C : Ctx} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) .nop = .ok s) : StepT C ι .nop xs s := by
  simp only [checkInstr, checkFlat, pure, Except.pure, Except.ok.injEq] at h
  exact ⟨xs, [], [], [], ι, .nop, trivial, by simp, by simp [h]⟩

theorem step_sound_drop {C : Ctx} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) .drop = .ok s) : StepT C ι .drop xs s := by
  simp only [checkInstr, checkFlat, bind, Except.bind, pure, Except.pure] at h
  rcases eq_nil_or_snoc xs with rfl | ⟨pre, u, rfl⟩
  · obtain ⟨e, he⟩ := pop_stOf_nil ι
    rw [he] at h; cases h
  · rw [pop_stOf_snoc] at h
    cases h
    exact ⟨pre, [u], [u], [], ι, .drop u, matchesL_refl C _, rfl, by simp⟩

theorem step_sound_localGet {C : Ctx} {x : Nat} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) (.localGet x) = .ok s) : StepT C ι (.localGet x) xs s := by
  simp only [checkInstr, checkFlat] at h
  split at h
  · rename_i t ht
    split at h
    · rename_i hc
      cases h
      refine ⟨xs, [], [], [t], ι, .localGet ht ?_, trivial, by simp, push_stOf _ _ _⟩
      simp only [stOf, Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · exact .inl hc
      · right; cases e : ι[x]? <;> simp_all
    · cases h
  · cases h

theorem step_sound_localSet {C : Ctx} {x : Nat} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) (.localSet x) = .ok s) : StepT C ι (.localSet x) xs s := by
  simp only [checkInstr, checkFlat] at h
  split at h
  · rename_i t ht
    simp only [bind, Except.bind] at h
    cases h₁ : C.popT t (stOf xs ι) with
    | error e => simp [h₁] at h
    | ok s₁ =>
      simp only [h₁, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨pre, u, rfl, hu, rfl⟩ := popT_sound h₁
      exact ⟨pre, [t], [u], [], _, .localSet ht, ⟨.inr hu, trivial⟩, rfl, by simp [← h, stOf]⟩
  · cases h

theorem step_sound_localTee {C : Ctx} {x : Nat} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) (.localTee x) = .ok s) : StepT C ι (.localTee x) xs s := by
  simp only [checkInstr, checkFlat] at h
  split at h
  · rename_i t ht
    simp only [bind, Except.bind] at h
    cases h₁ : C.popT t (stOf xs ι) with
    | error e => simp [h₁] at h
    | ok s₁ =>
      simp only [h₁, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨pre, u, rfl, hu, rfl⟩ := popT_sound h₁
      exact ⟨pre, [t], [u], [t], _, .localTee ht, ⟨.inr hu, trivial⟩, rfl,
        by simp [← h, stOf, St.push, vals]⟩
  · cases h

theorem step_sound_brIf {C : Ctx} {l : Nat} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) (.brIf l) = .ok s) : StepT C ι (.brIf l) xs s := by
  simp only [checkInstr, checkFlat, Ctx.label, bind, Except.bind] at h
  cases hL : C.labels[l]? with
  | none => simp [hL, bad] at h
  | some L =>
    simp only [hL, pure, Except.pure] at h
    cases h₁ : C.popT .i32 (stOf xs ι) with
    | error e => simp [h₁] at h
    | ok s₁ =>
      simp only [h₁] at h
      obtain ⟨pre₁, c, rfl, hc, rfl⟩ := popT_sound h₁
      cases h₂ : C.popTs L (stOf pre₁ ι) with
      | error e => simp [h₂] at h
      | ok s₂ =>
        simp only [h₂, Except.ok.injEq] at h
        obtain ⟨pre, a', rfl, hs, rfl⟩ := popTs_sound h₂
        exact ⟨pre, L ++ [.i32], a' ++ [c], L, ι, .brIf hL,
          matchesL_append (subs_matchesL hs) ⟨.inr hc, trivial⟩, by simp, by rw [← h, push_stOf]⟩

/-- Popping a reference from a reachable stack. -/
theorem popRef_sound {xs : List BValType} {ι : Init} {r : Option (RefType Nat)} {s : St}
    (h : (stOf xs ι).popRef = .ok (r, s)) :
    ∃ pre r', xs = pre ++ [.ref r'] ∧ r = some r' ∧ s = stOf pre ι := by
  simp only [St.popRef, bind, Except.bind] at h
  rcases eq_nil_or_snoc xs with rfl | ⟨pre, u, rfl⟩
  · obtain ⟨e, he⟩ := pop_stOf_nil ι
    rw [he] at h; cases h
  · rw [pop_stOf_snoc] at h
    cases u <;> simp [bad, pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨pre, _, rfl, rfl, rfl⟩

theorem step_sound_refIsNull {C : Ctx} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) .refIsNull = .ok s) : StepT C ι .refIsNull xs s := by
  simp only [checkInstr, checkFlat, bind, Except.bind] at h
  cases h₁ : (stOf xs ι).popRef with
  | error e => simp [h₁] at h
  | ok p =>
    obtain ⟨r, s₁⟩ := p
    simp only [h₁, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨pre, r', rfl, rfl, rfl⟩ := popRef_sound h₁
    exact ⟨pre, [.ref r'], [.ref r'], [.i32], ι, .refIsNull r', matchesL_refl C _, rfl,
      by rw [← h, push_stOf]⟩

theorem step_sound_refAsNonNull {C : Ctx} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) .refAsNonNull = .ok s) : StepT C ι .refAsNonNull xs s := by
  simp only [checkInstr, checkFlat, bind, Except.bind] at h
  cases h₁ : (stOf xs ι).popRef with
  | error e => simp [h₁] at h
  | ok p =>
    obtain ⟨r, s₁⟩ := p
    simp only [h₁, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨pre, r', rfl, rfl, rfl⟩ := popRef_sound h₁
    exact ⟨pre, [.ref r'], [.ref r'], [.ref ⟨false, r'.typ⟩], ι, .refAsNonNull r',
      matchesL_refl C _, rfl, by rw [← h]; exact push_stOf _ _ _⟩

theorem step_sound_select {C : Ctx} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) (.select none) = .ok s) : StepT C ι (.select none) xs s := by
  simp only [checkInstr, checkFlat, bind, Except.bind] at h
  cases h₁ : C.popT .i32 (stOf xs ι) with
  | error e => simp [h₁] at h
  | ok s₁ =>
    simp only [h₁] at h
    obtain ⟨pre₁, c, rfl, hc, rfl⟩ := popT_sound h₁
    rcases eq_nil_or_snoc pre₁ with rfl | ⟨pre₂, t, rfl⟩
    · obtain ⟨e, he⟩ := pop_stOf_nil ι
      simp [he] at h
    · rw [pop_stOf_snoc] at h
      rcases eq_nil_or_snoc pre₂ with rfl | ⟨pre, u, rfl⟩
      · obtain ⟨e, he⟩ := pop_stOf_nil ι
        simp [he] at h
      · simp only [pop_stOf_snoc] at h
        split at h
        · rename_i hc'
          simp only [Bool.and_eq_true, beq_iff_eq] at hc'
          obtain ⟨hn, rfl⟩ := hc'
          simp only [pure, Except.pure, Except.ok.injEq] at h
          exact ⟨pre, [t, t, .i32], [t, t, c], [t], ι, .select t hn,
            ⟨.inl rfl, .inl rfl, .inr hc, trivial⟩, by simp, by rw [← h, push_stOf]⟩
        · cases h

theorem step_sound_selectT {C : Ctx} {ts : List BValType} {xs : List BValType} {ι : Init}
    {s : St} (h : checkInstr C (stOf xs ι) (.select (some ts)) = .ok s) :
    StepT C ι (.select (some ts)) xs s := by
  match ts with
  | [t] =>
    simp only [checkInstr, checkFlat, bind, Except.bind] at h
    by_cases hv : C.valOk t = true
    · simp only [hv, pure, Except.pure] at h
      cases h₁ : C.popT .i32 (stOf xs ι) with
      | error e => simp [h₁] at h
      | ok s₁ =>
        simp only [h₁] at h
        obtain ⟨pre₁, c, rfl, hc, rfl⟩ := popT_sound h₁
        cases h₂ : C.popT t (stOf pre₁ ι) with
        | error e => simp [h₂] at h
        | ok s₂ =>
          simp only [h₂] at h
          obtain ⟨pre₂, u₁, rfl, hu₁, rfl⟩ := popT_sound h₂
          cases h₃ : C.popT t (stOf pre₂ ι) with
          | error e => simp [h₃] at h
          | ok s₃ =>
            simp only [h₃, ite_true, Except.ok.injEq] at h
            obtain ⟨pre, u₂, rfl, hu₂, rfl⟩ := popT_sound h₃
            exact ⟨pre, [t, t, .i32], [u₂, u₁, c], [t], ι, .selectT t hv,
              ⟨.inr hu₂, .inr hu₁, .inr hc, trivial⟩, by simp, by rw [← h, push_stOf]⟩
    · simp [hv, bad] at h
  | [] => simp [checkInstr, checkFlat, bad] at h
  | _ :: _ :: _ => simp [checkInstr, checkFlat, bad] at h

theorem step_sound {C : Ctx} {i : BInstr} (hf : fragF1 i = true) {xs : List BValType}
    {ι : Init} {s : St} (h : checkInstr C (stOf xs ι) i = .ok s) : StepT C ι i xs s := by
  by_cases he : inScope i = true
  · exact step_sound_ext he h
  by_cases hp : plainScope i = true
  · exact step_sound_plain hp h
  cases i <;> simp [fragF1, fragF0, he, hp] at hf <;>
    first
    | exact step_sound_nop h | exact step_sound_drop h | exact step_sound_localGet h
    | exact step_sound_localSet h | exact step_sound_localTee h | exact step_sound_brIf h
    | exact step_sound_refIsNull h | exact step_sound_refAsNonNull h
    | exact step_sound_select h | exact step_sound_selectT h
    | (rename_i o; cases o
       · exact step_sound_select h
       · exact step_sound_selectT h)

/-! ## Sequences -/

theorem checkSeq_cons (C : Ctx) (s : St) (i : BInstr) (is : List BInstr) :
    checkSeq C s (i :: is) = (checkInstr C s i >>= fun s' => checkSeq C s' is) := by
  rw [checkSeq]

/-- **Soundness** on the straight-line fragment `fragF1`: if the checker accepts `is` from
the reachable stack `xs`, it ends in a reachable stack `ys`, and `is` has type
`xs → ys` declaratively. -/
theorem checkSeq_sound {C : Ctx} {is : List BInstr} (hf : ∀ i ∈ is, fragF1 i = true)
    {xs : List BValType} {ι : Init} {s : St} (h : checkSeq C (stOf xs ι) is = .ok s) :
    ∃ ys ι', s = stOf ys ι' ∧ SeqT C ι is xs ys ι' := by
  induction is generalizing xs ι s with
  | nil =>
    rw [checkSeq] at h; cases h
    exact ⟨xs, ι, rfl, .nil⟩
  | cons i is ih =>
    rw [checkSeq_cons] at h
    cases h₁ : checkInstr C (stOf xs ι) i with
    | error e => simp [h₁, bind, Except.bind] at h
    | ok s₁ =>
      simp only [h₁, bind, Except.bind] at h
      obtain ⟨pre, a, a', b, ι₁, hi, hm, rfl, rfl⟩ :=
        step_sound (hf i (List.mem_cons_self ..)) h₁
      obtain ⟨ys, ι', rfl, hr⟩ := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)) h
      exact ⟨ys, ι', rfl, .cons hi hm hr⟩

/-! ## Completeness on `fragF0`, for a reflexive `C.sub` -/

theorem matchesL_snoc_inv {C : Ctx} : ∀ {a' L : List BValType} {t : BValType}, C.MatchesL a' (L ++ [t]) →
    ∃ a₀ c, a' = a₀ ++ [c] ∧ C.MatchesL a₀ L ∧ C.Matches c t
  | [c], [], _, ⟨h, _⟩ => ⟨[], c, rfl, trivial, h⟩
  | u :: a', _ :: L, _, ⟨hu, h⟩ => by
    obtain ⟨a₀, c, rfl, h₀, hc⟩ := matchesL_snoc_inv h
    exact ⟨u :: a₀, c, rfl, ⟨hu, h₀⟩, hc⟩
  | [], [], _, h | [], _ :: _, _, h => h.elim
  | _ :: _ :: _, [], _, ⟨_, h⟩ => by cases h

theorem matchesL_nil_inv {C : Ctx} {a' : List BValType} (h : C.MatchesL a' []) : a' = [] := by
  cases a' with
  | nil => rfl
  | cons _ _ => exact h.elim


section Complete

variable {C : Ctx} (hrefl : ∀ t, C.sub t t = true)
include hrefl

theorem matches_sub {u t : BValType} (h : C.Matches u t) : C.sub u t = true := by
  rcases h with rfl | h
  · exact hrefl _
  · exact h

theorem popT_complete {pre : List BValType} {u t : BValType} {ι : Init} (h : C.Matches u t) :
    C.popT t (stOf (pre ++ [u]) ι) = .ok (stOf pre ι) := by
  simp [Ctx.popT, pop_stOf_snoc, matches_sub hrefl h, bind, Except.bind, pure, Except.pure]

theorem popTs_complete : ∀ {ts a' pre : List BValType} {ι : Init}, C.MatchesL a' ts →
    C.popTs ts (stOf (pre ++ a') ι) = .ok (stOf pre ι)
  | [], [], _, _, _ => by simp [Ctx.popTs]; rfl
  | t :: ts, u :: a₀, pre, ι, ⟨hu, h₀⟩ => by
    rw [popTs_cons, show pre ++ u :: a₀ = (pre ++ [u]) ++ a₀ by simp,
      popTs_complete h₀]
    exact popT_complete hrefl hu
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => h.elim

theorem apply_complete {sig : Sig} {a' pre : List BValType} {ι : Init} (h : C.MatchesL a' sig.1) :
    C.apply sig (stOf (pre ++ a') ι) = .ok (stOf (pre ++ sig.2) ι) := by
  simp [Ctx.apply, popTs_complete hrefl h, bind, Except.bind, pure, Except.pure, push_stOf]

omit hrefl in
theorem matchesL_single_inv {a' : List BValType} {t : BValType} (h : C.MatchesL a' [t]) :
    ∃ u, a' = [u] ∧ C.Matches u t := by
  obtain ⟨a₀, c, rfl, h₀, hc⟩ := matchesL_snoc_inv (L := []) h
  rw [matchesL_nil_inv h₀]; exact ⟨c, rfl, hc⟩

theorem step_complete {i : BInstr} (hf : fragF0 i = true) {ι ι' : Init}
    {a a' b pre : List BValType} (hi : InstrT C ι i a b ι') (hm : C.MatchesL a' a) :
    checkInstr C (stOf (pre ++ a') ι) i = .ok (stOf (pre ++ b) ι') := by
  cases hi with
  | ext h =>
    rw [checkInstr_ext (inScope_iff.mpr (hasType_inScope h)), instrType?_eq_some_iff.mpr h]
    exact apply_complete hrefl hm
  | plain hs h => rw [checkInstr_plain hs, h]; exact apply_complete hrefl hm
  | nop => rw [matchesL_nil_inv hm]; simp [checkInstr, checkFlat]; rfl
  | drop t =>
    obtain ⟨u, rfl, -⟩ := matchesL_single_inv hm
    simp [checkInstr, checkFlat, pop_stOf_snoc, bind, Except.bind, pure, Except.pure]
  | localGet h hi =>
    rw [matchesL_nil_inv hm]
    simp only [checkInstr, checkFlat, h, List.append_nil]
    split
    · exact congrArg _ (push_stOf _ _ _)
    · rename_i hc
      rcases hi with hi | hi <;> simp_all [stOf]
  | localSet h =>
    obtain ⟨u, rfl, hu⟩ := matchesL_single_inv hm
    simp only [checkInstr, checkFlat, h, bind, Except.bind, pure, Except.pure]
    rw [popT_complete hrefl hu]; simp [stOf]
  | localTee h =>
    obtain ⟨u, rfl, hu⟩ := matchesL_single_inv hm
    simp only [checkInstr, checkFlat, h, bind, Except.bind, pure, Except.pure]
    rw [popT_complete hrefl hu]; simp [stOf, St.push, vals]
  | brIf hl =>
    obtain ⟨a₀, c, rfl, h₀, hc⟩ := matchesL_snoc_inv hm
    simp only [checkInstr, checkFlat, Ctx.label, hl, bind, Except.bind, pure, Except.pure]
    rw [← List.append_assoc, popT_complete hrefl hc]
    simp only [popTs_complete hrefl h₀, push_stOf]
  | _ => simp [fragF0, inScope, plainScope] at hf

/-- **Completeness** on `fragF0` for a reflexive `C.sub`. A declaratively typed sequence
from a reachable stack is accepted, and the checker ends in exactly the declarative
result. -/
theorem checkSeq_complete {is : List BInstr} (hf : ∀ i ∈ is, fragF0 i = true)
    {ι ι' : Init} {xs ys : List BValType} (h : SeqT C ι is xs ys ι') :
    checkSeq C (stOf xs ι) is = .ok (stOf ys ι') := by
  induction is generalizing xs ι with
  | nil => cases h; rw [checkSeq]; rfl
  | cons i is ih =>
    cases h with
    | cons hi hm hr =>
      rw [checkSeq_cons, step_complete hrefl (hf i (List.mem_cons_self ..)) hi hm]
      exact ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)) hr

end Complete

/-! ## The conditions are needed -/

theorem irrefl_seqT : SeqT irreflCtx #[false] irreflSeq [] [] #[true] := by
  have h₂ : SeqT irreflCtx #[false] [.localSet 0] ([] ++ [.i32]) [] #[true] :=
    .cons (pre := []) (a' := [.i32]) (.localSet rfl) ⟨.inl rfl, trivial⟩ (.nil (t := []))
  exact .cons (pre := []) (a' := []) (.plain rfl rfl) trivial h₂

theorem irrefl_rejected (s : St) : checkSeq irreflCtx (stOf [] #[false]) irreflSeq ≠ .ok s := by
  have : checkSeq irreflCtx (stOf [] #[false]) irreflSeq = .error "type mismatch" := rfl
  rw [this]; exact fun h => by cases h

theorem eqAnyCtx_refl (t : BValType) : eqAnyCtx.sub t t = true := by simp [eqAnyCtx]

theorem eqAny_seqT :
    SeqT eqAnyCtx #[] [.refAsNonNull] [.ref ⟨true, .eq⟩] [.ref ⟨false, .any⟩] #[] :=
  .cons (pre := []) (a' := [.ref ⟨true, .eq⟩]) (.refAsNonNull ⟨true, .any⟩)
    ⟨.inr rfl, trivial⟩ .nil

theorem eqAny_principal :
    checkSeq eqAnyCtx (stOf [.ref ⟨true, .eq⟩] #[]) [.refAsNonNull] =
      .ok (stOf [.ref ⟨false, .eq⟩] #[]) := rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
