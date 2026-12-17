module

import Silmaril.SSA.RestrictiveExits.ReadOnly.Thms

/-! Client for partial S8 in Neel Krishnaswami's threaded calculus.
One entry returns on an empty heap. The other jumps to itself. -/

open SSA SSA.Ref SSA.Std SSA.SepAlg Silmaril.SSA.RestrictiveExits
open scoped ProdAlg
noncomputable section

private abbrev T := thr ℕ
private abbrev heap : Owned T := stPart T SepAlg.emp
private abbrev D := CDer (specs ℕ) (eff ℕ) (ax ℕ)
private abbrev ret : sig.LTy := .arr .unit
private abbrev entries : sig.LTy := .prod ret ret
private abbrev K : LTyR T.parts [] ret := .arr .unit .emp .one
private abbrev H : LTyR T.parts [] entries := .prod K K

private def body : Lbl sig [] (.prod ret entries) entries :=
  .pair (.fst .stoup) (.snd (.snd .stoup))

private def live : Lbl sig [] ret entries := .fix .stoup body

private def padded : Lbl sig [] ret entries :=
  .fst (.fix .stoup (.pair (LTm.dropR (N := ret) body) (.snd (.snd .stoup))))

private theorem omitEntry : LEqv live padded := (LEqv.fix_dead ..).symm

private theorem before : D (.lab .part K (live.emb T) H) :=
  .fix (.stoup .part) (.pair .part (.fst .part (.stoup .part)) (.snd .part (.snd .part (.stoup .part))))

private theorem after : D (.lab .part K (padded.emb T) H) := by
  have i : D (.lab .part (.prod K (.prod H K)) .stoup (.prod K (.prod H K))) := .stoup .part
  have j := CDer.pair .part (.fst .part i) (.fst .part (.snd .part i))
  exact .fst .part (.fix (.stoup .part) (.pair .part
    (.pair .part (.fst .part j) (.snd .part (.snd .part j))) (.snd .part (.snd .part i))))

example (b : Bool) : D (.eqLab b K (live.emb T) (padded.emb T) H) :=
  ReadOnly.heap_lab omitEntry before after (by intro _ x _; cases x <;> exact trivial)

private def spin (t : Lbl sig [] ret entries) : Reg sig [] ret := .app (.snd t) .unit

private theorem start {t : Lbl sig [] ret entries} (d : D (.lab .part K (t.emb T) H)) :
    D (.reg .part K ((spin t).emb T) .emp .one) :=
  .app .part (.snd .part d) .unit (Fx.le_refl _)

example (b : Bool) : D (.eqReg b K ((spin live).emb T) ((spin padded).emb T) .emp) :=
  ReadOnly.heap_reg (.app_congr (.snd_congr omitEntry) (.refl _)) (start before) trivial (start after) trivial

-- The first entry succeeds in one round; no number of rounds suffices for the second.
example : heap ∈ Terminating.twp (specs ℕ) .unit (live.emb T) () (K.at ()) (.inl ()) :=
  (Terminating.heap_stages (K := K) body () (.inl ()) heap).mpr ⟨1, rfl⟩

private theorem spin_partial (ε : Fx) : ¬ D (.reg .tot K ((spin live).emb T) .emp ε) := by
  intro d
  obtain ⟨B, a⟩ := Terminating.heap_reg_iff.mp ⟨ε, d⟩
  have run := a () () (show heap ∈ (Assn.emp : CAssn T []).sat () from rfl)
  obtain ⟨i, h⟩ := (Terminating.heap_stages (B := B) (K := K) body () (.inr ()) heap).mp run
  induction i with
  | zero => exact h
  | succ _ ih => exact ih h

example (ε : Fx) : ¬ D (.reg .tot K ((spin padded).emb T) .emp ε) :=
  fun d => spin_partial ε (Terminating.same_reg (.app_congr (.snd_congr omitEntry.symm) (.refl _)) d)
