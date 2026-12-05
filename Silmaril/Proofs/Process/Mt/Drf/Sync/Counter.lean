module

public import Silmaril.Process.Mt.Drf.Sync.Counter.Defs

/-!
# Countermodels to `Task.drfSc` (proofs)

The header is `Silmaril/Process/Mt/Drf/Sync/Counter/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.Sync.Counter

open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.Sync.Counter
open Silmaril.X86.MemEvent (Event Kind Agree Patched readSet writeSet)

/-! ## Bytes -/

theorem set1_get (a b : Nat) (m : Memory) :
    (set1 a m).bytes[b]? = if a = b then some 1 else m.bytes[b]? := by
  simp [set1, Memory.install, Std.ExtHashMap.getElem?_insert]

theorem is1_set1 {a b : Nat} {m : Memory} : Is1 (set1 a m) b ↔ a = b ∨ Is1 m b := by
  unfold Is1; rw [set1_get]; split <;> simp_all

theorem set1_ne {a b : Nat} (m : Memory) (h : b ≠ a) : (set1 a m).bytes[b]? = m.bytes[b]? := by
  rw [set1_get]; simp [Ne.symm h]

theorem not_is1_m0 (a : Nat) : ¬ Is1 m0 a := by simp [Is1, m0]

theorem writeSet_st (a : Nat) : writeSet [stEv] a ↔ a = 10 := by
  simp [writeSet, stEv, Event.Covers, Kind.writes]; omega

theorem readSet_st (a : Nat) : ¬ readSet [stEv] a := by simp [readSet, stEv, Kind.reads]

theorem writeSet_ld (a : Nat) : ¬ writeSet [ldEv] a := by simp [writeSet, ldEv, Kind.writes]

theorem readSet_ld (a : Nat) : readSet [ldEv] a ↔ a = 20 := by
  simp [readSet, ldEv, Event.Covers, Kind.reads]; omega

/-! ## Exact access lists -/

theorem cx_evLocal (v : Bool) : EvLocal (cx v) := by
  intro t s m g s' es m' hs n hn
  cases hs with
  | store hp =>
    refine ⟨set1 10 n, .store (by unfold Memory.permits; rw [← hn.1]; exact hp), ?_⟩
    refine ⟨rfl, rfl, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · rw [(writeSet_st a).1 ha, set1_get, set1_get]; simp
    · exact set1_ne _ (fun h => ha ((writeSet_st a).2 h))
    · exact set1_ne _ (fun h => ha ((writeSet_st a).2 h))
    · rw [(writeSet_st a).1 ha, set1_get]; exact ⟨hp, rfl⟩
  | load0 h =>
    have h20 := hn.2 20 ((readSet_ld 20).2 rfl)
    refine ⟨n, .load0 (fun h' => h (by unfold Is1 at h' ⊢; rw [h20]; exact h')), ?_⟩
    exact ⟨rfl, rfl, fun a ha => absurd ha (writeSet_ld a), fun _ _ => rfl, fun _ _ => rfl,
      fun a ha => absurd ha (writeSet_ld a)⟩
  | load1 h =>
    have h20 := hn.2 20 ((readSet_ld 20).2 rfl)
    refine ⟨n, .load1 (by unfold Is1 at h ⊢; rw [← h20]; exact h), ?_⟩
    exact ⟨rfl, rfl, fun a ha => absurd ha (writeSet_ld a), fun _ _ => rfl, fun _ _ => rfl,
      fun a ha => absurd ha (writeSet_ld a)⟩

/-! ## The premises that tell the variants apart -/

theorem cxFetch_primFp : PrimFp (cxP false) := by
  intro p sp hp
  simp only [cxP] at hp
  split at hp
  · cases hp
    refine ⟨⟨fun t args sh ret sh2 hpost => ?_, fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩,
      fun _ _ _ => Iff.rfl⟩
    obtain ⟨-, rfl⟩ := hpost
    exact ⟨rfl, fun a ha => by
      show (set1 20 sh.mem).bytes[a]? = _
      exact set1_ne _ ha⟩
  · cases hp

theorem cxFetch_not_syncLocal : ¬ SyncLocal (cx false) (cxP false) := by
  intro h
  have hs : (cx false).step 2 (0 : Nat) m0 () (.prim 0 [] fun _ => (1 : Nat)) :=
    .fetch (not_is1_m0 10)
  have hn := h 2 { st := .run (0 : Nat) } (0 : Nat) m0 () _ hs trivial (set1 10 m0) ⟨rfl, fun a ha => by
    refine (set1_ne _ ?_).symm
    rintro rfl
    simp [UOut.Touches, UOut.Writes, cxP, spFetch] at ha⟩
  cases hn with
  | fetch h' => exact h' (is1_set1.2 (.inl rfl))

theorem cxFp_syncLocal : SyncLocal (cx true) (cxP true) := by
  intro t r s m g o hs ho n _
  cases hs with
  | call => exact .call
  | _ => exact ho.elim

theorem cxFp_not_primFp : ¬ PrimFp (cxP true) := by
  intro h
  have := ((h 0 spFp (by simp [cxP])).1.1 0 [] ⟨m0, {}, (), true⟩ 0 _
    ⟨by simp [Is1, m0], rfl⟩).2 20 id
  simp [set1_get, m0] at this

/-! ## SC runs -/

/-- What every SC-reachable configuration satisfies: both threads running, thread `1` past its
store only once address `10` holds `1`, thread `2` past its call only once address `20` does,
and never thread `1` at pc `2` (missed thread `2`'s write) with thread `2` at pc `1` (missed
thread `1`'s). -/
def Inv {v : Bool} (C : MtCfg (cx v).St Unit sc.S) : Prop :=
  ∃ p1 p2 : Nat, C.th = thf p1 p2 ∧ C.ms.regions = m0.regions ∧ C.status = none ∧
    (1 ≤ p1 → Is1 C.ms 10) ∧ (1 ≤ p2 → Is1 C.ms 20) ∧ (p1 = 2 → p2 ≠ 1)

theorem thf_eq {p1 p2 t : Nat} {r : TRec Nat} (h : thf p1 p2 t = some r) :
    (t = 1 ∧ r = { st := .run p1 }) ∨ (t = 2 ∧ r = { st := .run p2 }) := by
  unfold thf at h; split at h
  · exact .inl ⟨by assumption, (Option.some.inj h).symm⟩
  · split at h
    · exact .inr ⟨by assumption, (Option.some.inj h).symm⟩
    · cases h

theorem setTh_thf1 (p1 p2 q : Nat) : setTh (thf p1 p2) 1 { st := .run q } = thf q p2 := by
  funext t; simp only [setTh, upd, thf]; split <;> simp_all

theorem setTh_thf2 (p1 p2 q : Nat) : setTh (thf p1 p2) 2 { st := .run q } = thf p1 q := by
  funext t; simp only [setTh, upd, thf]; split <;> simp_all

theorem inv_init (v : Bool) : Inv (v := v) cxC0 :=
  ⟨0, 0, rfl, rfl, rfl, by omega, by omega, by omega⟩

theorem inv_step {v : Bool} {C C' : MtCfg (cx v).St Unit sc.S} (h : Inv C)
    (hs : MtStep (cx v) sc (cxP v) (Base.none Unit) C C') : Inv C' := by
  obtain ⟨p1, p2, hth, hreg, hst, h1, h2, h12⟩ := h
  cases hs with
  | @user t r s s' es m ms' hl ht hr hs hm =>
    change ms' = m at hm
    subst hm
    rw [hth] at ht
    change CxStep v t s C.ms () (.step s' es _) at hs
    cases hs with
    | store =>
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht
      · cases hr
        refine ⟨1, p2, by rw [hth]; exact setTh_thf1 .., hreg, hst, fun _ => is1_set1.2 (.inl rfl),
          fun h => is1_set1.2 (.inr (h2 h)), by omega⟩
      · cases h
    | load0 h =>
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht
      · cases hr
        have hp2 : p2 = 0 := by
          by_contra hne; exact h (h2 (by omega))
        refine ⟨2, p2, by rw [hth]; exact setTh_thf1 .., hreg, hst, fun _ => h1 (by omega), h2,
          by omega⟩
      · cases h
    | load1 h =>
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht
      · cases hr
        exact ⟨3, p2, by rw [hth]; exact setTh_thf1 .., hreg, hst, fun _ => h1 (by omega), h2,
          by omega⟩
      · cases h
  | @prim t r s p args k sp ret sh2 hl ht hr hy hs hp hpre hpost =>
    rw [hth] at ht
    change CxStep v t s C.ms () (.prim p args k) at hs
    cases hs with
    | fetch h =>
      obtain ⟨h', -⟩ | ⟨-, rfl⟩ := thf_eq ht
      · cases h'
      · cases hr
        simp only [cxP, ↓reduceIte, Option.some.injEq, Bool.false_eq_true] at hp
        subst hp
        obtain ⟨rfl, rfl⟩ := hpost
        have hp1 : p1 = 0 := by
          by_contra hne; exact h (h1 (by omega))
        refine ⟨p1, 1, by rw [hth]; exact setTh_thf2 .., hreg, hst,
          fun h => by omega, fun _ => is1_set1.2 (.inl rfl), by omega⟩
    | call =>
      obtain ⟨h', -⟩ | ⟨-, rfl⟩ := thf_eq ht
      · cases h'
      · cases hr
        simp only [cxP, ↓reduceIte, Option.some.injEq] at hp
        subst hp
        obtain ⟨rfl, rfl⟩ := hpost
        refine ⟨p1, _, by rw [hth]; exact setTh_thf2 .., hreg, hst,
          fun h => is1_set1.2 (.inr (h1 h)), fun _ => is1_set1.2 (.inl rfl), fun hp1 => ?_⟩
        have := h1 (by omega)
        simp [MtCfg.sh, sc, this]
  | lib hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | gettid hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | setTid hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | futexBlock hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | futexAgain hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | futexWake hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | clone hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | exitClear hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | exitPlain hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | exitGroup hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | base hl ht hr hy hs => change CxStep v _ _ _ _ _ at hs; cases hs
  | spurious hl ht hr =>
    rw [hth] at ht
    obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := thf_eq ht <;> cases hr
  | flush hf => exact hf.elim

theorem inv_reach {v : Bool} {C : MtCfg (cx v).St Unit sc.S}
    (h : MtReach (cx v) sc (cxP v) (Base.none Unit) cxC0 C) : Inv C := by
  induction h with
  | refl => exact inv_init v
  | tail _ hs ih => exact inv_step ih hs

theorem cx_not_sc (v : Bool) : ¬ ∃ C, MtReach (cx v) sc (cxP v) (Base.none Unit) cxC0 C ∧
    C.th 1 = some { st := .run (2 : Nat) } ∧ C.th 2 = some { st := .run (1 : Nat) } := by
  rintro ⟨C, hC, h1, h2⟩
  obtain ⟨p1, p2, hth, -, -, -, -, h12⟩ := inv_reach hC
  rw [hth] at h1 h2
  obtain ⟨-, h1⟩ | ⟨h, -⟩ := thf_eq h1
  · obtain ⟨h, -⟩ | ⟨-, h2⟩ := thf_eq h2
    · cases h
    · cases h1; cases h2; exact h12 rfl rfl
  · cases h

/-! ## Race freedom -/

theorem cx_tid {v : Bool} {t s : Nat} {m : Memory} {o : UOut Nat Unit} (h : CxStep v t s m () o) :
    t = 1 ∨ t = 2 := by
  cases h <;> simp

/-- Thread `1` writes only address `10`, and touches address `20` only at pc `1`. -/
theorem cx_one {v : Bool} {s : Nat} {m : Memory} {o : UOut Nat Unit} (h : CxStep v 1 s m () o)
    (r : TRec Nat) : (∀ a, o.Writes (cxP v) r a → a = 10) ∧
      ∀ a, o.Touches (cxP v) r a → a = 10 ∨ (a = 20 ∧ s = 1) := by
  cases h <;> refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;>
    simp_all [UOut.Writes, UOut.Touches, writeSet_st, readSet_st, writeSet_ld, readSet_ld]

/-- Thread `2` touches only address `20`, and only while address `10` does not hold `1`. -/
theorem cx_two {v : Bool} {s : Nat} {m : Memory} {o : UOut Nat Unit} (h : CxStep v 2 s m () o)
    (r : TRec Nat) : ∀ a, o.Touches (cxP v) r a → a = 20 ∧ ¬ Is1 m 10 := by
  cases h <;> intro a ha <;> simp_all [UOut.Writes, UOut.Touches, cxP, spFetch, spFp]

theorem cx_raceFree (v : Bool) : RaceFree (cx v) (cxP v) (Base.none Unit) cxC0 := by
  rintro C hC ⟨t, u, r, r', s, s', o, o', htu, ht, hr, hu, hr', hs, hs', -, a, hc⟩
  obtain ⟨p1, p2, hth, -, -, h1, -, -⟩ := inv_reach hC
  rw [hth] at ht hu
  change CxStep v t s C.ms () o at hs
  change CxStep v u s' C.ms () o' at hs'
  -- Thread `1` at pc `1` has stored to address `10`.
  have hpc : ∀ {s r}, thf p1 p2 1 = some r → r.st = .run s → s = 1 → Is1 C.ms 10 :=
    fun ht hr hs => by
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := thf_eq ht
      · cases hr; exact h1 (by omega)
      · cases h
  rcases cx_tid hs with rfl | rfl <;> rcases cx_tid hs' with rfl | rfl
  · exact htu rfl
  · have h1 := cx_one hs r; have h2 := cx_two hs' r'
    rcases hc with ⟨hw, ht'⟩ | ⟨hw, ht'⟩
    · have := h1.1 a hw; have := (h2 a ht').1; omega
    · obtain ⟨ha, hn⟩ := h2 a (.inl hw)
      rcases h1.2 a ht' with h | ⟨-, hs1⟩
      · omega
      · exact hn (hpc ht hr hs1)
  · have h1 := cx_one hs' r'; have h2 := cx_two hs r
    rcases hc with ⟨hw, ht'⟩ | ⟨hw, ht'⟩
    · obtain ⟨ha, hn⟩ := h2 a (.inl hw)
      rcases h1.2 a ht' with h | ⟨-, hs1⟩
      · omega
      · exact hn (hpc hu hr' hs1)
    · have := h1.1 a hw; have := (h2 a ht').1; omega
  · exact htu rfl

/-! ## The TSO run -/

theorem overlay_regions (m : Memory) (L : List BufEntry) : (overlay m L).regions = m.regions := by
  induction L generalizing m with
  | nil => rfl
  | cons e L ih => exact ih _

section
variable {v : Bool}

/-- Thread `1`'s store, into its buffer. -/
theorem store_step (C : MtCfg (cx v).St Unit tso.S) (hl : C.Live (cx v))
    (ht : C.th 1 = some { st := .run (0 : Nat) })
    (hp : (tso.view C.ms 1).permits .write 10 = true) :
    MtStep (cx v) tso (cxP v) (Base.none Unit) C
      { C with
        th := setTh C.th 1 { st := .run (1 : Nat) }
        ms := { C.ms with
          buf := upd C.ms.buf 1 (C.ms.buf 1 ++ writesOf [stEv] (set1 10 (tso.view C.ms 1))) } } :=
  MtStep.user (C := C) (t := 1) (r := { st := .run (0 : Nat) }) (s := (0 : Nat))
    (s' := (1 : Nat)) (es := some [stEv]) (m := set1 10 (tso.view C.ms 1)) hl ht rfl
    (CxStep.store hp) ⟨overlay_regions _ _, by simp [barrier, stEv]⟩

/-- Thread `1`'s load, missing address `20`. -/
theorem load0_step (C : MtCfg (cx v).St Unit tso.S) (hl : C.Live (cx v))
    (ht : C.th 1 = some { st := .run (1 : Nat) }) (h : ¬ Is1 (tso.view C.ms 1) 20) :
    MtStep (cx v) tso (cxP v) (Base.none Unit) C
      { C with
        th := setTh C.th 1 { st := .run (2 : Nat) }
        ms := { C.ms with
          buf := upd C.ms.buf 1 (C.ms.buf 1 ++ writesOf [ldEv] (tso.view C.ms 1)) } } :=
  MtStep.user (C := C) (t := 1) (r := { st := .run (1 : Nat) }) (s := (1 : Nat))
    (s' := (2 : Nat)) (es := some [ldEv]) (m := tso.view C.ms 1) hl ht rfl
    (CxStep.load0 h) ⟨overlay_regions _ _, by simp [barrier, ldEv]⟩

/-- Thread `2`'s call, with its buffer drained, while address `10` does not hold `1`: it
writes address `20` and goes to pc `1`. -/
theorem call_step (C : MtCfg (cx v).St Unit tso.S) (hl : C.Live (cx v))
    (ht : C.th 2 = some { st := .run (0 : Nat) }) (hy : C.ms.buf 2 = [])
    (h : ¬ Is1 C.ms.mem 10) :
    MtStep (cx v) tso (cxP v) (Base.none Unit) C
      { C with
        th := setTh C.th 2 { st := .run (1 : Nat) }
        ms := { C.ms with mem := set1 20 C.ms.mem } } := by
  have hv : tso.view C.ms 2 = C.ms.mem := by
    show overlay _ _ = _; rw [hy]; rfl
  cases v with
  | false =>
    exact MtStep.prim (C := C) (t := 2) (r := { st := .run (0 : Nat) }) (s := (0 : Nat))
      (k := fun _ => (1 : Nat)) (sp := spFetch) (ret := 0)
      (sh2 := { C.sh tso with mem := set1 20 C.ms.mem }) hl ht rfl hy
      (CxStep.fetch (by rw [hv]; exact h)) rfl trivial ⟨rfl, rfl⟩
  | true =>
    exact MtStep.prim (C := C) (t := 2) (r := { st := .run (0 : Nat) }) (s := (0 : Nat))
      (k := fun w => if w = 0 then (1 : Nat) else (2 : Nat)) (sp := spFp) (ret := 0)
      (sh2 := { C.sh tso with mem := set1 20 C.ms.mem }) hl ht rfl hy CxStep.call rfl trivial
      ⟨by simp [MtCfg.sh, tso, h], rfl⟩

/-- A flush of thread `t`'s oldest entry. -/
theorem flush_step (C : MtCfg (cx v).St Unit tso.S) (t : Nat) (e : BufEntry)
    (rest : List BufEntry) (hb : C.ms.buf t = e :: rest) :
    MtStep (cx v) tso (cxP v) (Base.none Unit) C
      { C with ms := ⟨{ C.ms.mem with bytes := Memory.install C.ms.mem.bytes e.1 e.2 },
        upd C.ms.buf t rest⟩ } :=
  MtStep.flush ⟨t, e, rest, hb, rfl⟩

/-- **The non-SC run**: thread `1` stores (buffered) and loads address `20` before thread `2`
writes it; thread `2` calls while thread `1`'s store is still buffered; the buffer drains. -/
theorem cx_tso (v : Bool) : ∃ c, MtReach (cx v) tso (cxP v) (Base.none Unit) cxC0.toTso c ∧
    c.Drained ∧ c.th 1 = some { st := .run (2 : Nat) } ∧ c.th 2 = some { st := .run (1 : Nat) } := by
  refine ⟨_, ((((Relation.ReflTransGen.single
    (store_step (v := v) cxC0.toTso ⟨rfl, rfl⟩ rfl rfl)).tail
    (load0_step _ ⟨rfl, rfl⟩ rfl (by
      simp [Is1, tso, overlay, upd, writesOf, stEv, set1, Kind.writes, Memory.install, cxC0,
        MtCfg.toTso, m0]))).tail
    (call_step _ ⟨rfl, rfl⟩ rfl rfl (not_is1_m0 10))).tail
    (flush_step _ 1 _ [] rfl)),
    fun t => ?_, rfl, rfl⟩
  by_cases h : t = 1
  · subst h; simp [upd]
  · simp [upd, h, cxC0, MtCfg.toTso]

end

end Silmaril.Proofs.Process.Mt.Sync.Counter
