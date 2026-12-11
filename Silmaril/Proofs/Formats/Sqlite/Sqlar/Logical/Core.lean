module

public import Silmaril.Formats.Sqlite.Sqlar.Logical.Eval
public import Silmaril.Formats.Sqlite.Sqlar.Logical.Spec

public section
namespace Silmaril.Proofs.Formats.Sqlite.Sqlar.Logical
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Formats.Sqlite.Sqlar.Logical

theorem decode_iff (sz : Int) (d : Data) (c : Content) :
    decode sz d = some c ↔ Payload sz d c := by
  cases d with
  | null => cases c <;> simp [decode, Payload]
  | text => cases c <;> simp [decode, Payload]
  | blob b =>
    constructor
    · simp only [decode]
      split
      · intro h
        cases h
        exact ⟨by assumption, .inl rfl⟩
      · split
        · split
          · simp
          · split
            · intro h
              cases h
              exact ⟨by assumption, .inr ⟨by omega, by assumption⟩⟩
            · simp
        · simp
    · cases c with
      | directory | link => simp [Payload]
      | file bytes =>
        rintro ⟨rfl, rfl | ⟨shorter, decoded⟩⟩
        · simp [decode]
        · have h : (bytes.size : Int) ≠ b.size := by omega
          simp [decode, h, shorter, decoded]

theorem readRows_iff (rs : List Row) (es : List Entry) :
    readRows rs = some es ↔ Reads rs es := by
  induction rs generalizing es with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons r rs ih =>
    constructor
    · intro h
      cases hs : shape r <;> simp [readRows, guard, hs, Option.bind_eq_some_iff] at h
      obtain ⟨c, hc, rest, hr, rfl⟩ := h
      exact .cons hs ((decode_iff ..).mp hc) ((ih _).mp hr)
    · intro h
      cases h with
      | cons hs hc hr =>
        simp [readRows, guard, hs, (decode_iff ..).mpr hc, (ih _).mpr hr]

private theorem perform_spec (i : Input) (rows : List Row) (es : List Entry)
    (h : i.cmd.op.adds = false) : Action i rows es (perform i rows es) := by
  cases ho : i.cmd.op <;> simp [ho, Op.adds] at h
  · simp [perform, ho]
    exact .list ho
  · cases hl : es.all (safeLink es)
    · simp [perform, ho, hl]
      exact .unsafeLink ho (by simpa using hl)
    · have links := List.all_eq_true.mp hl
      cases hd : i.cmd.dryrun
      · cases hf : es.all (freshRoot i) <;> simp [perform, ho, hl, hd, hf]
        · exact .occupied ho links hd (by simpa using hf)
        · exact .extract ho links hd (List.all_eq_true.mp hf)
      · simp [perform, ho, hl, hd]
        exact .previewExtract ho links hd
  · cases hd : i.cmd.dryrun <;> simp [perform, ho, hd]
    · exact .remove ho hd
    · exact .previewRemove ho hd

private theorem perform_eq {i : Input} {rows : List Row} {es : List Entry} {out : Result}
    (h : Action i rows es out) : perform i rows es = out := by
  cases h <;> simp_all [perform]
  grind

private theorem eval_spec (l : Limits) (i : Input) : Spec l i (eval l i) := by
  unfold eval
  cases ha : i.cmd.op.adds
  · by_cases hb : Within l i
    · cases hr : readRows (i.archive.mergeSort byName) with
      | none =>
        simp [hb, hr]
        apply Spec.invalidMember ha hb
        rintro ⟨es, he⟩
        rw [(readRows_iff ..).mpr he] at hr
        cases hr
      | some es =>
        have he := (readRows_iff ..).mp hr
        by_cases hc : i.archive.Pairwise (fun r s => coexist r s = true)
        · cases hs : selectorsValid i <;> simp [hb, hr, hc]
          · exact .badSelector ha hb he hc hs
          · exact .accepted ha hb he hc hs (perform_spec _ _ _ ha)
        · simp [hb, hr, hc]
          exact .conflict ha hb he hc
    · simp [hb]
      exact .limit ha hb
  · simp
    exact .unsupported ha

private theorem spec_eq {l : Limits} {i : Input} {out : Result}
    (h : Spec l i out) : eval l i = out := by
  cases h with
  | unsupported ha => simp [eval, ha]
  | limit ha hb => simp [eval, ha, hb]
  | invalidMember ha hb hn =>
    have hr : readRows (i.archive.mergeSort byName) = none := by
      cases he : readRows _ with
      | none => rfl
      | some es => exact (hn ⟨es, (readRows_iff ..).mp he⟩).elim
    simp [eval, ha, hb, hr]
  | conflict ha hb he hc => simp [eval, ha, hb, (readRows_iff ..).mpr he, hc]
  | badSelector ha hb he hc hs => simp [eval, ha, hb, (readRows_iff ..).mpr he, hc, hs]
  | accepted ha hb he hc hs hp =>
    simp [eval, ha, hb, (readRows_iff ..).mpr he, hc, hs, perform_eq hp]

theorem eval_iff (l : Limits) (i : Input) (out : Result) :
    eval l i = out ↔ Spec l i out :=
  ⟨fun h => h ▸ eval_spec l i, spec_eq⟩

theorem limit_iff (l : Limits) (i : Input) :
    Spec l i (.error .limit) ↔ i.cmd.op.adds = false ∧ ¬Within l i := by
  constructor
  · intro h
    cases h with
    | limit ha hb => exact ⟨ha, hb⟩
    | accepted _ _ _ _ _ a => cases a
  · exact fun h => .limit h.1 h.2

private theorem path_mono {l k : Limits} (h : Relaxes l k) {s : String}
    (p : PathFits l s) : PathFits k s :=
  ⟨h _ _ p.1, h _ _ p.2.1, fun t ht => h _ _ (p.2.2 t ht)⟩

theorem within_mono {l k : Limits} (h : Relaxes l k) {i : Input}
    (p : Within l i) : Within k i := by
  obtain ⟨count, size, names, rows⟩ := p
  refine ⟨h _ _ count, h _ _ size, fun s hs => path_mono h (names s hs), ?_⟩
  intro r hr
  obtain ⟨name, payload⟩ := rows r hr
  refine ⟨path_mono h name, ?_⟩
  unfold PayloadFits at payload ⊢
  cases hd : r.data with
  | null => trivial
  | text t =>
    simp only [hd] at payload
    exact ⟨h _ _ payload.1, fun ho hs => path_mono h (payload.2 ho hs)⟩
  | blob b =>
    simp only [hd] at payload
    exact fun hb => h _ _ (payload hb)

theorem spec_relax {l k : Limits} {i : Input} {out : Result}
    (h : Relaxes l k) (s : Spec l i out) (hn : out ≠ .error .limit) : Spec k i out := by
  cases s with
  | unsupported ha => exact .unsupported ha
  | limit => exact (hn rfl).elim
  | invalidMember ha hb hr => exact .invalidMember ha (within_mono h hb) hr
  | conflict ha hb he hc => exact .conflict ha (within_mono h hb) he hc
  | badSelector ha hb he hc hs => exact .badSelector ha (within_mono h hb) he hc hs
  | accepted ha hb he hc hs hp => exact .accepted ha (within_mono h hb) he hc hs hp

theorem supported_path (s : String) :
    relative s ↔ safePath s ∧ PathFits supported s := by
  simp [relative, safePath, PathFits, Fits, supported, component]
  grind

private theorem supported_row {q : Request} {r : Row} {c : Content}
    (hn : PathFits supported r.name) (hd : PayloadFits supported q r)
    (hs : shape r) (hc : Payload r.sz r.data c) : Valid r c := by
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨name, lo⟩, hi⟩, kind⟩ := hs
  refine ⟨(supported_path r.name).mpr ⟨name, hn⟩, lo, hi, ?_⟩
  cases h : r.data <;> cases c <;>
    simp_all [represents, Payload, PayloadFits, supported, Fits]

private theorem declared_le_total {rs : List Row} {r : Row} (h : r ∈ rs) :
    r.sz.toNat ≤ (rs.map fun s => s.sz.toNat).sum := by
  induction rs with
  | nil => cases h
  | cons s rs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := ih ht
      omega

theorem supported_member_iff {i : Input} (bounds : Within supported i) {r : Row}
    (mem : r ∈ i.archive) (c : Content) : shape r ∧ Payload r.sz r.data c ↔ Valid r c := by
  obtain ⟨hn, hd⟩ := bounds.2.2.2 r mem
  refine ⟨fun h => supported_row hn hd h.1 h.2, ?_⟩
  rintro ⟨path, lo, hi, rep⟩
  have name := ((supported_path _).mp path).1
  have total := bounds.2.1
  simp [Fits, supported] at total
  have size := declared_le_total mem
  have small : r.sz < 2^63 := by omega
  cases h : r.data <;> cases c <;> simp_all [represents, shape, Payload]

end Silmaril.Proofs.Formats.Sqlite.Sqlar.Logical
