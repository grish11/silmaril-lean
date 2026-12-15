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

variable {α : Type} [Observer α]

private theorem occupied_iff (o : α) (e : Entry) :
    (facts o).Occupied (top e.row.name) ↔ occupiedRoot o e := by
  simp [Facts.Occupied, facts, occupiedRoot, List.any_eq_true, Prod.exists]

private theorem perform_spec (q : Request) (o : α) (rows : List Row) (es : List Entry)
    (h : q.op.adds = false) : Action q (facts o) rows es (perform q o rows es) := by
  cases ho : q.op <;> simp [ho, Op.adds] at h
  · simp [perform, ho]
    exact .list ho
  · cases hl : es.all (safeLink es)
    · simp [perform, ho, hl]
      exact .unsafeLink ho (by simpa using hl)
    · have links := List.all_eq_true.mp hl
      cases hd : q.dryrun
      · cases hf : es.any (occupiedRoot o)
        · have clear : ∀ e ∈ es, ¬(facts o).Occupied (top e.row.name) := by
            simpa [occupied_iff] using hf
          cases hv : es.all (fun e => Observer.vacant o (top e.row.name)) <;>
            simp [perform, ho, hl, hd, hf, hv]
          · exact .insufficient ho links hd clear (by simpa [facts] using hv)
          · exact .extract ho links hd clear (List.all_eq_true.mp hv)
        · simp [perform, ho, hl, hd, hf]
          exact .occupied ho links hd (by simpa [occupied_iff] using hf)
      · simp [perform, ho, hl, hd]
        exact .previewExtract ho links hd
  · cases hd : q.dryrun <;> simp [perform, ho, hd]
    · exact .remove ho hd
    · exact .previewRemove ho hd

private theorem perform_eq {q : Request} {o : α} {rows : List Row} {es : List Entry} {out : Result}
    (h : Action q (facts o) rows es out) : perform q o rows es = out := by
  cases h <;> simp_all [perform, occupied_iff, facts]
  all_goals grind

private theorem eval_rules (l : Limits) (q : Request) (o : α) :
    Rules l q (facts o) (evalWith l q o) := by
  unfold evalWith preflight finish
  cases ha : q.op.adds
  · cases hx : Observer.completeArchive? o with
    | none =>
      simp
      exact .missing ha (by simp [facts, hx])
    | some xs =>
      by_cases hb : WithinRows l q xs
      · cases hr : readRows (xs.mergeSort byName) with
        | none =>
          simp [hb, hr]
          apply Rules.invalidMember ha hx hb
          rintro ⟨es, he⟩
          rw [(readRows_iff ..).mpr he] at hr
          cases hr
        | some es =>
          have he := (readRows_iff ..).mp hr
          by_cases hc : xs.Pairwise (fun r s => coexist r s = true)
          · cases hs : selectorsValid q xs <;> simp [hb, hr, hc, hs]
            · exact .badSelector ha hx hb he hc hs
            · exact .accepted ha hx hb he hc hs (perform_spec _ _ _ _ ha)
          · simp [hb, hr, hc]
            exact .conflict ha hx hb he hc
      · simp [hb]
        exact .limit ha hx hb
  · simp
    exact .unsupported ha

private theorem rules_eq {l : Limits} {q : Request} {o : α} {out : Result}
    (h : Rules l q (facts o) out) : evalWith l q o = out := by
  cases h with
  | unsupported ha => simp [evalWith, preflight, ha]
  | missing ha hn =>
    have hx : Observer.completeArchive? o = none := by
      cases he : Observer.completeArchive? o with
      | none => rfl
      | some xs => exact (hn ⟨xs, he⟩).elim
    simp [evalWith, preflight, ha, hx]
  | limit ha hx hb =>
    simp only [facts] at hx
    simp [evalWith, preflight, ha, hx, hb]
  | @invalidMember xs ha hx hb hn =>
    have hr : readRows (xs.mergeSort byName) = none := by
      cases he : readRows _ with
      | none => rfl
      | some es => exact (hn ⟨es, (readRows_iff ..).mp he⟩).elim
    simp only [facts] at hx
    simp [evalWith, preflight, finish, ha, hx, hb, hr]
  | conflict ha hx hb he hc =>
    simp only [facts] at hx
    simp [evalWith, preflight, finish, ha, hx, hb, (readRows_iff ..).mpr he, hc]
  | badSelector ha hx hb he hc hs =>
    simp only [facts] at hx
    simp [evalWith, preflight, finish, ha, hx, hb, (readRows_iff ..).mpr he, hc, hs]
  | accepted ha hx hb he hc hs hp =>
    simp only [facts] at hx
    simp [evalWith, preflight, finish, ha, hx, hb, (readRows_iff ..).mpr he, hc, hs, perform_eq hp]

theorem rules_iff (l : Limits) (q : Request) (o : α) (out : Result) :
    evalWith l q o = out ↔ Rules l q (facts o) out :=
  ⟨fun h => h ▸ eval_rules l q o, rules_eq⟩

theorem archive_suffices {β : Type} [Observer β] (l : Limits) (q : Request) {a : α} {b : β}
    (same : Observer.completeArchive? a = Observer.completeArchive? b)
    (skip : q.op ≠ .extract ∨ q.dryrun = true) : evalWith l q a = evalWith l q b := by
  have same_action (rs : List Row) (es : List Entry) : perform q a rs es = perform q b rs es := by
    cases ho : q.op <;> simp_all [perform]
  simp only [evalWith, preflight, finish, same, same_action]

theorem extract_vacant {l : Limits} {q : Request} {w : World} {names : List String}
    {writes : Filesystem} (h : Spec l q w (.ok (.extracted names writes)))
    {p : String} {n : Node} (hp : (p, n) ∈ writes) : w.has (.vacant (top p)) := by
  cases h with
  | accepted _ _ _ _ _ _ action =>
    cases action with
    | extract _ _ _ _ vacant =>
      obtain ⟨e, he, eq⟩ := List.mem_map.mp hp
      have name : e.row.name = p := congrArg Prod.fst eq
      rw [← name]
      exact vacant e he

theorem limit_iff (l : Limits) (q : Request) (a : Facts) :
    Rules l q a (.error .limit) ↔
      q.op.adds = false ∧ ∃ xs, a (.complete xs) ∧ ¬WithinRows l q xs := by
  constructor
  · intro h
    cases h with
    | limit ha hx hb => exact ⟨ha, _, hx, hb⟩
    | accepted _ _ _ _ _ _ act => cases act
  · rintro ⟨ha, xs, hx, hb⟩
    exact .limit ha hx hb

private theorem path_mono {l k : Limits} (h : Relaxes l k) {s : String}
    (p : PathFits l s) : PathFits k s :=
  ⟨h _ _ p.1, h _ _ p.2.1, fun t ht => h _ _ (p.2.2 t ht)⟩

theorem within_mono {l k : Limits} (h : Relaxes l k) {q : Request} {xs : List Row}
    (p : WithinRows l q xs) : WithinRows k q xs := by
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

theorem rules_relax {l k : Limits} {q : Request} {a : Facts} {out : Result}
    (h : Relaxes l k) (s : Rules l q a out) (hn : out ≠ .error .limit) : Rules k q a out := by
  cases s with
  | unsupported ha => exact .unsupported ha
  | missing ha hx => exact .missing ha hx
  | limit => exact (hn rfl).elim
  | invalidMember ha hx hb hr => exact .invalidMember ha hx (within_mono h hb) hr
  | conflict ha hx hb he hc => exact .conflict ha hx (within_mono h hb) he hc
  | badSelector ha hx hb he hc hs => exact .badSelector ha hx (within_mono h hb) he hc hs
  | accepted ha hx hb he hc hs hp => exact .accepted ha hx (within_mono h hb) he hc hs hp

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

theorem supported_member_iff {q : Request} {o : Observations} (bounds : Within supported q o) {r : Row}
    (mem : r ∈ o.archive) (c : Content) : shape r ∧ Payload r.sz r.data c ↔ Valid r c := by
  obtain ⟨hn, hd⟩ := bounds.2.2.2 r mem
  refine ⟨fun h => supported_row hn hd h.1 h.2, ?_⟩
  rintro ⟨path, lo, hi, rep⟩
  have name := ((supported_path _).mp path).1
  have total := bounds.2.1
  simp [Fits, supported] at total
  have size := declared_le_total mem
  have small : r.sz < 2^63 := by omega
  cases h : r.data <;> cases c <;> simp_all [represents, shape, Payload]

private theorem action_unique {q : Request} {a : Facts} {xs : List Row} {es : List Entry}
    {v w : Result} (h : Action q a xs es v) (k : Action q a xs es w) : v = w := by
  cases h <;> cases k <;> grind

private theorem reads_unique {xs : List Row} {es fs : List Entry}
    (h : Reads xs es) (k : Reads xs fs) : es = fs :=
  Option.some.inj (((readRows_iff ..).mpr h).symm.trans ((readRows_iff ..).mpr k))

theorem deterministic {l : Limits} {q : Request} {w : World} {a b : Result}
    (ha : Spec l q w a) (hb : Spec l q w b) : a = b := by
  have onlyArchive := w.consistent.archive
  cases ha <;> cases hb <;> grind [reads_unique, action_unique]

end Silmaril.Proofs.Formats.Sqlite.Sqlar.Logical
