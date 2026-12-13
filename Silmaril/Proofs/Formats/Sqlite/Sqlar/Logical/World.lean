module

public import Silmaril.Formats.Sqlite.Sqlar.Logical.Spec
public import Silmaril.Formats.Sqlite.Sqlar.Logical.Observer

public section
namespace Silmaril.Proofs.Formats.Sqlite.Sqlar.Logical
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Formats.Sqlite.Sqlar.Logical

theorem consistent_subset {a b : Facts} (sub : a.Subset b)
    (ok : b.Consistent) : a.Consistent where
  archive _ _ h k := ok.archive _ _ (sub _ h) (sub _ k)
  node _ _ _ h k := ok.node _ _ _ (sub _ h) (sub _ k)
  vacant r v bad := by
    apply ok.vacant r (sub _ v)
    rcases bad with reserved | ⟨p, n, hp, root⟩
    · exact .inl (sub _ reserved)
    · exact .inr ⟨p, n, sub _ hp, root⟩
  absent _ _ h k := ok.absent _ _ (sub _ h) (sub _ k)

theorem stable_consistent {a : Facts} {steps : Nat} {v : Fin (steps + 1) → View}
    (h : Stable a v) : a.Consistent where
  archive xs ys hx hy := (h.archive 0 xs hx).symm.trans (h.archive 0 ys hy)
  node p m n hm hn := Option.some.inj ((h.present 0 p m hm).symm.trans (h.present 0 p n hn))
  vacant r hv bad := by
    obtain ⟨absent, free⟩ := h.vacant 0 r hv
    rcases bad with reserved | ⟨p, n, hp, root⟩
    · rw [h.reserved 0 r reserved] at free
      cases free
    · have empty := h.roots 0 p (root ▸ absent)
      rw [h.present 0 p n hp] at empty
      cases empty
  absent r n hv hp := by
    have empty := (h.vacant 0 r hv).1
    rw [h.present 0 r n hp] at empty
    cases empty

theorem observations_facts (o : Observations) (f : Fact) :
    facts o f ↔ match f with
      | .complete xs => o.archive = xs
      | .present p n => (p, n) ∈ o.present
      | .vacant r => r ∈ o.vacant
      | .reserved r => r ∈ o.reserved := by
  cases f <;> simp [facts, Observer.completeArchive?, Observer.present, Observer.vacant, Observer.reserved]

private theorem action_mono {q : Request} {a : Facts} {w : World} {xs : List Row}
    {es : List Entry} {v : Value} (sub : a.Subset w.has)
    (act : Action q a xs es (.ok v)) : Action q w.has xs es (.ok v) := by
  cases act with
  | list op => exact .list op
  | remove op dry => exact .remove op dry
  | previewRemove op dry => exact .previewRemove op dry
  | previewExtract op links dry => exact .previewExtract op links dry
  | extract op links dry _ vacant =>
    have roots : ∀ e ∈ es, w.has (.vacant (top e.row.name)) := fun e he => sub _ (vacant e he)
    exact .extract op links dry (fun e he => w.consistent.vacant _ (roots e he)) roots

theorem success_mono {l : Limits} {q : Request} {a : Facts} {w : World} {v : Value}
    (sub : a.Subset w.has) (ok : Rules l q a (.ok v)) : Spec l q w (.ok v) := by
  cases ok with
  | accepted ha hx hb he hc hs action =>
    exact .accepted ha (sub _ hx) hb he hc hs (action_mono sub action)

/-- Existence uses classical case distinctions over facts without an executable observer. -/
theorem spec_total (l : Limits) (q : Request) (w : World) : ∃ out, Spec l q w out := by
  cases ha : q.op.adds
  · by_cases hx : ∃ xs, w.has (.complete xs)
    swap; exact ⟨_, .missing ha hx⟩
    obtain ⟨xs, hx⟩ := hx
    by_cases hb : WithinRows l q xs
    swap; exact ⟨_, .limit ha hx hb⟩
    by_cases he : ∃ es, Reads (xs.mergeSort byName) es
    swap; exact ⟨_, .invalidMember ha hx hb he⟩
    obtain ⟨es, he⟩ := he
    by_cases hc : xs.Pairwise (fun r s => coexist r s = true)
    swap; exact ⟨_, .conflict ha hx hb he hc⟩
    cases hs : selectorsValid q xs
    · exact ⟨_, .badSelector ha hx hb he hc hs⟩
    · let chosen := es.filter fun e => picks q e.row
      suffices ∃ out, Action q w.has (xs.mergeSort byName) chosen out by
        obtain ⟨out, act⟩ := this
        exact ⟨out, .accepted ha hx hb he hc hs act⟩
      cases ho : q.op <;> simp [ho, Op.adds] at ha
      · exact ⟨_, .list ho⟩
      · by_cases links : ∀ e ∈ chosen, safeLink chosen e
        swap; exact ⟨_, .unsafeLink ho (by simpa using links)⟩
        cases hd : q.dryrun
        · by_cases clear : ∀ e ∈ chosen, ¬w.has.Occupied (top e.row.name)
          swap; exact ⟨_, .occupied ho links hd (by simpa using clear)⟩
          by_cases hv : ∀ e ∈ chosen, w.has (.vacant (top e.row.name))
          · exact ⟨_, .extract ho links hd clear hv⟩
          · exact ⟨_, .insufficient ho links hd clear (by simpa using hv)⟩
        · exact ⟨_, .previewExtract ho links hd⟩
      · cases hd : q.dryrun
        · exact ⟨_, .remove ho hd⟩
        · exact ⟨_, .previewRemove ho hd⟩
  · exact ⟨_, .unsupported ha⟩

end Silmaril.Proofs.Formats.Sqlite.Sqlar.Logical
