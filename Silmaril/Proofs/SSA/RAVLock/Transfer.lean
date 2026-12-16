module

public import Silmaril.SSA.RAVLock.Defs
import Silmaril.Proofs.SSA.RAVLock.Owner

/-! Preservation under fractional transfers. -/

public section

namespace SSA.RAV.Lock.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}} {W F X : Type}
  [NomSepAlg A W] [Nominal A F] {s : Cfg A S W F X} {p p' pc pp q : Part A W F}
  {root t a k : A} {v : Views A} {c c' ca : Tree (thrSigF A F S).R X} {R : F}

omit [Infinite A] [NomSepAlg A W] [Nominal A F] in
theorem base (hb : Backed root v s) (ht : s.pool.val t = some (c,p))
    (he : p.2 = p'.2) {V : RA.View A} (hg : v.view (untid root t) ≤ V) :
    Backed root (v.setView (untid root t) V) (s.setThr t c' p') := by
  intro l Q r hl
  rw [Views.lock_setView]
  cases hb l Q r hl with
  | @thread x _ _ hx hh hv =>
    have h := hv.trans (v.le_view_setView _ hg (untid root x))
    by_cases e : x = t
    · subst x
      cases Option.some.inj (hx.symm.trans ht)
      exact .thread (FMap.val_insert_self _ _ _) (by unfold Has at *; rwa [← he]) h
    · exact .thread ((FMap.val_insert_of_ne _ e _).trans hx) hh h
  | stopped hx hh hv => exact .stopped hx hh (hv.trans (v.le_view_setView _ hg _))
  | lock hx hh hv => exact .lock hx hh (by rwa [Views.lock_setView])

theorem fork (hb : Backed root v s) (ht : s.pool.val t = some (c,p))
    (ha : s.pool.val a = none) (ha' : s.th.val a = none) (hne : t ≠ a)
    (hj : Join pc pp p) (hj' : Join pp (hdl W a R) p') :
    Backed root (v.setView (untid root a) (v.view (untid root t)))
      ((((s.setThr a ca pc).withTbl (s.toTbl.thIns a (R, .running))).setThr t c' p').setTok a R) := by
  intro l Q r hl
  rw [Views.lock_setView]
  cases hb l Q r hl with
  | @thread x _ _ hx hh hv =>
    have ne : x ≠ a := by rintro rfl; rw [ha] at hx; cases hx
    by_cases e : x = t
    · subst x
      cases Option.some.inj (hx.symm.trans ht)
      rcases (hasJoin hj).mp hh with h | h
      · exact .thread ((FMap.val_insert_of_ne _ hne.symm _).trans (FMap.val_insert_self _ _ _))
          h (by rwa [Views.view_setView_self])
      · exact .thread (FMap.val_insert_self _ _ _) ((hasJoin hj').mpr (.inl h))
          (by rwa [Views.view_setView_of_ne _ (untid_ne hne)])
    · exact .thread ((FMap.val_insert_of_ne _ e _).trans ((FMap.val_insert_of_ne _ ne _).trans hx))
        hh (by rwa [Views.view_setView_of_ne _ (untid_ne ne)])
  | @stopped x _ _ hx hh hv =>
    have ne : x ≠ a := by rintro rfl; rw [ha'] at hx; cases hx
    exact .stopped ((FMap.val_insert_of_ne _ ne _).trans hx) hh
      (by rwa [Views.view_setView_of_ne _ (untid_ne ne)])
  | lock hx hh hv => exact .lock hx hh (by rwa [Views.lock_setView])

omit [Infinite A] [NomSepAlg A W] [Nominal A F] in
theorem stop (hb : Backed root v s) (ht : s.pool.val t = some (c,p))
    (he : s.th.val t = some (R, .running)) :
    Backed root v (((s.withTbl (s.toTbl.thIns t (R, .stopped p))).dropThr t).dropTok t) := by
  intro l Q r hl
  cases hb l Q r hl with
  | @thread x _ _ hx hh hv =>
    by_cases e : x = t
    · subst x
      cases Option.some.inj (hx.symm.trans ht)
      exact .stopped (FMap.val_insert_self _ _ _) hh hv
    · exact .thread ((FMap.val_erase_of_ne _ e).trans hx) hh hv
  | @stopped x _ _ hx hh hv =>
    have ne : x ≠ t := by rintro rfl; rw [he] at hx; cases hx
    exact .stopped ((FMap.val_insert_of_ne _ ne _).trans hx) hh hv
  | lock hx hh hv => exact .lock hx hh hv

theorem joinChild (hb : Backed root v s) (ht : s.pool.val t = some (c,p))
    (ha : s.th.val a = some (R, .stopped q)) (hpa : s.pool.val a = none) (hr : a ≠ root)
    (hj : Join pp (hdl W a R) p) (hj' : Join pp q p') :
    Backed root ((v.setView (untid root t) (v.view (untid root t) ⊔ v.view (.inl a))).dropThr a)
      ((s.withTbl (s.toTbl.thDel a)).setThr t c' p') := by
  have ne : t ≠ a := by rintro rfl; rw [hpa] at ht; cases ht
  have nv (x : A) (e : x ≠ a) : untid root x ≠ Sum.inl a := by
    rw [← untid_of_ne hr]; exact untid_ne e
  intro l Q r hl
  rw [Views.lock_dropThr, Views.lock_setView]
  cases hb l Q r hl with
  | @thread x _ _ hx hh hv =>
    have hn : x ≠ a := by rintro rfl; rw [hpa] at hx; cases hx
    by_cases e : x = t
    · subst x
      cases Option.some.inj (hx.symm.trans ht)
      have hf := ((hasJoin hj).mp hh).resolve_right (hasHdl a R)
      exact .thread (FMap.val_insert_self _ _ _) ((hasJoin hj').mpr (.inl hf))
        (by rw [Views.view_dropThr_of_ne _ (nv t ne), Views.view_setView_self]
            exact hv.trans (RA.View.le_sup_left _ _))
    · exact .thread ((FMap.val_insert_of_ne _ e _).trans hx) hh
        (by rwa [Views.view_dropThr_of_ne _ (nv x hn), Views.view_setView_of_ne _ (untid_ne e)])
  | @stopped x _ _ hx hh hv =>
    by_cases e : x = a
    · subst x
      cases Option.some.inj (hx.symm.trans ha)
      exact .thread (FMap.val_insert_self _ _ _) ((hasJoin hj').mpr (.inr hh))
        (by rw [Views.view_dropThr_of_ne _ (nv t ne), Views.view_setView_self]
            rw [untid_of_ne hr] at hv
            exact hv.trans (RA.View.le_sup_right _ _))
    · exact .stopped ((FMap.val_erase_of_ne _ e).trans hx) hh
        (by rw [Views.view_dropThr_of_ne _ (nv x e)]
            exact hv.trans (v.le_view_setView _ (RA.View.le_sup_left _ _) _))
  | lock hx hh hv => exact .lock hx hh (by rwa [Views.lock_dropThr, Views.lock_setView])

theorem detach (hb : Backed root v s) (ht : s.pool.val t = some (c,p))
    (he : ∀ Q r, s.th.val a = some (Q, .stopped r) → r = emp) (hj : Join p' (hdl W a R) p) :
    Backed root v ((s.withTbl (s.toTbl.thDel a)).setThr t c' p') := by
  intro l Q r hl
  cases hb l Q r hl with
  | @thread x _ _ hx hh hv =>
    by_cases e : x = t
    · subst x
      cases Option.some.inj (hx.symm.trans ht)
      exact .thread (FMap.val_insert_self _ _ _) (((hasJoin hj).mp hh).resolve_right (hasHdl a R)) hv
    · exact .thread ((FMap.val_insert_of_ne _ e _).trans hx) hh hv
  | @stopped x _ _ hx hh hv =>
    have hn : x ≠ a := by
      intro e
      subst x
      rw [he _ _ hx] at hh
      exact FMap.not_mem_dom_iff.mpr rfl hh
    exact .stopped ((FMap.val_erase_of_ne _ hn).trans hx) hh hv
  | lock hx hh hv => exact .lock hx hh hv

/-- Publication supplies a new witness for this lock. For every other
lock the previous witness follows its fraction through the split. -/
theorem publish (hb : Backed root v s) (ht : s.pool.val t = some (c,p))
    (hk : ∀ Q r, s.lk.val k ≠ some (Q, .free r))
    (hsplit : ∀ l, l ≠ k → Has p l → Has q l ∨ Has pp l)
    {cl : LCell F} (hj : Join pp (SSA.cell W k cl) p') :
    Backed root (v.setLock k (v.view (untid root t)))
      ((s.withTbl (s.toTbl.lkIns k (R, .free q))).setThr t c' p') := by
  intro l Q r hl
  by_cases e : l = k
  · subst l
    rw [Views.lock_setLock_self]
    exact .thread (FMap.val_insert_self _ _ _) ((hasJoin hj).mpr (.inr ((hasCell cl).mpr rfl)))
      (by rw [Views.view_setLock])
  rw [Views.lock_setLock_of_ne _ e]
  have hold := (FMap.val_insert_of_ne s.lk e (R, .free q)).symm.trans hl
  cases hb l Q r hold with
  | @thread x _ _ hx hh hv =>
    by_cases et : x = t
    · subst x
      cases Option.some.inj (hx.symm.trans ht)
      rcases hsplit l e hh with h | h
      · exact .lock (FMap.val_insert_self _ _ _) h (by rwa [Views.lock_setLock_self])
      · exact .thread (FMap.val_insert_self _ _ _) ((hasJoin hj).mpr (.inl h))
          (by rwa [Views.view_setLock])
    · exact .thread ((FMap.val_insert_of_ne _ et _).trans hx) hh (by rwa [Views.view_setLock])
  | stopped hx hh hv => exact .stopped hx hh (by rwa [Views.view_setLock])
  | @lock x _ _ hx hh hv =>
    have hn : x ≠ k := by rintro rfl; exact hk _ _ hx
    exact .lock ((FMap.val_insert_of_ne _ hn _).trans hx) hh (by rwa [Views.lock_setLock_of_ne _ hn])

/-- Acquisition and destruction consume the free entry and import both
its part and its published view. -/
theorem takeLock (hb : Backed root v s) (ht : s.pool.val t = some (c,p))
    (hk : s.lk.val k = some (R, .free q)) {T : Tbl A W F}
    (he : T.th = s.th) (hother : ∀ l, l ≠ k → T.lk.val l = s.lk.val l)
    (hnew : ∀ Q r, T.lk.val k ≠ some (Q, .free r))
    (hkeep : ∀ l, l ≠ k → Has p l → Has pp l) (hj : Join pp q p') :
    Backed root ((v.setView (untid root t) (v.view (untid root t) ⊔ v.lock k)).dropLock k)
      ((s.withTbl T).setThr t c' p') := by
  intro l Q r hl
  have e : l ≠ k := by rintro rfl; exact hnew _ _ hl
  rw [Views.lock_dropLock_of_ne _ e, Views.lock_setView]
  cases hb l Q r ((hother _ e).symm.trans hl) with
  | @thread x _ _ hx hh hv =>
    by_cases et : x = t
    · subst x
      cases Option.some.inj (hx.symm.trans ht)
      exact .thread (FMap.val_insert_self _ _ _) ((hasJoin hj).mpr (.inl (hkeep l e hh)))
        (by rw [Views.view_dropLock, Views.view_setView_self]
            exact hv.trans (RA.View.le_sup_left _ _))
    · exact .thread ((FMap.val_insert_of_ne _ et _).trans hx) hh
        (by rwa [Views.view_dropLock, Views.view_setView_of_ne _ (untid_ne et)])
  | stopped hx hh hv =>
    exact .stopped (show T.th.val _ = _ by rwa [he]) hh
      (by rw [Views.view_dropLock]
          exact hv.trans (v.le_view_setView _ (RA.View.le_sup_left _ _) _))
  | @lock x _ _ hx hh hv =>
    by_cases ek : x = k
    · subst x
      cases Option.some.inj (hx.symm.trans hk)
      exact .thread (FMap.val_insert_self _ _ _) ((hasJoin hj).mpr (.inr hh))
        (by rw [Views.view_dropLock, Views.view_setView_self]
            exact hv.trans (RA.View.le_sup_right _ _))
    · exact .lock ((hother _ ek).trans hx) hh (by rwa [Views.lock_dropLock_of_ne _ ek, Views.lock_setView])

theorem removeCell {cl : LCell F} (hj : Join pp (SSA.cell W k cl) p) {l : A}
    (hn : l ≠ k) (hh : Has p l) : Has pp l :=
  ((hasJoin hj).mp hh).resolve_right (fun h => hn ((hasCell cl).mp h))

end SSA.RAV.Lock.Proofs
