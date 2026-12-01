module

public import Silmaril.Machine.Page.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! # Compressed kernel pages: normalization proofs

Proofs for `Silmaril.Machine.Page.Normalize`.

## Contents

* `mkBranch_normal` — `mkBranch` preserves `Page.Normal`.
* `normalize_read` — `normalize` preserves every byte read.
* `normalize_normal` — `normalize p` satisfies `Page.Normal`.
* `normalize_fixes_normal` — `normalize` is the identity on pages satisfying `Normal`.
* `normalize_idem` — `normalize (normalize p) = normalize p`.
* `normal_uniq` — two `Normal` pages with identical reads are structurally equal.
* `uniform_ne_branch` — a `Normal` branch cannot read as a uniform page.
* `normalize_eq_iff` — `normalize p = normalize q ↔ ∀ i < 2^h, p.read i = q.read i`.
* `update_normal` — `Page.update` preserves `Page.Normal`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.Page

open Silmaril.Machine.Page

/-! ### Arithmetic helpers -/

private lemma two_pow_succ (h : Nat) : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring

private lemma lt_two_pow_succ_of_lt {h i : Nat} (hi : i < 2 ^ h) : i < 2 ^ (h + 1) := by
  have := two_pow_succ h; omega

private lemma add_pow_lt {h i : Nat} (hi : i < 2 ^ h) : i + 2 ^ h < 2 ^ (h + 1) := by
  have := two_pow_succ h; omega

private lemma sub_lt_two_pow {h i : Nat}
    (hge : 2 ^ h ≤ i) (hlt : i < 2 ^ (h + 1)) : i - 2 ^ h < 2 ^ h := by
  have := two_pow_succ h; omega

/-! ### Normal.left / right / hne projections -/

/-- Extract left-child normality from a normal branch. -/
theorem Normal.left {h : Nat} {l r : Page h} :
    Page.Normal (Page.branch l r) → Page.Normal l := fun hn =>
  match hn with | .branch hl _ _ => hl

/-- Extract right-child normality from a normal branch. -/
theorem Normal.right {h : Nat} {l r : Page h} :
    Page.Normal (Page.branch l r) → Page.Normal r := fun hn =>
  match hn with | .branch _ hr _ => hr

/-- Extract the distinctness witness from a normal branch. -/
theorem Normal.hne {h : Nat} {l r : Page h} :
    Page.Normal (Page.branch l r) →
    ¬ ∃ b : UInt8, l = Page.uniform b ∧ r = Page.uniform b := fun hn =>
  match hn with | .branch _ _ hne => hne

/-! ### mkBranch preserves Normal -/

/-- `mkBranch l r` is normal whenever `l` and `r` are. -/
theorem mkBranch_normal {h : Nat} {l r : Page h}
    (hl : Page.Normal l) (hr : Page.Normal r) : Page.Normal (Page.mkBranch l r) := by
  unfold Page.mkBranch
  cases l with
  | uniform bl =>
    cases r with
    | uniform br =>
      split_ifs with hb
      · -- equal uniforms: collapsed to uniform, trivially normal
        exact Page.Normal.uniform bl
      · -- different uniforms: branch is normal (witnesses differ by hb)
        apply Page.Normal.branch (Page.Normal.uniform bl) (Page.Normal.uniform br)
        intro ⟨b, hbl, hbr⟩
        injection hbl with hbl; injection hbr with hbr
        subst hbl; subst hbr
        simp at hb
    | branch _ _ =>
      exact Page.Normal.branch (Page.Normal.uniform bl) hr
        (fun ⟨_, _, hbr⟩ => by simp at hbr)
  | branch _ _ =>
    exact Page.Normal.branch hl hr
      (fun ⟨_, hbl, _⟩ => by simp at hbl)

/-! ### Semantic preservation -/

/-- `mkBranch` reads identically to the equivalent `branch`. -/
private lemma mkBranch_read_eq {h : Nat} (l r : Page h) (i : Nat) :
    (Page.mkBranch l r).read i = (Page.branch l r).read i := by
  cases l with
  | uniform bl =>
    cases r with
    | uniform br =>
      simp only [Page.mkBranch]
      split_ifs with hb
      · have : bl = br := eq_of_beq hb; subst this; simp [Page.read]
      · rfl
    | branch _ _ => rfl
  | branch _ _ => rfl

/-- Normalization preserves every byte read. -/
theorem normalize_read : ∀ {h : Nat} (p : Page h) (i : Nat),
    (Page.normalize p).read i = p.read i := by
  intro h
  induction h with
  | zero =>
    intro p i; cases p with | uniform b => rfl
  | succ h ih =>
    intro p i
    cases p with
    | uniform b => rfl
    | branch l r =>
      simp only [Page.normalize]
      rw [mkBranch_read_eq]
      simp only [Page.read]
      split_ifs with hlt
      · exact ih l i
      · exact ih r (i - 2 ^ h)

/-! ### Normalization result is Normal -/

/-- `Page.normalize p` satisfies `Page.Normal`. -/
theorem normalize_normal : ∀ {h : Nat} (p : Page h), Page.Normal (Page.normalize p) := by
  intro h
  induction h with
  | zero =>
    intro p; cases p with | uniform b => exact Page.Normal.uniform b
  | succ h ih =>
    intro p
    cases p with
    | uniform b => exact Page.Normal.uniform b
    | branch l r =>
      simp only [Page.normalize]
      exact mkBranch_normal (ih l) (ih r)

/-! ### normalize fixes Normal pages -/

/-- If `hne` holds, `mkBranch l r` does not collapse and equals `branch l r`. -/
private lemma mkBranch_eq_branch {h : Nat} {l r : Page h}
    (hne : ¬ ∃ b : UInt8, l = Page.uniform b ∧ r = Page.uniform b) :
    Page.mkBranch l r = Page.branch l r := by
  unfold Page.mkBranch
  cases l with
  | uniform bl =>
    cases r with
    | uniform br =>
      split_ifs with hb
      · exact absurd ⟨bl, rfl, by rw [eq_of_beq hb]⟩ hne
      · rfl
    | branch _ _ => rfl
  | branch _ _ => rfl

/-- `Page.normalize` is the identity on pages that already satisfy `Page.Normal`. -/
theorem normalize_fixes_normal : ∀ {h : Nat} {p : Page h},
    Page.Normal p → Page.normalize p = p := by
  intro h p hn
  induction hn with
  | uniform b => rfl
  | branch hl hr hne ihl ihr =>
    simp only [Page.normalize, ihl, ihr]
    exact mkBranch_eq_branch hne

/-! ### Idempotency -/

/-- `Page.normalize` is idempotent: normalizing a normal page is a no-op. -/
theorem normalize_idem {h : Nat} (p : Page h) :
    Page.normalize (Page.normalize p) = Page.normalize p :=
  normalize_fixes_normal (normalize_normal p)

/-! ### Canonical-form uniqueness -/

/-- Two `Page.Normal` pages at the same height with identical in-bounds reads
are structurally equal.  Proof by induction on `h`; the uniform-vs-branch case
is closed by showing both children of the branch would have to be the same
uniform value, contradicting the `Normal.branch` condition. -/
theorem normal_uniq : ∀ {h : Nat} (p q : Page h),
    Page.Normal p → Page.Normal q →
    (∀ i, i < 2 ^ h → p.read i = q.read i) → p = q := by
  intro h
  induction h with
  | zero =>
    intro p q _ _ hreads
    cases p with | uniform bp =>
    cases q with | uniform bq =>
    have hbp : bp = bq := by
      have h0 := hreads 0 (by norm_num)
      simpa [Page.read] using h0
    subst hbp; rfl
  | succ h ih =>
    intro p q hp hq hreads
    cases p with
    | uniform bp =>
      cases q with
      | uniform bq =>
        have hbp : bp = bq := by
          have h0 := hreads 0 (by positivity)
          simpa [Page.read] using h0
        subst hbp; rfl
      | branch ql qr =>
        -- contradiction: branch ql qr reads uniformly as bp, so ql = qr = uniform bp,
        -- but Normal.hne forbids that.
        exfalso
        have hql : Page.Normal ql := (hq.left)
        have hqr : Page.Normal qr := (hq.right)
        -- left child reads all bp
        have ql_eq : ql = Page.uniform bp := by
          apply ih ql (.uniform bp) hql (Page.Normal.uniform bp)
          intro i hi
          have h1 := hreads i (lt_two_pow_succ_of_lt hi)
          simp only [Page.read, if_pos hi] at h1
          simpa [Page.read] using h1.symm
        -- right child reads all bp
        have qr_eq : qr = Page.uniform bp := by
          apply ih qr (.uniform bp) hqr (Page.Normal.uniform bp)
          intro i hi
          have h1 := hreads (i + 2 ^ h) (add_pow_lt hi)
          simp only [Page.read, if_neg (show ¬ (i + 2 ^ h < 2 ^ h) by omega),
                     Nat.add_sub_cancel] at h1
          simpa [Page.read] using h1.symm
        exact hq.hne ⟨bp, ql_eq, qr_eq⟩
    | branch pl pr =>
      cases q with
      | uniform bq =>
        exfalso
        have hpl : Page.Normal pl := hp.left
        have hpr : Page.Normal pr := hp.right
        have pl_eq : pl = Page.uniform bq := by
          apply ih pl (.uniform bq) hpl (Page.Normal.uniform bq)
          intro i hi
          have h1 := hreads i (lt_two_pow_succ_of_lt hi)
          simp only [Page.read, if_pos hi] at h1
          simpa [Page.read] using h1
        have pr_eq : pr = Page.uniform bq := by
          apply ih pr (.uniform bq) hpr (Page.Normal.uniform bq)
          intro i hi
          have h1 := hreads (i + 2 ^ h) (add_pow_lt hi)
          simp only [Page.read, if_neg (show ¬ (i + 2 ^ h < 2 ^ h) by omega),
                     Nat.add_sub_cancel] at h1
          simpa [Page.read] using h1
        exact hp.hne ⟨bq, pl_eq, pr_eq⟩
      | branch ql qr =>
        -- both branches: apply IH to left and right halves separately
        have pl_eq : pl = ql := by
          apply ih pl ql hp.left hq.left
          intro i hi
          have h1 := hreads i (lt_two_pow_succ_of_lt hi)
          simp only [Page.read, if_pos hi] at h1
          exact h1
        have pr_eq : pr = qr := by
          apply ih pr qr hp.right hq.right
          intro i hi
          have h1 := hreads (i + 2 ^ h) (add_pow_lt hi)
          simp only [Page.read, if_neg (show ¬ (i + 2 ^ h < 2 ^ h) by omega),
                     Nat.add_sub_cancel] at h1
          exact h1
        subst pl_eq; subst pr_eq; rfl

/-! ### Uniform-vs-branch impossibility -/

/-- A `Normal` branch page cannot have all bytes equal to a constant.
This is the impossibility half of canonical-form uniqueness: distinct
canonical trees cannot be semantically equivalent. -/
theorem uniform_ne_branch {h : Nat} {l r : Page h}
    (hn : Page.Normal (Page.branch l r)) (b : UInt8)
    (hreads : ∀ i, i < 2 ^ (h + 1) → (Page.branch l r).read i = b) : False := by
  have heq : @Page.branch h l r = Page.uniform b :=
    normal_uniq (.branch l r) (.uniform b) hn (Page.Normal.uniform b)
      (fun i hi => by rw [hreads i hi]; simp [Page.read])
  simp at heq

/-! ### Extensional equality iff canonical equality -/

/-- `Page.normalize p = Page.normalize q` iff `p` and `q` agree on every
in-bounds read.  Normalization is a canonical representative of the
byte-content equivalence class. -/
theorem normalize_eq_iff {h : Nat} (p q : Page h) :
    Page.normalize p = Page.normalize q ↔
    ∀ i, i < 2 ^ h → p.read i = q.read i := by
  constructor
  · intro heq i _
    rw [← normalize_read p i, ← normalize_read q i, heq]
  · intro hreads
    apply normal_uniq (normalize_normal p) (normalize_normal q)
    intro i hi
    rw [normalize_read, normalize_read]
    exact hreads i hi

/-! ### update preserves Normal -/

/-- `Page.update` preserves `Page.Normal` when the input is normal.
Since `update` rebuilds every branch on the written path using `mkBranch`,
normality is maintained. -/
theorem update_normal : ∀ {h : Nat} {p : Page h}, Page.Normal p →
    ∀ (i : Nat) (v : UInt8), Page.Normal (p.update i v) := by
  intro h
  induction h with
  | zero =>
    intro p _ i v
    cases p with | uniform _ => exact Page.Normal.uniform v
  | succ h ih =>
    intro p hp i v
    cases p with
    | uniform b =>
      simp only [Page.update]
      split_ifs with hlt
      · exact mkBranch_normal (ih (Page.Normal.uniform b) i v) (Page.Normal.uniform b)
      · exact mkBranch_normal (Page.Normal.uniform b) (ih (Page.Normal.uniform b) (i - 2 ^ h) v)
    | branch l r =>
      simp only [Page.update]
      split_ifs with hlt
      · exact mkBranch_normal (ih hp.left i v) hp.right
      · exact mkBranch_normal hp.left (ih hp.right (i - 2 ^ h) v)

end Silmaril.Proofs.Machine.Page
