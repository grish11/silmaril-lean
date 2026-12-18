module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI5.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KKeepSt.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KTbl.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed3.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI5
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (RdL S4K)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_i5_tact_lk {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {lab : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T g lab T' g') {m : 𝔸} (hne : T'.lk.val m ≠ T.lk.val m) {R : Fml}
    {p : Part 𝔸 W Fml} (he : T'.lk.val m = some (R, .free p)) : supp (𝔸 := 𝔸) p ⊆ lab.names := by
  cases h with
  | fork => exact absurd rfl hne
  | stop => exact absurd rfl hne
  | join => exact absurd rfl hne
  | detach => exact absurd rfl hne
  | newlock ℓ R' pR _ _ _ _ _ =>
    by_cases hm : m = ℓ
    · subst hm
      have h1 : (some (R', LockE.free pR) : Option (Fml × LockE (Part 𝔸 W Fml))) =
          some (R, .free p) := (FMap.val_insert_self _ _ _).symm.trans he
      simp only [Option.some.injEq, Prod.mk.injEq, LockE.free.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      intro a ha
      simp [Lbl.names, ha]
    · exact absurd (FMap.val_insert_of_ne _ hm _) hne
  | acquire ℓ cl r _ _ _ _ _ =>
    by_cases hm : m = ℓ
    · subst hm
      have h1 : (some (cl.fml, LockE.held) : Option (Fml × LockE (Part 𝔸 W Fml))) =
          some (R, .free p) := (FMap.val_insert_self _ _ _).symm.trans he
      simp at h1
    · exact absurd (FMap.val_insert_of_ne _ hm _) hne
  | release ℓ cl pR _ _ _ _ _ _ =>
    by_cases hm : m = ℓ
    · subst hm
      have h1 : (some (cl.fml, LockE.free pR) : Option (Fml × LockE (Part 𝔸 W Fml))) =
          some (R, .free p) := (FMap.val_insert_self _ _ _).symm.trans he
      simp only [Option.some.injEq, Prod.mk.injEq, LockE.free.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      intro a ha
      simp [Lbl.names, ha]
    · exact absurd (FMap.val_insert_of_ne _ hm _) hne
  | destroy ℓ R' r _ _ _ =>
    by_cases hm : m = ℓ
    · subst hm
      have h1 : (none : Option (Fml × LockE (Part 𝔸 W Fml))) = some (R, .free p) :=
        (FMap.val_erase_self _ _).symm.trans he
      simp at h1
    · exact absurd (FMap.val_erase_of_ne _ hm) hne

theorem proof_i5_tact_th {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {lab : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T g lab T' g') {m : 𝔸} (hne : T'.th.val m ≠ T.th.val m) {Q : Fml}
    {p : Part 𝔸 W Fml} (he : T'.th.val m = some (Q, .stopped p)) :
    supp (𝔸 := 𝔸) p ⊆ lab.names := by
  cases h with
  | fork a Q' _ _ =>
    by_cases hm : m = a
    · subst hm
      have h1 : (some (Q', ThrE.running) : Option (Fml × ThrE (Part 𝔸 W Fml))) =
          some (Q, .stopped p) := (FMap.val_insert_self _ _ _).symm.trans he
      simp at h1
    · exact absurd (FMap.val_insert_of_ne _ hm _) hne
  | stop a Q' pq _ _ _ =>
    by_cases hm : m = a
    · subst hm
      have h1 : (some (Q', ThrE.stopped pq) : Option (Fml × ThrE (Part 𝔸 W Fml))) =
          some (Q, .stopped p) := (FMap.val_insert_self _ _ _).symm.trans he
      simp only [Option.some.injEq, Prod.mk.injEq, ThrE.stopped.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      intro a ha
      simp [Lbl.names, ha]
    · exact absurd (FMap.val_insert_of_ne _ hm _) hne
  | join a Q' pq _ _ _ =>
    by_cases hm : m = a
    · subst hm
      have h1 : (none : Option (Fml × ThrE (Part 𝔸 W Fml))) = some (Q, .stopped p) :=
        (FMap.val_erase_self _ _).symm.trans he
      simp at h1
    · exact absurd (FMap.val_erase_of_ne _ hm) hne
  | detach a Q' e _ _ _ _ =>
    by_cases hm : m = a
    · subst hm
      have h1 : (none : Option (Fml × ThrE (Part 𝔸 W Fml))) = some (Q, .stopped p) :=
        (FMap.val_erase_self _ _).symm.trans he
      simp at h1
    · exact absurd (FMap.val_erase_of_ne _ hm) hne
  | newlock => exact absurd rfl hne
  | acquire => exact absurd rfl hne
  | release => exact absurd rfl hne
  | destroy => exact absurd rfl hne

theorem proof_i5_move_lk {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {lz : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g lz σ' g') {m : 𝔸} (hne : σ'.lk.val m ≠ σ.lk.val m) {R : Fml}
    {p : Part 𝔸 W Fml} (he : σ'.lk.val m = some (R, .free p)) : supp (𝔸 := 𝔸) p ⊆ lz.names := by
  cases h with
  | quiet _ => exact absurd rfl hne
  | cont _ _ _ => exact absurd rfl hne
  | node hact _ =>
    cases hact with
    | fork _ _ hT _ => exact proof_i5_tact_lk hT hne he
    | stop _ _ _ _ _ hT => exact proof_i5_tact_lk hT hne he
    | gone => exact absurd rfl hne
    | node _ hT => exact proof_i5_tact_lk hT hne he

theorem proof_i5_move_th {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {lz : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g lz σ' g') {m : 𝔸} (hne : σ'.th.val m ≠ σ.th.val m) {Q : Fml}
    {p : Part 𝔸 W Fml} (he : σ'.th.val m = some (Q, .stopped p)) :
    supp (𝔸 := 𝔸) p ⊆ lz.names := by
  cases h with
  | quiet _ => exact absurd rfl hne
  | cont _ _ _ => exact absurd rfl hne
  | node hact _ =>
    cases hact with
    | fork _ _ hT _ => exact proof_i5_tact_th hT hne he
    | stop _ _ _ _ _ hT => exact proof_i5_tact_th hT hne he
    | gone => exact absurd rfl hne
    | node _ hT => exact proof_i5_tact_th hT hne he

theorem proof_i5_chain {α β : Type*} {Rel : α → α → Prop} (f : α → Option β) (P : β → Prop)
    (hR : ∀ a b, Rel a b → f b ≠ f a → ∀ v, f b = some v → P v) {a b : α}
    (h : Relation.ReflTransGen Rel a b) : f b ≠ f a → ∀ v, f b = some v → P v := by
  induction h with
  | refl => exact fun hne => absurd rfl hne
  | @tail b c _ hbc ih =>
    intro hne v hv
    by_cases hcb : f c = f b
    · exact ih (hcb ▸ hne) v (hcb ▸ hv)
    · exact hR _ _ hbc hcb v hv

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
  {pre pre' : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸} {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem proof_i5_lk_supp (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (he : r.2.1.lk.val ℓ = some e) :
    ∃ s : Finset 𝔸, s ⊆ r.1 ∧ ℓ ∈ s ∧ Supports (↑s : Set 𝔸) e ∧ ∀ a ∈ s, θ a ∈ l.1 := by
  obtain ⟨s, hsub, hsupp, -, himg⟩ := hat.names
  have h1 := (Tbl.supports_iff.1 (Cfg.supports_tbl hsupp)).1
  exact ⟨s, hsub, FMap.dom_subset_of_supports h1 (FMap.mem_dom_of_eq_some he),
    FMap.supports_val h1 he, himg⟩

theorem proof_i5_th_supp (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {a : 𝔸}
    {e : Fml × ThrE (Part 𝔸 W Fml)} (he : r.2.1.th.val a = some e) :
    ∃ s : Finset 𝔸, s ⊆ r.1 ∧ a ∈ s ∧ Supports (↑s : Set 𝔸) e ∧ ∀ b ∈ s, θ b ∈ l.1 := by
  obtain ⟨s, hsub, hsupp, -, himg⟩ := hat.names
  have h1 := (Tbl.supports_iff.1 (Cfg.supports_tbl hsupp)).2
  exact ⟨s, hsub, FMap.dom_subset_of_supports h1 (FMap.mem_dom_of_eq_some he),
    FMap.supports_val h1 he, himg⟩

theorem proof_i5_lk_same (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hag : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {σ' : Cfg 𝔸 S W Fml Zr} {ℓ : 𝔸}
    {ε : Fml × LockE (Part 𝔸 W Fml)} (h1 : (θ • r.2.1).lk.val (θ' ℓ) = some ε)
    (h2 : (θ' • σ').lk.val (θ' ℓ) = some ε) : r.2.1.lk.val ℓ = σ'.lk.val ℓ := by
  rw [Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val] at h1
  obtain ⟨e₁, he₁, rfl⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨s, hsub, hℓs, hsup, himg⟩ := proof_i5_lk_supp hat he₁
  have hθ : θ' (θ⁻¹ (θ' ℓ)) = θ' ℓ := by
    rw [hag _ (hsub hℓs) (by simpa using himg _ hℓs)]
    simp
  have hℓ : θ⁻¹ (θ' ℓ) = ℓ := FinPerm.injective θ' hθ
  rw [hℓ] at he₁
  have hag' : ∀ a ∈ s, θ' a = θ a := fun a ha => hag a (hsub ha) (himg a ha)
  rw [Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply] at h2
  obtain ⟨e₂, he₂, hee⟩ := Option.map_eq_some_iff.1 h2
  have h3 : θ' • e₂ = θ' • e₁ := hee.trans (hsup.smul_eq_of_eqOn hag').symm
  rw [he₁, he₂, smul_left_cancel _ h3]

theorem proof_i5_th_same (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hag : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {σ' : Cfg 𝔸 S W Fml Zr} {ℓ : 𝔸}
    {ε : Fml × ThrE (Part 𝔸 W Fml)} (h1 : (θ • r.2.1).th.val (θ' ℓ) = some ε)
    (h2 : (θ' • σ').th.val (θ' ℓ) = some ε) : r.2.1.th.val ℓ = σ'.th.val ℓ := by
  rw [Cfg.smul_toTbl, Tbl.smul_th, FMap.smul_val] at h1
  obtain ⟨e₁, he₁, rfl⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨s, hsub, hℓs, hsup, himg⟩ := proof_i5_th_supp hat he₁
  have hθ : θ' (θ⁻¹ (θ' ℓ)) = θ' ℓ := by
    rw [hag _ (hsub hℓs) (by simpa using himg _ hℓs)]
    simp
  have hℓ : θ⁻¹ (θ' ℓ) = ℓ := FinPerm.injective θ' hθ
  rw [hℓ] at he₁
  have hag' : ∀ a ∈ s, θ' a = θ a := fun a ha => hag a (hsub ha) (himg a ha)
  rw [Cfg.smul_toTbl, Tbl.smul_th, FMap.smul_val_apply] at h2
  obtain ⟨e₂, he₂, hee⟩ := Option.map_eq_some_iff.1 h2
  have h3 : θ' • e₂ = θ' • e₁ := hee.trans (hsup.smul_eq_of_eqOn hag').symm
  rw [he₁, he₂, smul_left_cancel _ h3]

theorem proof_i5_lk_after (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {ℓ : 𝔸} {R : Fml}
    {p : Part 𝔸 W Fml} (he : r.2.1.lk.val ℓ = some (R, .free p)) :
    (∃ ℓ₀ ∈ x.pool.lk.dom, bdPerm pre ℓ₀ = θ ℓ ∧
      ∀ e₀, x.pool.lk.val ℓ₀ = some e₀ → e₀.2.isHeld = false) ∨
    l.2.1.lk.val (θ ℓ) = (θ • r.2.1).lk.val (θ ℓ) := by
  have h := hat.tbl.lk (θ ℓ)
  change (θ • r.2.1).lk.val (θ ℓ) = _ at h
  have hreal : (θ • r.2.1).lk.val (θ ℓ) = some (θ • (R, LockE.free p)) := by
    rw [Cfg.smul_toTbl, Tbl.smul_lk]
    exact FMap.smul_val_of_some θ he
  cases hc : (bdPerm pre • x.pool).lk.val (θ ℓ) with
  | none =>
    rw [hc] at h
    dsimp only at h
    by_cases hp : θ ℓ ∈ x.park.2.2.1.dom
    · simp only [hp, or_true, ite_true] at h
      rw [h] at hreal
      exact absurd hreal (by simp)
    · simp only [hp, or_false, Finset.notMem_empty, ite_false] at h
      exact Or.inr h.symm
  | some e' =>
    rw [hc] at h
    dsimp only at h
    by_cases hq : θ ℓ ∈ x.priv ∨ e'.2.isHeld = false
    · simp only [hq, ite_true] at h
      have he' : e' = θ • (R, LockE.free p) := Option.some.inj (h.symm.trans hreal)
      refine Or.inl ⟨(bdPerm pre)⁻¹ (θ ℓ), ?_, FinPerm.apply_inv_self _ _, ?_⟩
      · have hc' := hc
        rw [Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val] at hc'
        obtain ⟨e₀, he₀, -⟩ := Option.map_eq_some_iff.1 hc'
        exact FMap.mem_dom_of_eq_some he₀
      · intro e₀ he₀
        rw [Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val, he₀] at hc
        have h4 : bdPerm pre • e₀ = θ • (R, LockE.free p) := (Option.some.inj hc).trans he'
        have h5 := congrArg (fun e : Fml × LockE (Part 𝔸 W Fml) => e.2.isHeld) h4
        obtain ⟨R₀, le₀⟩ := e₀
        cases le₀ with
        | free _ => rfl
        | held => simp [LockE.isHeld] at h5
    · simp only [hq, ite_false] at h
      exact Or.inr h.symm

theorem proof_i5_th_after (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {a : 𝔸} {Q : Fml}
    {p : Part 𝔸 W Fml} (he : r.2.1.th.val a = some (Q, .stopped p)) :
    (∃ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml),
      x.pool.th.val a₀ = some (Q', ThrE.stopped p₀) ∧ bdPerm pre a₀ = θ a) ∨
    l.2.1.th.val (θ a) = (θ • r.2.1).th.val (θ a) := by
  have h := hat.tbl.th (θ a)
  change (θ • r.2.1).th.val (θ a) = _ at h
  have hreal : (θ • r.2.1).th.val (θ a) = some (θ • (Q, ThrE.stopped p)) := by
    rw [Cfg.smul_toTbl, Tbl.smul_th]
    exact FMap.smul_val_of_some θ he
  by_cases hd : θ a ∈ (bdPerm pre • x.pool).th.dom
  · simp only [hd, ite_true] at h
    have h' : (bdPerm pre • x.pool).th.val (θ a) = some (θ • (Q, ThrE.stopped p)) := by
      by_cases hq : θ a ∈ x.priv ∨ θ a ∈ l.2.1.th.dom
      · simp only [hq, ite_true] at h
        exact h.symm.trans hreal
      · simp only [hq, ite_false] at h
        rw [h] at hreal
        exact absurd hreal (by simp)
    refine Or.inl ?_
    rw [Cfg.smul_toTbl, Tbl.smul_th, FMap.smul_val] at h'
    obtain ⟨e₀, he₀, h4⟩ := Option.map_eq_some_iff.1 h'
    obtain ⟨Q₀, te₀⟩ := e₀
    cases te₀ with
    | running => simp at h4
    | stopped p₀ => exact ⟨_, Q₀, p₀, he₀, FinPerm.apply_inv_self _ _⟩
  · simp only [hd, ite_false] at h
    by_cases hp : θ a ∈ x.park.2.1.dom
    · simp only [hp, or_true, ite_true] at h
      rw [h] at hreal
      exact absurd hreal (by simp)
    · simp only [hp, or_false, Finset.notMem_empty, ite_false] at h
      exact Or.inr h.symm

theorem proof_i5_lk_before (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {m : 𝔸}
    (hnp : m ∉ x.priv) {R : Fml} {p : Part 𝔸 W Fml}
    (hl : l.2.1.lk.val m = some (R, .free p)) :
    (θ • r.2.1).lk.val m = l.2.1.lk.val m ∧
      ∀ (ℓ₀ : 𝔸) (R₀ : Fml) (p₀ : Part 𝔸 W Fml), x.pool.lk.val ℓ₀ = some (R₀, .free p₀) →
        bdPerm pre ℓ₀ ≠ m := by
  have hown : ∀ (ℓ₀ : 𝔸) (R₀ : Fml) (p₀ : Part 𝔸 W Fml),
      x.pool.lk.val ℓ₀ = some (R₀, .free p₀) → bdPerm pre ℓ₀ ≠ m := by
    intro ℓ₀ R₀ p₀ h₀ heq
    rw [kst_own_lk_fix hat h₀] at heq
    subst heq
    rw [kst_cp_lk hat h₀ hnp] at hl
    simp at hl
  refine ⟨?_, hown⟩
  have h := hat.tbl.lk m
  change (θ • r.2.1).lk.val m = _ at h
  rw [h]
  cases hc : (bdPerm pre • x.pool).lk.val m with
  | none =>
    dsimp only
    by_cases hp : m ∈ x.park.2.2.1.dom
    · obtain ⟨R', hR'⟩ := kst_park_lk hat hp
      rw [hR'] at hl
      simp at hl
    · simp [hp]
  | some e' =>
    dsimp only
    by_cases hq : m ∈ x.priv ∨ e'.2.isHeld = false
    · exfalso
      rcases hq with hq | hq
      · exact hnp hq
      · rw [Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val] at hc
        obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.1 hc
        obtain ⟨R₀, le₀⟩ := e₀
        cases le₀ with
        | free p₀ => exact hown _ R₀ p₀ he₀ (FinPerm.apply_inv_self _ _)
        | held => simp [LockE.isHeld] at hq
    · simp [hq]

theorem proof_i5_th_before (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {m : 𝔸}
    (hnp : m ∉ x.priv) {Q : Fml} {p : Part 𝔸 W Fml}
    (hl : l.2.1.th.val m = some (Q, .stopped p)) :
    (θ • r.2.1).th.val m = l.2.1.th.val m ∧
      ∀ (a₀ : 𝔸) (Q₀ : Fml) (p₀ : Part 𝔸 W Fml), x.pool.th.val a₀ = some (Q₀, .stopped p₀) →
        bdPerm pre a₀ ≠ m := by
  have hown : ∀ (a₀ : 𝔸), a₀ ∈ x.pool.th.dom → bdPerm pre a₀ ≠ m := by
    intro a₀ h₀ heq
    have hpv := hat.thPriv h₀
    rw [mh_priv_fix hat hpv] at heq
    exact hnp (heq ▸ hpv)
  refine ⟨?_, fun a₀ Q₀ p₀ h₀ => hown a₀ (FMap.mem_dom_of_eq_some h₀)⟩
  have h := hat.tbl.th m
  change (θ • r.2.1).th.val m = _ at h
  rw [h]
  by_cases hd : m ∈ (bdPerm pre • x.pool).th.dom
  · exfalso
    obtain ⟨m₀, rfl⟩ : ∃ m₀, bdPerm pre m₀ = m := ⟨(bdPerm pre)⁻¹ m, FinPerm.apply_inv_self _ _⟩
    rw [Cfg.smul_toTbl, Tbl.smul_th] at hd
    exact hown m₀ (FMap.mem_smul_dom.1 hd) rfl
  · simp only [hd, ite_false]
    by_cases hp : m ∈ x.park.2.1.dom
    · obtain ⟨Q', hQ'⟩ := kst_park_th hat hp
      rw [hQ'] at hl
      simp at hl
    · simp [hp]

theorem proof_i5_free_mono {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Zr : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸}
    {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    (h : (Env.goOn M sem E F d).move q B N lb acc q') : q'.2.2.free ⊆ q.2.2.free := by
  rcases h with ⟨hrs, -⟩ | ⟨l₀, -, hbs⟩
  · cases hrs with
    | thr _ hbt => cases hbt; exact subset_rfl
    | resume _ _ _ => exact subset_rfl
  · have key : ∀ {o o' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y}
        {acc : Bool}, (Env.liberal M sem E F).move o B N l acc o' → o'.free ⊆ o.free := by
      intro o o' B N l acc hm
      rcases hm with ⟨hlb, -⟩ | ⟨-, hfree, -⟩
      · cases hlb with
        | out _ _ _ _ => exact Finset.sdiff_subset
        | own _ _ _ _ => exact Finset.sdiff_subset
      · exact hfree.subset
    cases hbs with
    | env hm _ _ _ => exact key hm
    | take hm _ _ _ _ => exact key hm

theorem proof_i5_free_of {D D' : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr}
    {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre' gh' x' (D', σr', q') l')
    (hmv : (Env.goOn M sem E F d).move q B N lb acc q') {n : 𝔸}
    (hn : θ' n ∈ x'.env.free) (hθ : θ' n = θ n) : θ n ∈ x.env.free := by
  have h1 : x'.env.free = q'.2.2.free.map θ'.toEmbedding := by rw [hat'.env]; rfl
  have h2 : x.env.free = q.2.2.free.map θ.toEmbedding := by rw [hat.env]; rfl
  rw [h1] at hn
  rw [h2]
  obtain ⟨b, hb, hbn⟩ := Finset.mem_map.1 hn
  have hbn' : b = n := FinPerm.injective θ' hbn
  subst hbn'
  exact Finset.mem_map.2 ⟨b, proof_i5_free_mono hmv hb, rfl⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

theorem proof_i5_st_side_lk {s : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (hs : OLSt own s O O') {ℓ : 𝔸}
    (hne : O.r.2.1.lk.val ℓ ≠ O'.r.2.1.lk.val ℓ) {e : Fml × LockE (Part 𝔸 W Fml)}
    (he : O'.r.2.1.lk.val ℓ = some e) : (SSA.V76b54c82.SC.Pool.OLRd.SideLk O') ℓ := by
  have hat := hs.fwd.toFwdAtW
  have hat' := hs.fwd'.toFwdAtW
  rw [hs.x, hs.pre] at hat'
  have hreal : (O'.θ • O'.r.2.1).lk.val (O'.θ ℓ) = some (O'.θ • e) := by
    rw [Cfg.smul_toTbl, Tbl.smul_lk]
    exact FMap.smul_val_of_some _ he
  have key : (O.θ • O.r.2.1).lk.val (O'.θ ℓ) ≠ (O'.θ • O'.r.2.1).lk.val (O'.θ ℓ) := fun h =>
    hne (proof_i5_lk_same hat hs.θ (h.trans hreal) hreal)
  have h1 := hat.tbl.lk (O'.θ ℓ)
  have h1' := hat'.tbl.lk (O'.θ ℓ)
  change (O.θ • O.r.2.1).lk.val (O'.θ ℓ) = _ at h1
  change (O'.θ • O'.r.2.1).lk.val (O'.θ ℓ) = _ at h1'
  cases hc : (bdPerm O.pre • O.x.pool).lk.val (O'.θ ℓ) with
  | none =>
    rw [hc] at h1 h1'
    dsimp only at h1 h1'
    by_cases hp : O'.θ ℓ ∈ O.x.park.2.2.1.dom
    · simp only [hp, or_true, ite_true] at h1'
      rw [h1'] at hreal
      exact absurd hreal (by simp)
    · simp only [hp, or_false, Finset.notMem_empty, ite_false] at h1 h1'
      exact ⟨(hs.lz.2.1 _).2 (Or.inr fun heq => key (by rw [h1, h1', heq])), h1'.symm⟩
  | some e' =>
    rw [hc] at h1 h1'
    dsimp only at h1 h1'
    by_cases hq : O'.θ ℓ ∈ O.x.priv ∨ e'.2.isHeld = false
    · simp only [hq, ite_true] at h1 h1'
      exact absurd (h1.trans h1'.symm) key
    · simp only [hq, ite_false] at h1 h1'
      exact ⟨(hs.lz.2.1 _).2 (Or.inr fun heq => key (by rw [h1, h1', heq])), h1'.symm⟩

theorem proof_i5_st_side_th {s : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (hs : OLSt own s O O') {a : 𝔸}
    (hne : O.r.2.1.th.val a ≠ O'.r.2.1.th.val a) {e : Fml × ThrE (Part 𝔸 W Fml)}
    (he : O'.r.2.1.th.val a = some e) : (SSA.V76b54c82.SC.Pool.OLRd.SideTh O') a := by
  have hat := hs.fwd.toFwdAtW
  have hat' := hs.fwd'.toFwdAtW
  rw [hs.x, hs.pre] at hat'
  have hreal : (O'.θ • O'.r.2.1).th.val (O'.θ a) = some (O'.θ • e) := by
    rw [Cfg.smul_toTbl, Tbl.smul_th]
    exact FMap.smul_val_of_some _ he
  have key : (O.θ • O.r.2.1).th.val (O'.θ a) ≠ (O'.θ • O'.r.2.1).th.val (O'.θ a) := fun h =>
    hne (proof_i5_th_same hat hs.θ (h.trans hreal) hreal)
  have h1 := hat.tbl.th (O'.θ a)
  have h1' := hat'.tbl.th (O'.θ a)
  change (O.θ • O.r.2.1).th.val (O'.θ a) = _ at h1
  change (O'.θ • O'.r.2.1).th.val (O'.θ a) = _ at h1'
  by_cases hd : O'.θ a ∈ (bdPerm O.pre • O.x.pool).th.dom
  · exfalso
    have hpv : O'.θ a ∈ O.x.priv := by
      obtain ⟨m₀, hm₀⟩ : ∃ m₀, bdPerm O.pre m₀ = O'.θ a :=
        ⟨(bdPerm O.pre)⁻¹ (O'.θ a), FinPerm.apply_inv_self _ _⟩
      have hd' := hd
      rw [← hm₀, Cfg.smul_toTbl, Tbl.smul_th] at hd'
      have hp := hat.thPriv (FMap.mem_smul_dom.1 hd')
      rw [← hm₀, mh_priv_fix hat hp]
      exact hp
    simp only [hd, hpv, true_or, ite_true] at h1 h1'
    exact key (h1.trans h1'.symm)
  · simp only [hd, ite_false] at h1 h1'
    by_cases hp : O'.θ a ∈ O.x.park.2.1.dom
    · simp only [hp, or_true, ite_true] at h1'
      rw [h1'] at hreal
      exact absurd hreal (by simp)
    · simp only [hp, or_false, Finset.notMem_empty, ite_false] at h1 h1'
      exact ⟨(hs.lz.2.2 _).2 (Or.inr fun heq => key (by rw [h1, h1', heq])), h1'.symm⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_i5_keep_lk (hK : OLKeepMvOk sem M E own G F Jr c τ) {t : 𝔸}
    {O O' : OLRd M sem E G F c τ Jr} (hlink : I5Link own t O O') {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (he : O.r.2.1.lk.val ℓ = some e)
    (he' : O'.r.2.1.lk.val ℓ = some e) (hside : (SSA.V76b54c82.SC.Pool.OLRd.SideLk O) ℓ) : (SSA.V76b54c82.SC.Pool.OLRd.SideLk O') ℓ := by
  rcases hlink with rfl | ⟨s, hs⟩ | ⟨K, hm⟩ | ⟨O₁, hs, hT1, -, hm⟩
  · exact hside
  · exact (olKeepStOk s O O' hs).1 ℓ ⟨e, he⟩ hside
  · exact ((hK K O O' hm).1 ℓ e he he' hside).1
  · have he1 : O₁.r.2.1.lk.val ℓ = some e := by
      rw [show O₁.r.2.1.lk = O.r.2.1.lk from congrArg Tbl.lk hT1]
      exact he
    exact ((hK _ O₁ O' hm).1 ℓ e he1 he' ((olKeepStOk t O O₁ hs).1 ℓ ⟨e, he⟩ hside)).1

theorem proof_i5_keep_th (hK : OLKeepMvOk sem M E own G F Jr c τ) {t : 𝔸}
    {O O' : OLRd M sem E G F c τ Jr} (hlink : I5Link own t O O') {a : 𝔸}
    {e : Fml × ThrE (Part 𝔸 W Fml)} (he : O.r.2.1.th.val a = some e)
    (he' : O'.r.2.1.th.val a = some e) (hside : (SSA.V76b54c82.SC.Pool.OLRd.SideTh O) a) : (SSA.V76b54c82.SC.Pool.OLRd.SideTh O') a := by
  rcases hlink with rfl | ⟨s, hs⟩ | ⟨K, hm⟩ | ⟨O₁, hs, hT1, -, hm⟩
  · exact hside
  · exact (olKeepStOk s O O' hs).2 a ⟨e, he⟩ hside
  · exact ((hK K O O' hm).2 a e he he' hside).1
  · have he1 : O₁.r.2.1.th.val a = some e := by
      rw [show O₁.r.2.1.th = O.r.2.1.th from congrArg Tbl.th hT1]
      exact he
    exact ((hK _ O₁ O' hm).2 a e he1 he' ((olKeepStOk t O O₁ hs).2 a ⟨e, he⟩ hside)).1

theorem proof_i5_head_get {α : Type*} {L : List α} (h : 0 < L.length) : L[0] ∈ L.head? := by
  cases L with
  | nil => simp at h
  | cons a L => rfl

theorem proof_i5_heads {kd : S4K 𝔸} {t : 𝔸} {ot : Option Fml}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {θ' : FinPerm 𝔸} {pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸}
    {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (ctx : S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre'
      gh' x' r' l') :
    ∃ p p' : RdL M sem E G F c τ Jr, p ∈ Ls.head? ∧ p' ∈ Ls'.head? ∧ I5Link own t p.2 p'.2 ∧
      (kd = .ret → p' = p) ∧ ∀ s, kd = .thr s 0 → OLSt own s p.2 p'.2 := by
  have hel := ctx.el
  obtain ⟨p₀, hp₀, -⟩ := ctx.inv.head
  cases kd with
  | ret =>
    obtain ⟨-, rfl⟩ := hel
    exact ⟨p₀, p₀, hp₀, hp₀, Or.inl rfl, fun _ => rfl, (fun s h => by cases h)⟩
  | thr s n =>
    obtain ⟨hn, -, hlen, -, hall⟩ := hel
    have h0 : 0 < Ls.length := Nat.lt_of_le_of_lt (Nat.zero_le n) hn
    have h0' : 0 < Ls'.length := hlen ▸ h0
    obtain ⟨-, hR, hS, -⟩ := hall 0 h0 h0'
    have hst : n = 0 → OLSt own s Ls[0].2 Ls'[0].2 := fun hn0 => hS hn0.symm
    refine ⟨Ls[0], Ls'[0], proof_i5_head_get h0, proof_i5_head_get h0', ?_, (fun h => by cases h), ?_⟩
    · rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · exact Or.inr (Or.inl ⟨s, hst hn0⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨_, hR hn0⟩))
    · intro s' h
      cases h
      exact hst rfl
  | env =>
    obtain ⟨-, hlen, hall⟩ := hel
    have h0 : 0 < Ls.length := by
      cases Ls with
      | nil => simp at hp₀
      | cons _ _ => simp
    have h0' : 0 < Ls'.length := hlen ▸ h0
    obtain ⟨-, hE⟩ := hall 0 h0 h0'
    exact ⟨Ls[0], Ls'[0], proof_i5_head_get h0, proof_i5_head_get h0', Or.inr (Or.inr (Or.inl ⟨_, hE⟩)),
      (fun h => by cases h), (fun s h => by cases h)⟩
  | cont =>
    obtain ⟨-, p, p', rfl, -, hct, hLs'⟩ := hel
    have hp' : p' ∈ Ls'.head? := by
      rcases hLs' with rfl | ⟨pn, rfl, -⟩ <;> rfl
    exact ⟨p, p', rfl, hp', Or.inr (Or.inr (Or.inr hct)), (fun h => by cases h),
      (fun s h => by cases h)⟩
  | begin =>
    obtain ⟨-, L₀, p, p', hne, rfl, -, -, hLs'⟩ := hel
    obtain ⟨q, L₁, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hq' : q ∈ Ls'.head? := by
      rcases hLs' with rfl | ⟨pn, rfl, -⟩ <;> rfl
    exact ⟨q, q, rfl, hq', Or.inl rfl, (fun h => by cases h), (fun s h => by cases h)⟩

theorem proof_i5_lk_part (hK : OLKeepMvOk sem M E own G F Jr c τ) {kd : S4K 𝔸} {t : 𝔸} {ot : Option Fml}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {θ' : FinPerm 𝔸} {pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸}
    {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (ctx : S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre'
      gh' x' r' l') :
    ∀ (ℓ n : 𝔸), ∀ e, r'.2.1.lk.val ℓ = some e →
      n ∈ supp (𝔸 := 𝔸) e.2.part → θ' n ∈ x'.env.free →
      (∃ p ∈ Ls'.head?, (SSA.V76b54c82.SC.Pool.OLRd.SideLk p.2) ℓ) ∨
      ∃ ℓ₀ ∈ x'.pool.lk.dom, bdPerm pre' ℓ₀ = θ' ℓ ∧
        ∀ e₀, x'.pool.lk.val ℓ₀ = some e₀ → e₀.2.isHeld = false := by
  intro ℓ n e he hn hfree
  obtain ⟨R, le⟩ := e
  cases le with
  | held => simp [LockE.part, supp_emp] at hn
  | free p₁ =>
  change n ∈ supp (𝔸 := 𝔸) p₁ at hn
  obtain ⟨p, p', hp, hp', hlink, hret, hthr0⟩ := proof_i5_heads ctx
  have hT : p.2.r.2.1.lk = r.2.1.lk := congrArg Tbl.lk
    (s4TblOk sem M E own G F Jr J sd c τ t ot u Ls r ctx.inv.toS4Fr p (List.mem_of_mem_head? hp))
  have hT' : p'.2.r.2.1.lk = r'.2.1.lk := congrArg Tbl.lk
    (s4TblOk sem M E own G F Jr J sd c τ t ot u' Ls' r' ctx.fr' p' (List.mem_of_mem_head? hp'))
  have hfin : r.2.1.lk.val ℓ = some (R, .free p₁) → θ n ∈ x.env.free →
      ((∃ ℓ₀ ∈ x.pool.lk.dom, bdPerm pre ℓ₀ = θ ℓ ∧
          ∀ e₀, x.pool.lk.val ℓ₀ = some e₀ → e₀.2.isHeld = false) →
        ∃ ℓ₀ ∈ x'.pool.lk.dom, bdPerm pre' ℓ₀ = θ' ℓ ∧
          ∀ e₀, x'.pool.lk.val ℓ₀ = some e₀ → e₀.2.isHeld = false) →
      (∃ p ∈ Ls'.head?, (SSA.V76b54c82.SC.Pool.OLRd.SideLk p.2) ℓ) ∨
      ∃ ℓ₀ ∈ x'.pool.lk.dom, bdPerm pre' ℓ₀ = θ' ℓ ∧
        ∀ e₀, x'.pool.lk.val ℓ₀ = some e₀ → e₀.2.isHeld = false := by
    intro hb hfθ hown
    rcases ctx.inv.i5.1 ℓ n _ hb hn hfθ with ⟨p₀, hp₀, hside⟩ | h2
    · have hpp : p₀ = p := Option.mem_unique hp₀ hp
      subst hpp
      refine Or.inl ⟨p', hp', proof_i5_keep_lk hK hlink (e := (R, .free p₁)) ?_ ?_ hside⟩
      · rw [hT]; exact hb
      · rw [hT']; exact he
    · exact Or.inr (hown h2)
  rcases ctx.st with ⟨-, hθ, hpre, hx, hr, -⟩ | ⟨hkd, -, -, -, hpre, hx, hag⟩ |
      ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, hr', -, hmv, -, -, -, -, -, hfirst, hch, hag,
        hrec⟩
  · subst hθ hpre hx hr
    exact hfin he hfree id
  · subst hpre hx
    have hat := ctx.fwd.toFwdAtW
    by_cases hb : r.2.1.lk.val ℓ = some (R, .free p₁)
    · obtain ⟨s, hsub, hℓs, hsup, himg⟩ := proof_i5_lk_supp hat hb
      have hag' : ∀ a ∈ s, θ' a = θ a := fun a ha => hag a (hsub ha) (himg a ha)
      have hns : n ∈ s :=
        LockE.supp_of_free (fun π hπ => congrArg Prod.snd (hsup π hπ)) hn
      refine hfin hb (by rw [← hag' n hns]; exact hfree) fun ⟨ℓ₀, h1, h2, h3⟩ =>
        ⟨ℓ₀, h1, h2.trans (hag' ℓ hℓs).symm, h3⟩
    · rcases hkd with rfl | ⟨s, rfl⟩
      · exfalso
        have hpp := hret rfl
        subst hpp
        apply hb
        rw [← hT, hT']
        exact he
      · have hs := hthr0 s rfl
        refine Or.inl ⟨p', hp', proof_i5_st_side_lk hs (e := (R, .free p₁)) ?_ ?_⟩
        · rw [hT, hT']
          exact fun h => hb (h.trans he)
        · rw [hT']
          exact he
  · subst hr hr'
    have hat := ctx.fwd.toFwdAtW
    have hat' := ctx.fwd'.toFwdAtW
    rcases proof_i5_lk_after hat' he with h2 | hl'
    · exact Or.inr h2
    have hreal' : (θ' • σr').lk.val (θ' ℓ) = some (θ' • (R, LockE.free p₁)) := by
      rw [Cfg.smul_toTbl, Tbl.smul_lk]
      exact FMap.smul_val_of_some θ' he
    have hlazy : l'.2.1.lk.val (θ' ℓ) = some (θ' • R, .free (θ' • p₁)) := hl'.trans hreal'
    have hch' : Relation.ReflTransGen
        (fun a b => LzStepTo M sem E G Rs F (θ' • σr').toTbl x'.env.free x'.seen a b) l l' :=
      Relation.ReflTransGen.head hfirst (Relation.ReflTransGen.mono (fun a b h => h.2) _ _ hch)
    have hlw := proof_i5_chain
      (fun a : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q =>
        a.2.1.lk.val (θ' ℓ))
      (fun v => ∀ R p, v = (R, LockE.free p) → Disjoint (supp (𝔸 := 𝔸) p) x'.env.free)
      (fun a b hab hne v hv R p hvp => by
        obtain ⟨⟨lz, hmove, -, hdisj⟩, -, -⟩ := hab
        subst hvp
        exact Finset.disjoint_of_subset_left (proof_i5_move_lk hmove hne hv) hdisj) hch'
    have hunch : l.2.1.lk.val (θ' ℓ) = l'.2.1.lk.val (θ' ℓ) := by
      by_contra hne
      have hd := hlw (Ne.symm hne) _ hlazy _ _ rfl
      exact Finset.disjoint_left.1 hd (Nom.mem_supp_smul.2 (by simpa using hn)) hfree
    have hnp : θ' ℓ ∉ x.priv := fun hmp =>
      fwdW_priv_lk hat' (FMap.mem_dom_of_eq_some hlazy) (hrec.priv hmp)
    obtain ⟨hbr, hnoown⟩ := proof_i5_lk_before hat hnp (hunch.trans hlazy)
    have hb : σr.lk.val ℓ = σr'.lk.val ℓ :=
      proof_i5_lk_same hat hag (hbr.trans (hunch.trans (hl'.trans hreal'))) hreal'
    have hb' : σr.lk.val ℓ = some (R, .free p₁) := hb.trans he
    obtain ⟨s, hsub, hℓs, hsup, himg⟩ := proof_i5_lk_supp hat hb'
    have hag' : ∀ a ∈ s, θ' a = θ a := fun a ha => hag a (hsub ha) (himg a ha)
    have hns : n ∈ s := LockE.supp_of_free (fun π hπ => congrArg Prod.snd (hsup π hπ)) hn
    have hfθ := proof_i5_free_of hat hat' hmv hfree (hag' n hns)
    refine hfin hb' hfθ fun ⟨ℓ₀, hd, heq, hfr⟩ => ?_
    exfalso
    obtain ⟨e₀, he₀⟩ := FMap.mem_dom_iff.1 hd
    obtain ⟨R₀, le₀⟩ := e₀
    cases le₀ with
    | held => exact absurd (hfr _ he₀) (by simp [LockE.isHeld])
    | free p₀ => exact hnoown ℓ₀ R₀ p₀ he₀ (heq.trans (hag' ℓ hℓs).symm)

theorem proof_i5_th_part (hK : OLKeepMvOk sem M E own G F Jr c τ) {kd : S4K 𝔸} {t : 𝔸} {ot : Option Fml}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {θ' : FinPerm 𝔸} {pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸}
    {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (ctx : S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre'
      gh' x' r' l') :
    ∀ (a n : 𝔸), ∀ e, r'.2.1.th.val a = some e →
      n ∈ supp (𝔸 := 𝔸) e.2.part → θ' n ∈ x'.env.free →
      (∃ p ∈ Ls'.head?, (SSA.V76b54c82.SC.Pool.OLRd.SideTh p.2) a) ∨
      ∃ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml),
        x'.pool.th.val a₀ = some (Q', ThrE.stopped p₀) ∧ bdPerm pre' a₀ = θ' a := by
  intro a n e he hn hfree
  obtain ⟨Q, te⟩ := e
  cases te with
  | running => simp [ThrE.part, supp_emp] at hn
  | stopped p₁ =>
  change n ∈ supp (𝔸 := 𝔸) p₁ at hn
  obtain ⟨p, p', hp, hp', hlink, hret, hthr0⟩ := proof_i5_heads ctx
  have hT : p.2.r.2.1.th = r.2.1.th := congrArg Tbl.th
    (s4TblOk sem M E own G F Jr J sd c τ t ot u Ls r ctx.inv.toS4Fr p (List.mem_of_mem_head? hp))
  have hT' : p'.2.r.2.1.th = r'.2.1.th := congrArg Tbl.th
    (s4TblOk sem M E own G F Jr J sd c τ t ot u' Ls' r' ctx.fr' p' (List.mem_of_mem_head? hp'))
  have hfin : r.2.1.th.val a = some (Q, .stopped p₁) → θ n ∈ x.env.free →
      ((∃ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml),
          x.pool.th.val a₀ = some (Q', ThrE.stopped p₀) ∧ bdPerm pre a₀ = θ a) →
        ∃ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml),
          x'.pool.th.val a₀ = some (Q', ThrE.stopped p₀) ∧ bdPerm pre' a₀ = θ' a) →
      (∃ p ∈ Ls'.head?, (SSA.V76b54c82.SC.Pool.OLRd.SideTh p.2) a) ∨
      ∃ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml),
        x'.pool.th.val a₀ = some (Q', ThrE.stopped p₀) ∧ bdPerm pre' a₀ = θ' a := by
    intro hb hfθ hown
    rcases ctx.inv.i5.2 a n _ hb hn hfθ with ⟨p₀, hp₀, hside⟩ | h2
    · have hpp : p₀ = p := Option.mem_unique hp₀ hp
      subst hpp
      refine Or.inl ⟨p', hp', proof_i5_keep_th hK hlink (e := (Q, .stopped p₁)) ?_ ?_ hside⟩
      · rw [hT]; exact hb
      · rw [hT']; exact he
    · exact Or.inr (hown h2)
  rcases ctx.st with ⟨-, hθ, hpre, hx, hr, -⟩ | ⟨hkd, -, -, -, hpre, hx, hag⟩ |
      ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, hr', -, hmv, -, -, -, -, -, hfirst, hch, hag,
        hrec⟩
  · subst hθ hpre hx hr
    exact hfin he hfree id
  · subst hpre hx
    have hat := ctx.fwd.toFwdAtW
    by_cases hb : r.2.1.th.val a = some (Q, .stopped p₁)
    · obtain ⟨s, hsub, has, hsup, himg⟩ := proof_i5_th_supp hat hb
      have hag' : ∀ b ∈ s, θ' b = θ b := fun b hb' => hag b (hsub hb') (himg b hb')
      have hns : n ∈ s :=
        ThrE.supp_of_stopped (fun π hπ => congrArg Prod.snd (hsup π hπ)) hn
      refine hfin hb (by rw [← hag' n hns]; exact hfree) fun ⟨a₀, Q', p₀, h1, h2⟩ =>
        ⟨a₀, Q', p₀, h1, h2.trans (hag' a has).symm⟩
    · rcases hkd with rfl | ⟨s, rfl⟩
      · exfalso
        have hpp := hret rfl
        subst hpp
        apply hb
        rw [← hT, hT']
        exact he
      · have hs := hthr0 s rfl
        refine Or.inl ⟨p', hp', proof_i5_st_side_th hs (e := (Q, .stopped p₁)) ?_ ?_⟩
        · rw [hT, hT']
          exact fun h => hb (h.trans he)
        · rw [hT']
          exact he
  · subst hr hr'
    have hat := ctx.fwd.toFwdAtW
    have hat' := ctx.fwd'.toFwdAtW
    rcases proof_i5_th_after hat' he with h2 | hl'
    · exact Or.inr h2
    have hreal' : (θ' • σr').th.val (θ' a) = some (θ' • (Q, ThrE.stopped p₁)) := by
      rw [Cfg.smul_toTbl, Tbl.smul_th]
      exact FMap.smul_val_of_some θ' he
    have hlazy : l'.2.1.th.val (θ' a) = some (θ' • Q, .stopped (θ' • p₁)) := hl'.trans hreal'
    have hch' : Relation.ReflTransGen
        (fun a b => LzStepTo M sem E G Rs F (θ' • σr').toTbl x'.env.free x'.seen a b) l l' :=
      Relation.ReflTransGen.head hfirst (Relation.ReflTransGen.mono (fun a b h => h.2) _ _ hch)
    have hlw := proof_i5_chain
      (fun b : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q =>
        b.2.1.th.val (θ' a))
      (fun v => ∀ Q p, v = (Q, ThrE.stopped p) → Disjoint (supp (𝔸 := 𝔸) p) x'.env.free)
      (fun a b hab hne v hv Q p hvp => by
        obtain ⟨⟨lz, hmove, -, hdisj⟩, -, -⟩ := hab
        subst hvp
        exact Finset.disjoint_of_subset_left (proof_i5_move_th hmove hne hv) hdisj) hch'
    have hunch : l.2.1.th.val (θ' a) = l'.2.1.th.val (θ' a) := by
      by_contra hne
      have hd := hlw (Ne.symm hne) _ hlazy _ _ rfl
      exact Finset.disjoint_left.1 hd (Nom.mem_supp_smul.2 (by simpa using hn)) hfree
    have hnp : θ' a ∉ x.priv := fun hmp =>
      fwdW_priv_th hat' (FMap.mem_dom_of_eq_some hlazy) (hrec.priv hmp)
    obtain ⟨hbr, hnoown⟩ := proof_i5_th_before hat hnp (hunch.trans hlazy)
    have hb : σr.th.val a = σr'.th.val a :=
      proof_i5_th_same hat hag (hbr.trans (hunch.trans (hl'.trans hreal'))) hreal'
    have hb' : σr.th.val a = some (Q, .stopped p₁) := hb.trans he
    obtain ⟨s, hsub, has, hsup, himg⟩ := proof_i5_th_supp hat hb'
    have hag' : ∀ b ∈ s, θ' b = θ b := fun b hb'' => hag b (hsub hb'') (himg b hb'')
    have hns : n ∈ s := ThrE.supp_of_stopped (fun π hπ => congrArg Prod.snd (hsup π hπ)) hn
    have hfθ := proof_i5_free_of hat hat' hmv hfree (hag' n hns)
    refine hfin hb' hfθ fun ⟨a₀, Q', p₀, h₀, heq⟩ => ?_
    exact absurd (heq.trans (hag' a has).symm) (hnoown a₀ Q' p₀ h₀)

theorem proof_s4DkI5Ok (hK : OLKeepMvOk sem M E own G F Jr c τ) :
    S4DkI5Ok M sem E own G Rs F Jr J J' sd c c' τ := by
  intro kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' ctx
  exact ⟨proof_i5_lk_part hK ctx, proof_i5_th_part hK ctx⟩

end

end SSA.V7f394f5c.SC.Pool
