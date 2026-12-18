module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KContGive.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KNoStop.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KSideGive.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KSideTok
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open _root_.SSA.V15c66f83.SC.Pool (bigJoin_cfg0_eq)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start bdPerm tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (Proph.fix_smul cells_at tkn_subset_of_supports)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V6807f849.SC.Pool (held_sub)
open _root_.SSA.V76b54c82.SC.Pool (mh_eact_join mh_move_cases)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LibSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf LzSt.shown_cell_val LzSt.shown_hdl)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_fst_sub_mono {a b e c d f : Part 𝔸 W Fml} (he : Join a b e) (hf : Join c d f)
    (hac : Sub a c) (hbd : Sub b d) : Sub e f := by
  obtain ⟨r, hr⟩ := hac
  obtain ⟨s, hs⟩ := hbd
  obtain ⟨ad, had, hrad⟩ := join_assoc hr hf
  obtain ⟨ba, hba, hsba⟩ := join_assoc hs (join_comm had)
  obtain rfl : ba = e := join_func hba (join_comm he)
  obtain ⟨er, her, hser⟩ := join_assoc hsba (join_comm hrad)
  obtain ⟨rs, hrs, hers⟩ := join_assoc her (join_comm hser)
  exact ⟨rs, join_comm hers⟩

theorem proof_fst_sub_cell {a c : Part 𝔸 W Fml} (h : Sub a c) {k : 𝔸} (hk : k ∈ a.2.2.1.dom) :
    k ∈ c.2.2.1.dom := by
  obtain ⟨r, hr⟩ := h
  rw [FMap.join_dom (part_join_iff.1 hr).2.2.1]
  exact Finset.mem_union_right _ hk

theorem proof_fst_sub_hdl {a c : Part 𝔸 W Fml} (h : Sub a c) {k : 𝔸} (hk : k ∈ a.2.1.dom) :
    k ∈ c.2.1.dom := by
  obtain ⟨r, hr⟩ := h
  rw [FMap.join_dom (part_join_iff.1 hr).2.1]
  exact Finset.mem_union_right _ hk

theorem proof_fst_sub_full {a c : Part 𝔸 W Fml} (h : Sub a c) {k : 𝔸} {cl : LCell Fml}
    (hk : a.2.2.1.val k = some cl) (hq : cl.q = 1) : c.2.2.1.val k = some cl := by
  obtain ⟨r, hr⟩ := h
  have h1 := cells_at hr k
  rw [hk] at h1
  cases hrk : r.2.2.1.val k with
  | none => rw [hrk] at h1; exact h1
  | some x =>
    rw [hrk] at h1
    obtain ⟨cz, hc, -⟩ := OJoin.some_some_iff.1 h1
    obtain ⟨-, -, h3, -, -⟩ := LCell.cjoin_iff.1 hc
    have := x.pos
    have := cz.le
    rw [hq] at h3
    linarith

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
  {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem proof_fwdW_pre_nil (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {g : Part 𝔸 W Fml}
    {sn : Finset 𝔸} (hx : x = LzSt.start S Y g x.env sn) : pre = [] := by
  cases pre with
  | nil => rfl
  | cons b pre =>
    have h := hat.proph.wait b (List.mem_cons_self ..)
    rw [hx] at h
    simp [LzSt.start] at h

theorem proof_fwdW_lib (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    θ • (Env.liberal M sem E F).part r.2.2.2.2 = (Env.liberal M sem E F).part x.env := by
  rw [hat.env]
  exact (lib_part_smul (M := M) (sem := sem) (F := F) θ _).symm

theorem proof_fwdW_prod_sub (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    Sub ((bdPerm pre)⁻¹ • θ • r.2.2.2.1) x.prod := by
  rcases hat.phase with ⟨-, g, sn, hx, hg, -⟩ | ⟨-, -, hB⟩
  · obtain rfl := proof_fwdW_pre_nil hat hx
    have hrr := hat.rest_cfg0 hx
    have h := hat.prodR
    rw [hrr] at h
    have hGr := bigJoin_cfg0_eq h
    have hpx : x.prod = g := by rw [hx]; rfl
    have h1 : bdPerm ([] : List (𝔸 × 𝔸)) = 1 := rfl
    rw [h1, inv_one, one_smul, hGr, proof_fwdW_lib hat, ← hg, ← hpx]
    exact ⟨emp, join_comm (join_emp _)⟩
  · set ρ := bdPerm pre with hρ
    set gL := (Env.liberal M sem E F).part x.env with hgL
    set rr := r.2.2.1 with hrr

    have hfixL : ρ⁻¹ • gL = gL := by
      obtain ⟨s, -, hs, hss, hsw⟩ := hB.libFix
      have hfe : ρ • (LibSt.noFree x.env) = (LibSt.noFree x.env) := Proph.fix_smul hat.proph hs hss hsw
      have e1 : gL = (Env.liberal M sem E F).part (LibSt.noFree x.env) := rfl
      have e2 : ρ • gL = gL := by
        rw [e1]
        erw [← lib_part_smul (M := M) (sem := sem) (F := F) ρ (LibSt.noFree x.env)]
        rw [hfe]
      conv_lhs => rw [← e2]
      exact inv_smul_smul ρ gL

    set σ' : Cfg 𝔸 S W Fml Y := (ρ⁻¹ * θ) • rr with hσ'
    have hσ'e : σ' = ρ⁻¹ • (θ • rr) := mul_smul _ _ _
    have hP := hat.rest
    have hpool : σ'.pool = x.pool.pool := by
      rw [hσ'e, Cfg.smul_pool, hP.pool, Cfg.smul_pool, inv_smul_smul]
    have htok : σ'.tok = x.pool.tok := by
      rw [hσ'e, Cfg.smul_tok, hP.tok, Cfg.smul_tok, inv_smul_smul]
    have hout : σ'.out = x.pool.out := by
      rw [hσ'e, Cfg.smul_out, hP.out, Cfg.smul_out, inv_smul_smul]
    have hlk : σ'.lk = FMap.empty := by
      have h1 : rr.lk = FMap.empty := congrArg Tbl.lk hat.restTbl
      show (σ'.toTbl).lk = _
      rw [hσ', Cfg.smul_toTbl, Tbl.smul_lk]
      erw [h1]
      exact FMap.smul_empty _
    have hth : σ'.th = FMap.empty := by
      have h1 : rr.th = FMap.empty := congrArg Tbl.th hat.restTbl
      show (σ'.toTbl).th = _
      rw [hσ', Cfg.smul_toTbl, Tbl.smul_th]
      erw [h1]
      exact FMap.smul_empty _
    obtain ⟨r₀, ph, hr0, hph, hrest⟩ := hP.rest
    have hrest' : Join r₀ ph σ'.rest := by
      have := NomSepAlg.join_smul ρ⁻¹ hrest
      rwa [inv_smul_smul, inv_smul_smul, ← Cfg.smul_rest, ← hσ'e] at this

    have hGr : BigJoin (σ'.part gL) σ'.slots ((ρ⁻¹ * θ) • r.2.2.2.1) := by
      have h := Cfg.prod_smul (ρ⁻¹ * θ) hat.prodR
      have e : (ρ⁻¹ * θ) • (Env.liberal M sem E F).part r.2.2.2.2 = gL := by
        rw [mul_smul, proof_fwdW_lib hat, hfixL]
      rw [← Cfg.slots_smul, e] at h
      exact h
    rw [← mul_smul]

    set U := σ'.slots.erase Slot.rest with hU
    have hUmem : ∀ i ∈ U, i ∈ x.pool.slots ∧ σ'.part gL i = x.pool.part gL i ∧
        (∀ a, i ≠ Slot.ent a) := by
      intro i hi
      have hne : i ≠ Slot.rest := Finset.ne_of_mem_erase hi
      have hi' : i ∈ σ'.slots := Finset.mem_of_mem_erase hi
      cases i with
      | thr t =>
        refine ⟨?_, ?_, fun a h => by cases h⟩
        · rw [Cfg.thr_mem_slots] at hi' ⊢; rwa [hpool] at hi'
        · show ((σ'.pool.val t).map Prod.snd).getD emp = ((x.pool.pool.val t).map Prod.snd).getD emp
          rw [hpool]
      | tok t =>
        refine ⟨?_, ?_, fun a h => by cases h⟩
        · rw [Cfg.tok_mem_slots] at hi' ⊢; rwa [htok] at hi'
        · show optTok W t (σ'.tok.val t) = optTok W t (x.pool.tok.val t)
          rw [htok]
      | out t =>
        refine ⟨?_, ?_, fun a h => by cases h⟩
        · rw [Cfg.out_mem_slots] at hi' ⊢; rwa [hout] at hi'
        · show ((σ'.out.val t).map Prod.snd).getD emp = ((x.pool.out.val t).map Prod.snd).getD emp
          rw [hout]
      | lock ℓ =>
        rw [Cfg.lock_mem_slots, hlk] at hi'
        exact absurd hi' (by simp)
      | ent a =>
        rw [Cfg.ent_mem_slots, hth] at hi'
        exact absurd hi' (by simp)
      | rest => exact absurd rfl hne
      | env => exact ⟨Cfg.env_mem_slots, rfl, fun a h => by cases h⟩
    obtain ⟨Yu, hYu, hjr⟩ := hGr.take Cfg.rest_mem_slots
    have hYu' : BigJoin (x.pool.part gL) U Yu :=
      hYu.congr fun i hi => (hUmem i hi).2.1
    have hjr' : Join σ'.rest Yu ((ρ⁻¹ * θ) • r.2.2.2.1) := hjr

    set A0 := x.pool.th.dom.filter fun a => a ∉ x.priv ∧ a ∉ l.2.1.th.dom with hA0
    set Ph := A0.image Slot.ent with hPh
    have hPhB : BigJoin (x.pool.part gL) Ph ph :=
      BigJoin.image Slot.ent (fun a _ b _ h => Slot.ent.inj h) _ (fun a _ => rfl) hph
    set V := insert Slot.rest Ph with hV
    have hUV : Disjoint U V := by
      rw [Finset.disjoint_left]
      intro i hiU hiV
      rcases Finset.mem_insert.1 hiV with rfl | hiP
      · exact Finset.ne_of_mem_erase hiU rfl
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hiP
        exact (hUmem _ hiU).2.2 a rfl
    have hUVs : U ∪ V ⊆ x.pool.slots := by
      intro i hi
      rcases Finset.mem_union.1 hi with hiU | hiV
      · exact (hUmem i hiU).1
      · rcases Finset.mem_insert.1 hiV with rfl | hiP
        · exact Cfg.rest_mem_slots
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hiP
          exact Cfg.ent_mem_slots.2 (Finset.mem_filter.1 ha).1
    have hprod : BigJoin (x.pool.part gL) x.pool.slots x.prod := hB.prodOk
    rw [← Finset.union_sdiff_of_subset hUVs] at hprod
    obtain ⟨Xuv, Xo, hXuv, -, hjo⟩ := BigJoin.split Finset.disjoint_sdiff hprod
    obtain ⟨Yu₂, Xv, hYu₂, hXv, hjuv⟩ := BigJoin.split hUV hXuv
    obtain rfl : Yu₂ = Yu := hYu₂.func hYu'
    have hrPh : Slot.rest ∉ Ph := by
      intro h
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      cases ha
    obtain ⟨Xph, hXph, hjv⟩ := hXv.take (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert hrPh] at hXph
    have hjv' : Join x.pool.rest ph Xv := by rw [← hXph.func hPhB]; exact hjv
    have hsub1 : Sub σ'.rest Xv :=
      proof_fst_sub_mono hrest' hjv' ⟨x.park, join_comm hr0⟩ ⟨emp, join_comm (join_emp _)⟩
    have hsub2 : Sub ((ρ⁻¹ * θ) • r.2.2.2.1) Xuv :=
      proof_fst_sub_mono hjr' (join_comm hjuv) hsub1 ⟨emp, join_comm (join_emp _)⟩
    exact Sub.trans hsub2 (Sub.of_join_left hjo)

theorem proof_fwdW_tkn_fix (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {k : 𝔸}
    (hk : k ∈ tkn x.prod) : bdPerm pre k = k := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hB⟩
  · obtain rfl := proof_fwdW_pre_nil hat hx
    rfl
  · exact hat.proph.fix (tkn_subset_of_supports hB.seenProd hk)
      (Finset.disjoint_left.1 hB.tkWait hk)

theorem proof_fwdW_back_eq (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {m : 𝔸}
    (hk : (bdPerm pre)⁻¹ m ∈ tkn x.prod) : (bdPerm pre)⁻¹ m = m := by
  have h := proof_fwdW_tkn_fix hat hk
  rw [FinPerm.apply_inv_self] at h
  exact h.symm

theorem proof_fwdW_cell (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {n : 𝔸}
    (hn : n ∈ r.2.2.2.1.2.2.1.dom) : θ n ∈ x.prod.2.2.1.dom := by
  have h1 : θ n ∈ (θ • r.2.2.2.1).2.2.1.dom := FMap.mem_smul_dom.2 hn
  have h2 : (bdPerm pre)⁻¹ (θ n) ∈ ((bdPerm pre)⁻¹ • θ • r.2.2.2.1).2.2.1.dom :=
    FMap.mem_smul_dom.2 h1
  have h3 := proof_fst_sub_cell (proof_fwdW_prod_sub hat) h2
  have h4 := proof_fwdW_back_eq hat (Finset.mem_union_left _ (Finset.mem_union_right _ h3))
  rwa [h4] at h3

theorem proof_fwdW_hdl (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {n : 𝔸}
    (hn : n ∈ r.2.2.2.1.2.1.dom) : θ n ∈ x.prod.2.1.dom := by
  have h1 : θ n ∈ (θ • r.2.2.2.1).2.1.dom := FMap.mem_smul_dom.2 hn
  have h2 : (bdPerm pre)⁻¹ (θ n) ∈ ((bdPerm pre)⁻¹ • θ • r.2.2.2.1).2.1.dom :=
    FMap.mem_smul_dom.2 h1
  have h3 := proof_fst_sub_hdl (proof_fwdW_prod_sub hat) h2
  have h4 := proof_fwdW_back_eq hat (Finset.mem_union_left _ (Finset.mem_union_left _ h3))
  rwa [h4] at h3

theorem proof_fwdW_full (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {n : 𝔸}
    {cl : LCell Fml} (hn : r.2.2.2.1.2.2.1.val n = some cl) (hq : cl.q = 1) :
    ∃ cl' : LCell Fml, x.prod.2.2.1.val (θ n) = some cl' ∧ cl'.q = 1 ∧ cl'.held = cl.held := by
  have h1 : (θ • r.2.2.2.1).2.2.1.val (θ n) = some (θ • cl) := FMap.smul_val_of_some θ hn
  have h2 : ((bdPerm pre)⁻¹ • θ • r.2.2.2.1).2.2.1.val ((bdPerm pre)⁻¹ (θ n)) =
      some ((bdPerm pre)⁻¹ • θ • cl) := FMap.smul_val_of_some _ h1
  have h3 := proof_fst_sub_full (proof_fwdW_prod_sub hat) h2 (by simp [hq])
  have h4 := proof_fwdW_back_eq hat
    (Finset.mem_union_left _ (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some h3)))
  rw [h4] at h3
  exact ⟨_, h3, by simp [hq], by simp⟩

theorem proof_fwdW_priv_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {k : 𝔸}
    (hk : k ∈ l.2.1.lk.dom) : k ∉ x.priv := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hB⟩
  · rw [hx]
    simp [LzSt.start]
  · exact fun h => Finset.disjoint_left.1 hB.privApart h (Finset.mem_union_left _ hk)

theorem proof_fwdW_priv_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {k : 𝔸}
    (hk : k ∈ l.2.1.th.dom) : k ∉ x.priv := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hB⟩
  · rw [hx]
    simp [LzSt.start]
  · exact fun h => Finset.disjoint_left.1 hB.privApart h (Finset.mem_union_right _ hk)

theorem proof_fwdW_shown_unheld (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {k : 𝔸}
    {R : Fml} {r' : Part 𝔸 W Fml} (hl : l.2.1.lk.val k = some (R, .free r')) {c : LCell Fml}
    (hc : (shown x).2.2.1.val k = some c) : c.held = false := by
  obtain ⟨z, hz⟩ := hat.fitL
  obtain ⟨z₀, -, hj⟩ := hz.prod.take Cfg.env_mem_slots
  have hj' : Join (shown x) z₀ z := hj
  have hzk : z.2.2.1.val k = some (LCell.full false R) := by
    rw [hz.agree.cells]
    show (l.2.1.lk.val k).map _ = _
    rw [hl]
    rfl
  cases hch : c.held with
  | false => rfl
  | true =>
    obtain ⟨c', hc', hh⟩ := held_sub (Sub.of_join_left hj') hc hch
    rw [hzk] at hc'
    cases Option.some.inj hc'
    exact absurd hh (by simp)

theorem proof_fwdW_side_acquire (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {n : 𝔸}
    (hn : n ∈ r.2.2.2.1.2.2.1.dom) {R : Fml} {r' : Part 𝔸 W Fml}
    (hl : l.2.1.lk.val (θ n) = some (R, .free r')) :
    ∃ (cl : LCell Fml) (p₀ : Part 𝔸 W Fml), cl.held = false ∧
      Join p₀ (cell W (θ n) cl) (shown x) := by
  have hp := proof_fwdW_priv_lk hat (FMap.mem_dom_of_eq_some hl)
  obtain ⟨c, hc⟩ := FMap.mem_dom_iff.1 (proof_fwdW_cell hat hn)
  have hs : ∃ c', (shown x).2.2.1.val (θ n) = some c' := by
    rw [LzSt.shown_cell_val, ite_eq_right hp]
    split_ifs <;> simp [hc]
  obtain ⟨c', hc'⟩ := hs
  exact ⟨c', _, proof_fwdW_shown_unheld hat hl hc', join_cell_erase hc'⟩

theorem proof_fwdW_side_destroy (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {n : 𝔸}
    {R₀ : Fml} (hn : r.2.2.2.1.2.2.1.val n = some (LCell.full false R₀)) {R : Fml}
    {r' : Part 𝔸 W Fml} (hl : l.2.1.lk.val (θ n) = some (R, .free r')) :
    ∃ (R' : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (cell W (θ n) (LCell.full false R')) (shown x) := by
  have hp := proof_fwdW_priv_lk hat (FMap.mem_dom_of_eq_some hl)
  obtain ⟨c, hc, hq, hh⟩ := proof_fwdW_full hat hn rfl
  have hs : (shown x).2.2.1.val (θ n) = some c := by
    rw [LzSt.shown_cell_val, ite_eq_right hp]
    split_ifs with hf
    · have h1 : (shown x).2.2.1.val (θ n) = some (c.setHeld true) := by
        rw [LzSt.shown_cell_val, ite_eq_right hp, ite_eq_left hf, hc]
        rfl
      have := proof_fwdW_shown_unheld hat hl h1
      simp at this
    · exact hc
  have hcf : c = LCell.full false c.fml :=
    LCell.ext (by rw [hq, LCell.full_q]) (by rw [hh, LCell.full_held]; rfl) rfl
  rw [hcf] at hs
  exact ⟨c.fml, _, join_cell_erase hs⟩

theorem proof_fwdW_side_join (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {a : 𝔸}
    (ha : a ∈ r.2.2.2.1.2.1.dom) (hth : θ a ∈ l.2.1.th.dom) :
    ∃ (Q : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (hdl W (θ a) Q) (shown x) := by
  have hp := proof_fwdW_priv_th hat hth
  obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 (proof_fwdW_hdl hat ha)
  rw [← LzSt.shown_hdl x hp] at he
  obtain ⟨Q⟩ := e
  exact ⟨Q, _, join_hdl_erase he⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_stk_eact_destroy {T T' : Tbl 𝔸 W Fml} {g g' r : Part 𝔸 W Fml} {n : 𝔸}
    (h : EAct sem T g (.destroy n r) T' g') :
    ∃ R, g.2.2.1.val n = some (LCell.full false R) := by
  cases h with
  | node _ hT =>
    cases hT with
    | destroy _ R _ hj _ _ => exact ⟨R, cell_full_sub (Sub.of_join_right hj)⟩

theorem proof_stk_eact_join {T T' : Tbl 𝔸 W Fml} {g g' pq : Part 𝔸 W Fml} {a : 𝔸}
    (h : EAct sem T g (.join a pq) T' g') : a ∈ g.2.1.dom := by
  cases h with
  | node _ hT =>
    cases hT with
    | join _ Q _ hj _ _ => exact FMap.mem_dom_of_eq_some (hdl_sub (Sub.of_join_right hj))

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_s4SideTokOk : S4SideTokOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls θ pre gh x D σr σr' q g' l p lab hat hI hp hMv hfit' hs
  have hpm : p ∈ Ls := List.mem_of_mem_head? hp
  have hO := hI.i1 p hpm
  have hW := hO.fwd.toFwdAtW
  obtain ⟨p₀, hp₀, v, hv, -, hr⟩ := hI.head
  obtain rfl : p = p₀ := (Option.mem_unique hp₀ hp).symm
  have hqv : q = v.2.2 := congrArg Prod.snd hr
  have hq1 : q = p.1.2.2.2 := by
    rcases hv with rfl | ⟨-, -, hst⟩
    · exact hqv
    · exact hqv.trans (estep_q hst)
  obtain ⟨ρ, B, gB, -, -, -, -, hr2⟩ := hO.real
  have hG : p.2.r.2.2.2.1 = q.2.1 := by rw [hr2, hq1]
  have htbl : p.2.r.2.1.toTbl = σr.toTbl := ssg_tbl hI.toS4Fr hp
  rw [hO.fwd.st]
  rcases mh_move_cases hMv with ⟨h, -⟩ | ⟨lab', T', h, -, hE⟩ | ⟨_, _, _, _, h⟩
  · cases h
  · obtain rfl : lab = lab' := MvLbl.node.inj h
    cases lab with
    | acquire n r =>
      obtain ⟨hn, R, hlk⟩ := mh_eact_acquire hE
      obtain ⟨-, hside⟩ := hs
      have hl : p.2.l.2.1.lk.val (p.2.θ n) = some (p.2.θ • R, .free (p.2.θ • r)) := by
        rw [hside, Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply,
          show p.2.r.2.1.lk = σr.lk from congrArg Tbl.lk htbl, hlk]
        rfl
      exact proof_fwdW_side_acquire hW (by rw [hG]; exact hn) hl
    | destroy n r =>
      obtain ⟨-, R, hlk⟩ := mh_eact_destroy hE
      obtain ⟨R₀, hn⟩ := proof_stk_eact_destroy hE
      obtain ⟨-, hside⟩ := hs
      have hl : p.2.l.2.1.lk.val (p.2.θ n) = some (p.2.θ • R, .free (p.2.θ • r)) := by
        rw [hside, Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply,
          show p.2.r.2.1.lk = σr.lk from congrArg Tbl.lk htbl, hlk]
        rfl
      exact proof_fwdW_side_destroy hW (by rw [hG]; exact hn) hl
    | join a pq =>
      obtain ⟨-, Q, hth⟩ := mh_eact_join hE
      have ha := proof_stk_eact_join hE
      obtain ⟨-, hside⟩ := hs
      have hl : p.2.l.2.1.th.val (p.2.θ a) = some (p.2.θ • Q, .stopped (p.2.θ • pq)) := by
        rw [hside, Cfg.smul_toTbl, Tbl.smul_th, FMap.smul_val_apply,
          show p.2.r.2.1.th = σr.th from congrArg Tbl.th htbl, hth]
        rfl
      exact proof_fwdW_side_join hW (by rw [hG]; exact ha) (FMap.mem_dom_of_eq_some hl)
    | fork => exact hs.elim
    | stop => exact hs.elim
    | detach => exact hs.elim
    | newlock => exact hs.elim
    | release => exact hs.elim
  · cases h

theorem proof_s4SideGiveOk : S4SideGiveOk M sem E own G Rs F Jr J J' sd c c' τ :=
  s4SideGiveOk_of proof_s4SideTokOk

theorem proof_s4MoveHypOk : S4MoveHypOk M sem E own G Rs F Jr J J' sd c c' τ :=
  s4MoveHypOk_of proof_s4SideGiveOk s4ContGiveOk s4LoopNoStopOk

end

end SSA.V7f394f5c.SC.Pool
