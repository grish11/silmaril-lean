module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Call

@[expose] public section

/-! The dispatcher induction checks calls in parameter order. Each child supplies a lowering proof
for any final store that respects its links and fixes its result type. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param ElabSteps
open Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody (Frame)

structure Slots (ts : List Wasm.IntType) (s : State) : Prop where
  desc : StoreDesc s.store
  init : s.uninit = []
  noFn : ∀ j, s.locals.lookup (Convert.funcName j) = none
  lookup : ∀ k t, ts[k]? = some t → ∃ l, s.locals.lookup (Convert.localName k) = some l ∧
    s.store.get l.cell = .valtype (kVal t)

theorem Slots.transfer {ts s st} (h : Slots ts s) (hd : StoreDesc st) (ex : Ext s.store st) :
    Slots ts { s with store := st } := by
  refine ⟨hd, h.init, h.noFn, fun k t hk => ?_⟩
  obtain ⟨l, hl, hv⟩ := h.lookup k t hk
  exact ⟨l, hl, ((models_self hd).back ex).keep h.desc hv⟩

theorem numeric (t : Wasm.IntType) : (kVal t).typ = .i32 ∨ (kVal t).typ = .i64 := by
  cases t <;> simp [Convert.numType]

def Result (F : Frame) (env : ModuleEnv) (checked : Bool) (t : Wasm.IntType)
    (code : Code) (run : ElabM TypedInstr) : Prop :=
  ∀ s, Slots F.slots s → ∃ p ti c, (run.run env).run s = .ok (ti, { s with store := p }) ∧
    ti.info.cells = #[c] ∧ Region s.store p c (kVal t) ∧
    (checked = true → p.get c = .valtype (kVal t)) ∧
    ∀ T, Models p T.store → T.store.get c = .valtype (kVal t) → Emit F T ti code

variable {F : Frame} {table : List Frame} {env : ModuleEnv} {t : Wasm.IntType}

private theorem checked {i code} (h : Expr F table t i code) (fr ei ec)
    (hr : Result F env false t code (ei i)) :
    Result F env true t code (elabCheckedDescWith (configWith fr false) ei ec (kVal t) i) := by
  intro s hs
  obtain ⟨p, ti, c, e, hc, reg, _, low⟩ := hr s hs
  have step := checkedDescStep_flex fr ei ec _ (numeric t) i env s _ _ _ h.arg e hc reg.typ
  obtain ⟨reg', hv, hm⟩ := reg.settle
  exact ⟨_, _, _, step, hc, reg', fun _ => hv, fun T m v => low T (hm _ m) v⟩

private theorem arg_run {ts is code} (h : Args F table ts is code) (hooks : Hooks) (l : Loc)
    (hr : ∀ i t c, nestDepth i ≤ listDepth is → Expr F table t i c →
      Result F env true t c (hooks.elabChecked (kVal t) i))
    (s : State) (hs : Slots F.slots s) :
    ∃ p tis, ((Calls.elabArgs hooks l (ts.map vt) is).run env).run s =
      .ok (tis, { s with store := p }) ∧ StoreDesc p ∧ Ext s.store p ∧
      ∀ T, Models p T.store → Emits F T tis code := by
  induction ts generalizing is code s with
  | nil =>
    cases h
    exact ⟨_, [], rfl, hs.desc, ⟨le_refl _, fun _ _ => rfl⟩, fun _ _ => emits_nil⟩
  | cons t ts ih =>
    cases h with
    | @cons _ _ i is a b hx ht =>
      obtain ⟨p, ti, c, e, _, reg, fixed, low⟩ := hr i _ _ (by simp [listDepth]) hx s hs
      obtain ⟨q, tis, ee, hd, ex, ls⟩ := ih ht (fun j u c hj =>
        hr j u c (by simp only [listDepth]; omega)) _ (hs.transfer reg.desc reg.ext)
      have hn : ∀ x y, i.desc ≠ .labelled x y := by
        intro x y he
        have := hx.arg; simp [he, KCallArg] at this
      refine ⟨_, _, args_cons hooks env l ht.length e hn ee, hd, trans reg.ext ex, fun T m => ?_⟩
      exact emits_cons (low T (m.back ex) ((m.back ex).keep reg.desc (fixed rfl))) (ls T m)

private theorem step (fr : Refs) (sig : Signatures table env)
    {i code} (h : Expr F table t i code) (ei : Instr Loc → ElabM TypedInstr)
    (ec : IValType → Instr Loc → ElabM TypedInstr)
    (hi : ∀ j, nestDepth j < nestDepth i → CoreRun env j (ei j))
    (plain : ∀ j u a, nestDepth j < nestDepth i → Expr F table u j a → Result F env false u a (ei j))
    (check : ∀ j u a, nestDepth j < nestDepth i → Expr F table u j a →
      Result F env true u a (ec (kVal u) j)) :
    Result F env false t code (elabDescWith (configWith fr false) ei ec i) := by
  intro s hs
  cases h with
  | @get _ k x l hx hk =>
    obtain ⟨v, hl, hv⟩ := hs.lookup k t hk
    have e := descStep_get (configWith fr false) ei ec x l {} env s v _ (by rw [hx]; exact hl) hv
      (by simp [hs.init])
    exact ⟨_, _, _, e, rfl, region_make hs.desc _, by simp, fun _ _ _ =>
      emit_get ⟨k, (List.getElem?_eq_some_iff.mp hk).1⟩ x _ hx⟩
  | lit b lo lop li lc =>
    rw [lit_step_eq fr env ei ec b lo lop li lc s hi]
    obtain ⟨p, e, sz, inv, ex⟩ := elabAt_kLit fr 2 t b lo lop li lc
      (by cases t <;> simp only [litDepth] <;> split <;> omega) env s hs.desc
    let k := s.store.nodes.size
    let c := k + litCells t - 1
    have pos : 0 < litCells t := by cases t <;> decide
    have lt : c < p.nodes.size := by omega
    have bd := find_boundsS p k _ _ inv c (by omega) lt
    refine ⟨_, _, c, e, litTyped_cells _ _ _ _ _ _ _, ⟨inv.1, ⟨by omega, ex⟩, lt, bd.1,
      bd.2.2.2.imp_right And.right⟩, by simp, fun T m v => emit_lit b lo lop li lc k ?_⟩
    have lk : k < p.nodes.size := by omega
    rcases (find_boundsS p k _ _ inv k (le_refl _) lk).2.2.2 with fixed | ⟨link, _⟩
    · exact m.keep inv.1 fixed
    · have eq : p.find k = p.find c := List.mem_singleton.mp link
      rw [m.value inv.1 k lk, eq, ← m.value inv.1 c lt, v]
  | @call j G is code f l r hf hg hargs =>
    obtain ⟨p, tis, e, hd, ex, low⟩ := arg_run hargs (hooksOf (configWith fr false) ei ec) l
      (fun j u c hj => check j u c (by simp only [nestDepth, descDepth]; omega)) s hs
    have run := direct_step fr ei ec f r is l env s _ G tis (hf ▸ hs.noFn j) (hf ▸ sig j G hg) e
    have reg := region_make hd (kVal G.result)
    exact ⟨_, _, _, run, rfl, ⟨reg.desc, trans ex reg.ext, reg.lt, ex.1.trans reg.fresh, reg.typ⟩,
      by simp, fun T m _ => emit_call f r _ hf (low T (m.back reg.ext))⟩
  | @bin _ a b ca cb o op l hop ha hb =>
    obtain ⟨p, ta, x, ea, hxa, ra, _, la⟩ := plain a _ _
      (by simp only [nestDepth, descDepth]; omega) ha s hs
    obtain ⟨q, tb, y, eb, hyb, rb, _, lb⟩ := plain b _ _
      (by simp only [nestDepth, descDepth]; omega) hb _ (hs.transfer ra.desc ra.ext)
    obtain ⟨rx, ry, lt⟩ := ra.next rb
    obtain ⟨z, e, hh⟩ := descStep_binOp (configWith fr false) ei ec op a b l {} env s _ _
      ta tb x y _ o hop (numeric t) ea hxa eb hyb rx.typ ry.typ
    have link : Region s.store z x (kVal t) ∧ ∀ u, Models z u →
        u.get x = .valtype (kVal t) → Models q u ∧ u.get y = .valtype (kVal t) := by
      rcases hh with ⟨rfl, _, fixed⟩ | ⟨v, rfl, hv, _⟩
      · exact ⟨rx, fun _ m _ => ⟨m, m.keep ry.desc fixed⟩⟩
      · exact rx.merge ry hv lt
    refine ⟨_, _, x, e, rfl, link.1, by simp, fun T modl vx => ?_⟩
    obtain ⟨mq, vy⟩ := link.2 _ modl vx
    exact emit_bin op _ hop (cellType hxa vx) (la T (mq.back rb.ext) vx) (lb T mq vy)
  | @rot _ a b ca cb o m l r hop hm ha hb =>
    obtain ⟨p, ta, x, ea, hxa, ra, _, la⟩ := plain a _ _
      (by simp only [nestDepth, descDepth, listDepth]; omega) ha s hs
    obtain ⟨q, tb, y, eb, hyb, rb, _, lb⟩ := plain b _ _
      (by simp only [nestDepth, descDepth, listDepth]; omega) hb _ (hs.transfer ra.desc ra.ext)
    obtain ⟨rx, ry, lt⟩ := ra.next rb
    have rot : m.desc = "rotl" ∨ m.desc = "rotr" := by rw [hm, rotName]; split <;> simp
    obtain ⟨v, e, hv, _⟩ := descStep_rot_flex fr ei ec a b m r {} l {} env s _ _ ta tb x y _
      rot (numeric t) ea hxa ra.typ eb hyb rx.typ ry.typ
    have link := rx.merge ry hv lt
    refine ⟨_, _, x, e, rfl, link.1, by simp, fun T modl vx => ?_⟩
    obtain ⟨mq, vy⟩ := link.2 _ modl vx
    exact emit_rot m _ _ hop hm (cellType hxa vx) (la T (mq.back rb.ext) vx) (lb T mq vy)

theorem Expr.run {i code} (h : Expr F table t i code) (fr : Refs)
    (sig : Signatures table env) (n : Nat) :
    Result F env false t code (elabAt (configWith fr false) n i) ∧
      Result F env true t code (elabCheckedAt (configWith fr false) n (kVal t) i) := by
  have e := elabAt_induction (cfg := configWith fr false) (S := fun _ => True) (μ := nestDepth)
    (R := fun j run => CoreRun env j run ∧ ∀ u a, Expr F table u j a → Result F env false u a run)
    (RC := fun j ty run => ∀ u a, ty = kVal u → Expr F table u j a → Result F env true u a run)
    (by intro j _; omega)
    (by
      intro j _ ei ec hi hc
      exact ⟨core_step _ env j ei ec (fun _ _ lt => (hi _ trivial lt).1),
        fun _ _ h => step fr sig h ei ec (fun k lt => (hi k trivial lt).1)
          (fun k u a lt => (hi k trivial lt).2 u a) (fun k u a lt => hc k trivial lt _ u a rfl)⟩)
    (by
      intro j _ ei ec hi _ ty u a he hh
      subst ty
      exact checked hh fr ei ec ((hi j trivial (le_refl _)).2 _ _ hh))
    n i trivial
  exact ⟨e.1.2 _ _ h, e.2 _ _ _ rfl h⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
