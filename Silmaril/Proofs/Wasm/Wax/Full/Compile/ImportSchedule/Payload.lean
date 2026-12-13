module

public import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportSchedule.Resolve

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule

open Silmaril.Wasm.Wax.Full Target Silmaril.Wasm.Wax.Full.ImportSchedule

private theorem ok_bind {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

private theorem lift_bind {α β : Type} (x : Except String α) (f : α → Except String β) :
    Resolve.lift (x >>= f) = (Resolve.lift x >>= fun a => Resolve.lift (f a)) := by
  cases x <;> rfl

private theorem map_bind_ok {α β γ : Type} {x y : Except String α}
    {f g : α → Except String β} {p q : β → γ} {z : γ} (h : x = y)
    (k : ∀ a, (f a).map p = .ok z → (g a).map q = .ok z) :
    (x >>= f).map p = .ok z → (y >>= g).map q = .ok z := by
  subst y
  cases x with
  | error _ => exact id
  | ok a => exact k a

/-- The export loop is a lift of the state-free scan. It cannot add or
re-intern types, even when exports refer forward into the module. -/
private theorem scan {fs : List Text.ModuleField} {env : Resolve.Env} {acc : Cursor}
    (step : Text.ModuleField → Cursor → Resolve.MM (ForInStep Cursor))
    (one : ∀ f c, step f c = do
      let next ← Resolve.lift (advance env c f)
      pure (.yield next)) :
    forIn fs acc step = Resolve.lift (fs.foldlM (advance env) acc) := by
  induction fs generalizing acc with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.foldlM_cons, lift_bind, List.forIn_cons, one, bind_assoc, pure_bind, ih]

private theorem filter_eq {α : Type} {xs ys : List Text.ModuleField}
    (hl : layout xs = layout ys) (f : Text.ModuleField → Option α)
    (one : ∀ a, (declarations a).filterMap f = [a].filterMap f) :
    xs.filterMap f = ys.filterMap f := by
  have norm (fs : List Text.ModuleField) : (layout fs).filterMap f = fs.filterMap f := by
    induction fs with
    | nil => rfl
    | cons a fs ih =>
      unfold layout at *
      rw [List.flatMap_cons, List.filterMap_append, one, ih, ← List.filterMap_append]
      rfl
  rw [← norm xs, hl, norm]

private theorem next {α : Type} {x y : Resolve.MM α} {f g : α → Resolve.MM Output}
    {finish : Output × Resolve.TypeUses → Except String Output}
    {p q : Output → Target.Module} {z : Target.Module} {s : Resolve.TypeUses} (h : x = y)
    (k : ∀ c t, ((f c).run t >>= finish).map p = .ok z →
      ((g c).run t >>= finish).map q = .ok z) :
    ((x >>= f).run s >>= finish).map p = .ok z →
      ((y >>= g).run s >>= finish).map q = .ok z := by
  rw [h, StateT.run_bind, StateT.run_bind, bind_assoc, bind_assoc]
  exact map_bind_ok rfl (fun z => k z.1 z.2)

private theorem after_exports {xs ys : List Text.ModuleField} {env : Resolve.Env}
    {new : List Target.Export}
    {step : Text.ModuleField → Cursor → Resolve.MM (ForInStep Cursor)}
    {f g : Cursor → Resolve.MM Output}
    {finish : Output × Resolve.TypeUses → Except String Output}
    {p q : Output → Target.Module} {z : Target.Module} {s : Resolve.TypeUses}
    (hn : Scheduled env ys new)
    (one : ∀ a c, step a c = do
      let next ← Resolve.lift (advance env c a)
      pure (.yield next))
    (k : ∀ c j, ((f c).run s >>= finish).map p = .ok z →
      ((g (new, j)).run s >>= finish).map q = .ok z) :
    ((forIn xs ([], []) step >>= f).run s >>= finish).map p = .ok z →
      ((forIn ys ([], []) step >>= g).run s >>= finish).map q = .ok z := by
  obtain ⟨j, hj⟩ := hn
  rw [scan step one, scan step one, hj]
  cases xs.foldlM (advance env) ([], []) with
  | error _ => intro h; cases h
  | ok c => exact k c j

private theorem lift_pure {α : Type} (a : α) : Resolve.lift (pure a) = pure a := rfl

private theorem loop_eq {α : Type} {xs ys : List Text.ModuleField}
    (hl : layout xs = layout ys) (b : α) (step : Text.ModuleField → α → Resolve.MM (ForInStep α))
    (one : ∀ f tail acc,
      forIn (declarations f ++ tail) acc step = forIn (f :: tail) acc step) :
    forIn xs b step = forIn ys b step := by
  unfold layout at hl
  rw [← forIn_expand declarations xs b step one, hl, forIn_expand declarations ys b step one]

/- Transport success by following the actual resolver binds. Before the
export loop the state and body inputs coincide. Afterwards the two segment
walks coincide, including the offsets of inline segments. Projecting the
payload discards the potentially different encoding groups. -/
set_option maxHeartbeats 3000000 in
private theorem payload {a b : Resolve.Options} {x y u v : Text.Module} {env : Resolve.Env}
    {new : List Target.Export}
    (hx : SugarExpand.expandChecked x = .ok u) (hy : SugarExpand.expandChecked y = .ok v)
    (hl : layout (Resolve.prepared a u).fields = layout (Resolve.prepared b v).fields)
    (he : Resolve.spaces (Resolve.prepared a u).fields = .ok env)
    (hn : Scheduled env (Resolve.prepared b v).fields new) (z : Target.Module) :
    (Resolve.module_ a x).map (fun o => { o.payload with exports := new }) = .ok z →
      (Resolve.module_ b y).map Output.payload = .ok z := by
  simp only [Resolve.module_, hx, hy, ok_bind]
  generalize (Resolve.prepared a u).fields = xs at *
  generalize (Resolve.prepared b v).fields = ys at *
  have hey : Resolve.spaces ys = .ok env := by
    rw [← spaces_layout, ← hl, spaces_layout, he]
  have hi : imports xs = imports ys := by
    rw [← imports_layout xs, hl, imports_layout]
  have hd : Resolve.funcDecls xs = Resolve.funcDecls ys := by
    rw [← funcDecls_layout xs, hl, funcDecls_layout]
  simp only [he, hey, ok_bind, hd]
  apply map_bind_ok
  · rw [← explicitTypes_layout env xs, hl, explicitTypes_layout]
  rintro ⟨explicit, tys, eligible⟩
  unfold imports at hi
  erw [hi]
  apply map_bind_ok rfl
  rintro ⟨imps, st1⟩
  apply map_bind_ok rfl
  rintro ⟨functions, st2⟩

  have bodies := filter_eq hl
    (fun | .func _ t ls body _ p => some (t, ls, body, p) | _ => none)
    (by intro f; cases f <;> simp [declarations, List.filterMap_map])
  have tables := filter_eq hl (fun | .table _ t i _ => some (t, i) | _ => none)
    (by intro f; cases f <;> simp [declarations, List.filterMap_map])
  have globals := filter_eq hl (fun | .global _ t i _ => some (t, i) | _ => none)
    (by intro f; cases f <;> simp [declarations, List.filterMap_map])
  have memories := filter_eq hl (fun | .memory _ l _ _ => some l | _ => none)
    (by intro f; cases f <;> simp [declarations, List.filterMap_map])
  have tags := filter_eq hl (fun | .tag _ t _ => some t | _ => none)
    (by intro f; cases f <;> simp [declarations, List.filterMap_map])
  erw [bodies, tables, globals, memories, tags]
  apply next rfl
  intro code t
  apply next rfl
  intro ts t
  apply next rfl
  intro gs t
  apply after_exports hn
  · intro f c
    cases f <;> simp only [advance, emit, Resolve.fieldImports, List.forIn_pure_yield_eq_foldl,
      List.foldl_nil, pure_bind, lift_pure]
    simp only [lift_bind, lift_pure, bind_assoc, pure_bind, space]
    rfl
  intro i j
  have starts := filter_eq hl (fun | .start s => some s | _ => none)
    (by intro f; cases f <;> simp [declarations, List.filterMap_map])
  have hs := congrArg List.head? starts
  simp only [List.head?_filterMap] at hs
  erw [hs]
  split <;> rename_i h <;> erw [h] <;> apply next rfl <;> intro start t
  all_goals
    refine next ?_ (fun elem t => next ?_ (fun data t => ?_))
    rotate_left 2
    · apply next rfl
      intro tagIndices t
      apply next rfl
      intro types t
      exact id
    all_goals
      apply loop_eq hl
      intro f tail acc
      cases f <;> simp only [declarations, List.singleton_append, List.nil_append]
      case importGroup1 items =>
        induction items with
        | nil => simp
        | cons x xs ih => simpa using ih
      case importGroup2 names =>
        induction names with
        | nil => simp
        | cons x xs ih => simpa using ih
      case table init ex => cases init <;> simp only [List.forIn_cons]
      case memory init ex => cases init <;> simp only [List.forIn_cons]
      all_goals simp only [List.forIn_cons, pure_bind]

theorem resolve_of_schedule {a b : Resolve.Options} {x y u v : Text.Module}
    {env : Resolve.Env} {o : Output} {es : List Target.Export}
    (hx : SugarExpand.expandChecked x = .ok u) (hy : SugarExpand.expandChecked y = .ok v)
    (hl : layout (Resolve.prepared a u).fields = layout (Resolve.prepared b v).fields)
    (he : Resolve.spaces (Resolve.prepared a u).fields = .ok env)
    (hr : Resolve.module_ a x = .ok o)
    (hs : Scheduled env (Resolve.prepared b v).fields es) :
    ∃ o', Resolve.module_ b y = .ok o' ∧ o'.payload = { o.payload with exports := es } := by
  have h := payload hx hy hl he hs { o.payload with exports := es } (by rw [hr]; rfl)
  cases h' : Resolve.module_ b y with
  | error e => simp [h', Except.map] at h
  | ok o' => exact ⟨o', rfl, Except.ok.inj (h' ▸ h)⟩

end Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule
