module

public import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Preparation.Defs

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule.Preparation

open Silmaril.Wasm.Wax.Full Target ImportSchedule ImportSchedule.Preparation

/- The first pass observes ordered body references, membership among declared
keys, and an absolute function count. The second pass uses only the missing
keys, in first-use order. `declare_eq` relates both folds to the resolver. -/

private abbrev Keys := List TIdx × Nat
private abbrev Seen := List TIdx × Keys

private def record (c : Keys) (id : Option String) (ex : List String) : Keys :=
  (if ex.isEmpty then c.1 else c.1 ++ [id.map TIdx.id |>.getD (.num c.2)], c.2 + 1)

private def imported (c : Keys) : Option String × Text.ImportDesc × List String → Keys
  | (id, .func .., ex) => record c id ex
  | _ => c

private def visit (s : Seen) (f : Text.ModuleField) : Seen :=
  let c := (Resolve.fieldImports f).foldl imported s.2
  let add (xs : List TIdx) := (s.1, c.1 ++ xs, c.2)
  match f with
  | .func id _ _ is ex _ => (s.1 ++ Resolve.refFuncs is, record c id ex)
  | .global _ _ is _ => add (Resolve.refFuncs is)
  | .elem _ _ init mode => add (init.flatMap Resolve.refFuncs ++
      match mode with | .active _ off => Resolve.refFuncs off | _ => [])
  | .table _ _ (.expr is) _ => add (Resolve.refFuncs is)
  | .table _ _ (.segment ss) _ => add (ss.flatMap Resolve.refFuncs)
  | .export _ .func i => add [i]
  | _ => (s.1, c)

private def missing (s : Seen) : List TIdx :=
  s.1.foldl (fun acc i => if s.2.1.contains i || acc.contains i then acc else acc ++ [i]) []

private def extend (inits : List (List TInstr)) (s : Bool × List Text.ModuleField)
    (f : Text.ModuleField) : Bool × List Text.ModuleField :=
  match f with
  | .elem id t init .declare =>
    if !s.1 && t.typ == .func then (true, s.2 ++ [.elem id t (init ++ inits) .declare])
    else (s.1, s.2 ++ [f])
  | _ => (s.1, s.2 ++ [f])

private def finish (fs : List Text.ModuleField) (xs : List TIdx) : List Text.ModuleField :=
  if xs.isEmpty then fs else
    let inits := xs.map fun i => [(.refFunc i : TInstr)]
    let s := fs.foldl (extend inits) (false, [])
    if s.1 then s.2 else s.2 ++ [.elem none ⟨false, .func⟩ inits .declare]

private theorem walk {α β : Type} (op : β → α → β) (fs : List α) (b : β)
    (step : α → β → Id (ForInStep β))
    (h : ∀ f s, step f s = pure (.yield (op s f))) :
    forIn fs b step = pure (fs.foldl op b) := by
  rw [show step = fun f s => pure (.yield (op s f)) from funext fun f => funext (h f)]
  exact List.forIn_pure_yield_eq_foldl _ _

private theorem declare_eq (m : Text.Module) :
    (Resolve.declareRefs m).fields =
      if m.fields.any (· matches .moduleIf ..) then m.fields
      else finish m.fields (missing (m.fields.foldl visit ([], [], 0))) := by
  simp only [Resolve.declareRefs]
  split <;> rename_i h
  · erw [ite_eq_left h]; rfl
  erw [ite_eq_right h, walk visit]
  · simp only [pure_bind, finish, missing]
    split <;> rename_i h0
    · erw [ite_eq_left h0]; rfl
    let ins := (missing (m.fields.foldl visit ([], [], 0))).map fun i => [(.refFunc i : TInstr)]
    erw [ite_eq_right h0, walk (extend ins)]
    · simp only [pure_bind, ins, missing]
      split <;> rename_i he
      · erw [ite_eq_left he]; rfl
      · erw [ite_eq_right he]; rfl
    intro f s
    cases f <;> simp only [extend]
    case elem mode =>
      cases mode <;> simp [ins, missing]
      split <;> rfl
  intro f s
  erw [walk imported]
  · simp only [pure_bind, visit]
    cases f <;> try rfl
    case func id t ls is ex p => cases id <;> cases ex <;> rfl
    case elem mode => cases mode <;> simp [List.append_assoc]
    case table init ex => cases init <;> rfl
    case «export» k i => cases k <;> rfl
  rintro ⟨id, d, ex⟩ c
  cases d <;> try rfl
  cases id <;> cases ex <;> rfl

private def key (r : Item) : List TIdx :=
  if Resolve.textKind r.desc = .func then [.id r.binding] else []

private def inlineKeys (r : Item) : List TIdx :=
  if r.names.isEmpty then [] else key r

private def siblingKeys (r : Item) : List TIdx :=
  r.names.flatMap fun _ => key r

/-- Inline aliases declare once, standalone aliases once per name. -/
private theorem same_keys (rs : List Item) (i : TIdx) :
    i ∈ rs.flatMap inlineKeys ↔ i ∈ rs.flatMap siblingKeys := by
  have one (r : Item) : i ∈ inlineKeys r ↔ i ∈ siblingKeys r := by
    unfold inlineKeys siblingKeys
    cases r.names <;> simp [List.mem_flatMap]
  simp only [List.mem_flatMap, one]

private theorem single_visit (host : String) (r : Item) (b d : List TIdx) (n : Nat) :
    visit (b, d, n) (r.single host) =
      (b, d ++ inlineKeys r, n + (key r).length) := by
  rcases r with ⟨_, _, desc, ex⟩
  cases desc <;> cases ex <;>
    simp [visit, Item.single, Resolve.fieldImports, imported, record, inlineKeys, key, Resolve.textKind]

private theorem visit_ordinary (host : String) (rs : List Item) (b d : List TIdx) (n : Nat) :
    (ordinary host rs).foldl visit (b, d, n) =
      (b, d ++ rs.flatMap inlineKeys, n + (rs.flatMap key).length) := by
  unfold ordinary
  induction rs generalizing d n with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.foldl_cons, single_visit, ih, List.flatMap_cons,
      List.length_append, Nat.add_assoc, List.append_assoc]

private theorem visit_group (host : String) (rs : List Item) (b d : List TIdx) (n : Nat) :
    visit (b, d, n) (.importGroup1 host (rs.map Item.entry)) =
      (b, d, n + (rs.flatMap key).length) := by
  simp only [visit, Resolve.fieldImports]
  induction rs generalizing n with
  | nil => simp
  | cons r rs ih =>
    have one : imported (d, n) (some r.binding, r.desc, []) = (d, n + (key r).length) := by
      unfold key
      cases r.desc <;> simp [imported, record, Resolve.textKind]
    simp only [List.map_cons, Item.entry, List.foldl_cons, one, ih, List.flatMap_cons,
      List.length_append, Nat.add_assoc]

private theorem visit_siblings (r : Item) (b d : List TIdx) (n : Nat) :
    r.siblings.foldl visit (b, d, n) = (b, d ++ siblingKeys r, n) := by
  unfold Item.siblings siblingKeys
  generalize r.names = names
  induction names generalizing d with
  | nil => simp
  | cons x xs ih =>
    have one : visit (b, d, n) (.export x (Resolve.textKind r.desc) (.id r.binding)) =
        (b, d ++ key r, n) := by
      unfold key
      cases Resolve.textKind r.desc <;> simp [visit, Resolve.fieldImports]
    simp only [List.map_cons, List.foldl_cons, one, ih, List.flatMap_cons, List.append_assoc]

private theorem visit_compact (host : String) (rs : List Item) (b d : List TIdx) (n : Nat) :
    (compact host rs).foldl visit (b, d, n) =
      (b, d ++ rs.flatMap siblingKeys, n + (rs.flatMap key).length) := by
  simp only [compact, List.foldl_cons, visit_group]
  generalize n + (rs.flatMap key).length = j
  induction rs generalizing d with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.foldl_append, visit_siblings, ih, List.append_assoc]

private def prepend (xs : List TIdx) (s : Seen) : Seen :=
  (s.1, xs ++ s.2.1, s.2.2)

/- Existing declarations contribute only a prefix to the keys collected
from later fields. The later numeric self keys use the same counter. -/
private theorem imported_prepend (imps : List (Option String × Text.ImportDesc × List String))
    (xs : List TIdx) (c : Keys) :
    imps.foldl imported (xs ++ c.1, c.2) =
      (xs ++ (imps.foldl imported c).1, (imps.foldl imported c).2) := by
  induction imps generalizing c with
  | nil => rfl
  | cons imp imps ih =>
    have one : imported (xs ++ c.1, c.2) imp =
        (xs ++ (imported c imp).1, (imported c imp).2) := by
      rcases imp with ⟨id, d, ex⟩
      cases d <;> cases ex <;> simp [imported, record, List.append_assoc]
    rw [List.foldl_cons, one, ih, List.foldl_cons]

private theorem visit_prepend (fs : List Text.ModuleField) (xs : List TIdx) (s : Seen) :
    fs.foldl visit (prepend xs s) = prepend xs (fs.foldl visit s) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    have one : visit (prepend xs s) f = prepend xs (visit s f) := by
      simp only [visit, prepend, imported_prepend]
      cases f <;> try rfl
      case func ex p => cases ex <;> simp [record, List.append_assoc]
      case table init ex => cases init <;> simp [List.append_assoc]
      case «export» k i => cases k <;> simp [List.append_assoc]
      all_goals simp [List.append_assoc]
    rw [List.foldl_cons, one, ih, List.foldl_cons]

private theorem missing_eq (host : String) (rs : List Item) (fs : List Text.ModuleField) :
    missing ((ordinary host rs ++ fs).foldl visit ([], [], 0)) =
      missing ((compact host rs ++ fs).foldl visit ([], [], 0)) := by
  rw [List.foldl_append, List.foldl_append, visit_ordinary, visit_compact]
  let b : Seen := ([], [], (rs.flatMap key).length)
  have aux (ds : List TIdx) : ([], [] ++ ds, 0 + (rs.flatMap key).length) = prepend ds b := by
    simp [prepend, b]
  rw [aux, aux, visit_prepend, visit_prepend]
  simp [missing, prepend, -List.mem_flatMap, same_keys]

private theorem extend_prepend (fs pre : List Text.ModuleField) (is : List (List TInstr))
    (s : Bool × List Text.ModuleField) :
    fs.foldl (extend is) (s.1, pre ++ s.2) =
      ((fs.foldl (extend is) s).1, pre ++ (fs.foldl (extend is) s).2) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    have one : extend is (s.1, pre ++ s.2) f =
        ((extend is s f).1, pre ++ (extend is s f).2) := by
      cases f <;> simp [extend, List.append_assoc]
      case elem mode => cases mode <;> simp; split <;> simp
    rw [List.foldl_cons, one, ih, List.foldl_cons]

private def isBlockField : Text.ModuleField → Bool
  | .import_ .. | .importGroup1 .. | .export .. => true
  | _ => false

private theorem ordinary_fields (host : String) (rs : List Item) :
    ∀ f ∈ ordinary host rs, isBlockField f := by
  simp [ordinary, Item.single, isBlockField]

private theorem compact_fields (host : String) (rs : List Item) :
    ∀ f ∈ compact host rs, isBlockField f := by
  simp [compact, Item.siblings, isBlockField]
  rintro _ _ _ _ _ rfl; rfl

private theorem extend_block (ps : List Text.ModuleField) (is : List (List TInstr))
    (h : ∀ f ∈ ps, isBlockField f) (acc : List Text.ModuleField) :
    ps.foldl (extend is) (false, acc) = (false, acc ++ ps) := by
  induction ps generalizing acc with
  | nil => simp
  | cons f ps ih =>
    simp only [List.forall_mem_cons] at h
    have one : extend is (false, acc) f = (false, acc ++ [f]) := by
      have hf := h.1
      cases f <;> simp [isBlockField] at hf <;> rfl
    simp [one, ih h.2, List.append_assoc]

private theorem finish_block (ps fs : List Text.ModuleField) (xs : List TIdx)
    (h : ∀ f ∈ ps, isBlockField f) :
    finish (ps ++ fs) xs = ps ++ finish fs xs := by
  unfold finish
  split
  · rfl
  have hh (is : List (List TInstr)) := extend_prepend fs ps is (false, [])
  simp only [List.append_nil] at hh
  simp only [List.foldl_append, extend_block _ _ h, List.nil_append, hh]
  split <;> simp [List.append_assoc]

private theorem check_block (ps fs : List Text.ModuleField) (h : ∀ f ∈ ps, isBlockField f) :
    SugarExpand.check.checkFields (ps ++ fs) = SugarExpand.check.checkFields fs ∧
      ps.map SugarExpand.field = ps ∧ ps.any (· matches .moduleIf ..) = false := by
  induction ps with
  | nil => simp
  | cons f ps ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨hc, hf, ha⟩ := ih h.2
    have hh := h.1
    cases f <;> simp [isBlockField] at hh <;>
      simp [SugarExpand.check.checkFields, SugarExpand.check.checkField, SugarExpand.field, hc, hf, ha]

/-- After erasing exports, neither sugar expansion nor segment extension
can introduce a new export into the suffix. -/
private def Private (fs : List Text.ModuleField) : Prop :=
  ∀ f ∈ fs, declarations f = [f]

private theorem private_layout {fs : List Text.ModuleField} (h : Private fs) : layout fs = fs := by
  unfold Private at h
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.forall_mem_cons] at h
    change declarations f ++ layout fs = _
    rw [h.1, ih h.2]
    rfl

private theorem private_expansion (fs : List Text.ModuleField) (h : layout fs = fs) :
    Private (fs.map SugarExpand.field) := by
  rw [← h]
  intro x hx
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
  obtain ⟨g, hm, hg⟩ := List.mem_flatMap.mp hf
  clear hm
  cases g <;> simp only [declarations, List.mem_singleton, List.mem_map, List.not_mem_nil] at hg
  case importGroup1 => obtain ⟨⟨_, _, _⟩, _, rfl⟩ := hg; rfl
  case importGroup2 => obtain ⟨_, _, rfl⟩ := hg; rfl
  case table init ex => subst f; cases init <;> rfl
  case data mode => subst f; cases mode <;> rfl
  case moduleIf opt => subst f; cases opt <;> simp [SugarExpand.field, declarations]
  all_goals subst f; rfl

private theorem private_finish (fs : List Text.ModuleField) (xs : List TIdx) (h : Private fs) :
    Private (finish fs xs) := by
  have loop (ins : List (List TInstr)) (s : Bool × List Text.ModuleField) (hs : Private s.2) :
      Private (fs.foldl (extend ins) s).2 := by
    induction fs generalizing s with
    | nil => exact hs
    | cons f fs ih =>
      rw [List.foldl_cons]
      apply ih (fun x hx => h x (List.mem_cons_of_mem f hx))
      have hf := h f (by simp)
      unfold extend
      split
      · split <;> simp only [Private, List.forall_mem_append, List.forall_mem_singleton]
        · exact ⟨hs, rfl⟩
        · exact ⟨hs, hf⟩
      · simp only [Private, List.forall_mem_append, List.forall_mem_singleton]
        exact ⟨hs, hf⟩
  unfold finish
  split
  · exact h
  dsimp only
  split
  · exact loop _ _ (by simp [Private])
  simp only [Private, List.forall_mem_append, List.forall_mem_singleton]
  exact ⟨loop _ _ (by simp [Private]), rfl⟩

theorem prepare_group (host : String) (rs : List Item) (fs : List Text.ModuleField)
    (name : Option String) (a b : Resolve.Options) (hd : a.declareRefs = b.declareRefs)
    (u : Text.Module)
    (hx : SugarExpand.expandChecked ⟨name, ordinary host rs ++ fs⟩ = .ok u) :
    ∃ v tail, SugarExpand.expandChecked ⟨name, compact host rs ++ fs⟩ = .ok v ∧
      (Resolve.prepared a u).fields = ordinary host rs ++ tail ∧
      (Resolve.prepared b v).fields = compact host rs ++ tail ∧
      (layout fs = fs → layout tail = tail) := by
  have hp := ordinary_fields host rs
  have hq := compact_fields host rs
  obtain ⟨hc, hf, ha⟩ := check_block _ fs hp
  obtain ⟨hc', hf', ha'⟩ := check_block _ fs hq
  simp only [SugarExpand.expandChecked, SugarExpand.check, SugarExpand.expand,
    List.map_append, hc, hc', hf, hf'] at hx ⊢
  cases hs : SugarExpand.check.checkFields fs with
  | error e => simp [hs, bind, Except.bind] at hx
  | ok _ =>
    simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx ⊢
    subst u
    refine ⟨⟨name, compact host rs ++ fs.map SugarExpand.field⟩, ?_⟩
    simp only [Resolve.prepared, hd]
    split
    · simp only [declare_eq, List.any_append, ha, ha', Bool.false_or, missing_eq,
        finish_block _ _ _ hp, finish_block _ _ _ hq]
      split
      · exact ⟨_, trivial, rfl, rfl, fun h => private_layout (private_expansion fs h)⟩
      · exact ⟨_, trivial, rfl, rfl,
          fun h => private_layout (private_finish _ _ (private_expansion fs h))⟩
    · exact ⟨_, trivial, rfl, rfl, fun h => private_layout (private_expansion fs h)⟩

end Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule.Preparation
