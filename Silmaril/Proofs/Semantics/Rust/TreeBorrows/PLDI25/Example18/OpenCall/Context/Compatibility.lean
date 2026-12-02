module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Entry.Scheduled (focus_unique primitive_unique)
open Source (PrimStep)

theorem close_let (pick : Source.Result × Source.Result → Source.Result) (env : Environment)
    (binder : Option String) (rhs body : Source.Expr) :
    close (side pick env) (.letE binder rhs body) =
      .letE binder (close (side pick env) rhs) (close (side pick (without binder env)) body) := by
  induction env generalizing rhs body with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨name, results⟩ := entry
    by_cases same : binder = some name
    · simpa [side, without, close, Expr.subst.eq_13, same] using
        ih (rhs.subst name (pick results)) body
    · simpa [side, without, close, Expr.subst.eq_13, same] using
        ih (rhs.subst name (pick results)) (body.subst name (pick results))

theorem close_install (pick : Source.Result × Source.Result → Source.Result) (env : Environment)
    (binder : Option String) (results : Source.Result × Source.Result) (body : Source.Expr) :
    close (side pick (install binder results env)) body =
      (close (side pick (without binder env)) body).bindResult binder (pick results) := by
  cases binder <;> simp [install, close, side, Expr.bindResult, List.foldl_append]

private theorem mem_without {binder : Option String} {env : Environment}
    {entry : String × (Source.Result × Source.Result)} :
    entry ∈ without binder env ↔ entry ∈ env ∧ binder ≠ some entry.1 := by
  simp [without]

theorem related_install {rel : ResultRel} {env : Environment} {names : List String}
    {binder : Option String} {v w : Source.Result}
    (original : RelatedEnv rel (names.filter (fun x => binder != some x)) env)
    (pair : rel v w) : RelatedEnv rel names (install binder (v, w) env) := by
  constructor
  · intro entry member
    rw [install, List.mem_append] at member
    rcases member with kept | added
    · exact original.entries _ (mem_without.mp kept).1
    · cases binder with
      | none => cases added
      | some name =>
        have eq : entry = (name, v, w) := by simpa using added
        subst entry
        exact pair
  · intro x member
    by_cases bound : binder = some x
    · subst binder
      simp [install]
    · obtain ⟨entry, atEnv, atName⟩ := List.mem_map.mp (original.covers x (by simp [member, bound]))
      exact List.mem_map.mpr ⟨entry, List.mem_append_left _ (mem_without.mpr ⟨atEnv, atName ▸ bound⟩), atName⟩

private theorem fill_snoc (frames : List Source.Frame) (frame : Source.Frame) (e : Source.Expr) :
    Source.fill (frames ++ [frame]) e = frame.fill (Source.fill frames e) :=
  List.foldl_append

private theorem scheduled_step {program : Program} {a b : Source.Expr} {t s : Sparse.State}
    (step : PrimStep (Entry.Allocation.Head program) a t b s []) :
    PrimStep (Entry.Scheduled.Head program) a t b s [] := by
  obtain ⟨frames, e, e', atInput, atOutput, head⟩ := step
  exact ⟨frames, e, e', atInput, atOutput, .inl head⟩

private theorem plug_step {head : Source.HeadRelation} (frame : Source.Frame)
    {a b : Source.Expr} {t s : Sparse.State} (step : PrimStep head a t b s []) :
    PrimStep head (frame.fill a) t (frame.fill b) s [] := by
  obtain ⟨frames, e, e', rfl, rfl, base⟩ := step
  exact ⟨frames ++ [frame], e, e', (fill_snoc ..).symm, (fill_snoc ..).symm, base⟩

private theorem frame_running (k : Source.Frame) (e : Source.Expr) :
    (k.fill e).toResult = none := by cases k <;> rfl

theorem expr_of_result {e : Source.Expr} {r : Source.Result} (atResult : e.toResult = some r) :
    e = r.toExpr := by
  cases e <;> first | cases atResult; rfl | contradiction

theorem match_advance {target source : Program} {world : World} {rel : ResultRel}
    {n : Nat} {a b out : Source.Expr} {t s next : Sparse.State}
    (related : MatchAt target source world rel (n + 1) a t b s)
    (running : a.toResult = none) (step : PrimStep (Entry.Scheduled.Head target) a t out next []) :
    ∃ outS nextS, PrimStep (Entry.Scheduled.Head source) b s outS nextS [] ∧
      MatchAt target source world rel n out next outS nextS := by
  obtain ⟨_, returns | moving⟩ := related
  · obtain ⟨_, _, result, _⟩ := returns
    rw [running] at result
    cases result
  · exact moving.2.2.2 step

theorem closed_frame_at {target source : Program} {world : World} {rel : ResultRel}
    {k l : Source.Frame} (frame : FrameRule target source world rel k l)
    {n : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (related : MatchAt target source world rel n a t b s) :
    MatchAt target source world rel n (k.fill a) t (l.fill b) s := by
  induction n generalizing a b t s with
  | zero => exact related
  | succ n ih =>
    obtain ⟨initial, returns | moving⟩ := related
    · obtain ⟨v, w, atT, atS, results⟩ := returns
      rw [expr_of_result atT, expr_of_result atS]
      obtain ⟨outT, outS, t', s', first, second, later⟩ := frame.resume results initial
      refine ⟨initial, .inr ⟨frame_running _ _, frame_running _ _, ⟨outT, t', scheduled_step first⟩, ?_⟩⟩
      intro actualT actualState actual
      cases primitive_unique first actual
      exact ⟨outS, s', second, later n⟩
    · obtain ⟨_, _, ⟨a', t', ready⟩, matching⟩ := moving
      refine ⟨initial, .inr ⟨frame_running _ _, frame_running _ _, ⟨_, t', plug_step k ready⟩, ?_⟩⟩
      intro out next action
      obtain ⟨inner, e, _, input, _, head⟩ := ready
      obtain ⟨actual, redex, reduct, before, rfl, head'⟩ := action
      have same : Source.fill actual redex = Source.fill (inner ++ [k]) e :=
        before.symm.trans ((congrArg k.fill input).trans (fill_snoc inner k e).symm)
      obtain ⟨rfl, rfl⟩ := focus_unique head' head same
      obtain ⟨b', s', follow, later⟩ := matching ⟨inner, _, reduct, input, rfl, head'⟩
      rw [fill_snoc]
      exact ⟨_, s', plug_step l follow, ih later⟩

theorem closed_fill {target source : Program} {world : World} {rel : ResultRel}
    {k l : List Source.Frame} (frames : List.Forall₂ (FrameRule target source world rel) k l)
    {n : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (related : MatchAt target source world rel n a t b s) :
    MatchAt target source world rel n (Source.fill k a) t (Source.fill l b) s := by
  induction frames generalizing a b with
  | nil => exact related
  | cons frame _ ih => exact ih (closed_frame_at frame related)

theorem let_frame {target source : Program} {world : World} {rel : ResultRel}
    {binder : Option String} {k l : Source.Expr}
    (resume : ∀ {v w}, rel v w → Closed target source world rel (k.bindResult binder v) (l.bindResult binder w)) :
    FrameRule target source world rel (.letRhs binder k) (.letRhs binder l) := by
  constructor
  intro v w t s related initial
  have bound {program : Program} (r : Source.Result) (body : Source.Expr) (state : Sparse.State) :
      PrimStep (Entry.Allocation.Head program) (.letE binder r.toExpr body) state
        (body.bindResult binder r) state [] := by
    refine ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.letPS ?_)))⟩
    cases r <;> rfl
  exact ⟨_, _, t, s, bound v k t, scheduled_step (bound w l s), fun n => resume related n t s initial⟩

theorem open_frame {target source : Program} {world : World} {rel : ResultRel}
    {k l : Source.Frame} {a b : Source.Expr} (frame : OpenFrameRule target source world rel k l)
    (hole : Open target source world rel a b) :
    Open target source world rel (k.fill a) (l.fill b) := by
  intro env related n t s held
  have holeNames : RelatedEnv rel (freeNames a ++ freeNames b) env :=
    ⟨related.entries, fun x mem => related.covers x (frame.supports a b x (List.mem_append_left _ mem))⟩
  have frameNames : RelatedEnv rel frame.names env :=
    ⟨related.entries, fun x mem => related.covers x (frame.supports a b x (List.mem_append_right _ mem))⟩
  rw [frame.closeTarget, frame.closeSource]
  exact closed_frame_at (frame.frame env frameNames) (hole env holeNames n t s held)

def open_let_frame {target source : Program} {world : World} {rel : ResultRel}
    {binder : Option String} {k l : Source.Expr} (body : Open target source world rel k l) :
    OpenFrameRule target source world rel (.letRhs binder k) (.letRhs binder l) where
  names := (freeNames k ++ freeNames l).filter (fun x => binder != some x)
  targetFrame env := .letRhs binder (close (side Prod.fst (without binder env)) k)
  sourceFrame env := .letRhs binder (close (side Prod.snd (without binder env)) l)
  supports := by
    intro a b x member
    simp only [Source.Frame.fill, freeNames, List.mem_append, List.mem_filter, bne_iff_ne] at *
    grind
  closeTarget env a := close_let Prod.fst env binder a k
  closeSource env b := close_let Prod.snd env binder b l
  frame env names := let_frame (fun {v w} related => by
    simpa only [close_install] using body (install binder (v, w) env) (related_install names related))

theorem open_let {target source : Program} {world : World} {rel : ResultRel}
    {binder : Option String} {a b k l : Source.Expr}
    (rhs : Open target source world rel a b) (body : Open target source world rel k l) :
    Open target source world rel (.letE binder a k) (.letE binder b l) :=
  open_frame (open_let_frame (binder := binder) body) rhs

private theorem close_result (env : List (String × Source.Result)) (v : Source.Result) :
    close env v.toExpr = v.toExpr := by
  induction env with
  | nil => rfl
  | cons entry rest ih =>
    have unchanged : v.toExpr.subst entry.1 entry.2 = v.toExpr := by
      cases v <;> simp only [Result.toExpr, Expr.subst.eq_17, Expr.subst.eq_18]
    simpa only [close, List.foldl_cons, unchanged] using ih

private theorem close_var_pair {rel : ResultRel} {name : String} {env : Environment}
    (related : RelatedEnv rel [name] env) :
    ∃ v w, rel v w ∧ close (side Prod.fst env) (.var name) = v.toExpr ∧
      close (side Prod.snd env) (.var name) = w.toExpr := by
  induction env with
  | nil => exact False.elim (by simpa using related.covers name (by simp))
  | cons entry tail ih =>
    obtain ⟨x, v, w⟩ := entry
    by_cases equal : name = x
    · refine ⟨v, w, related.entries (x, v, w) (List.mem_cons_self), ?_, ?_⟩
      · simpa only [side, List.map_cons, close, List.foldl_cons, Expr.subst.eq_1, equal, ite_true]
          using close_result (side Prod.fst tail) v
      · simpa only [side, List.map_cons, close, List.foldl_cons, Expr.subst.eq_1, equal, ite_true]
          using close_result (side Prod.snd tail) w
    · have env : RelatedEnv rel [name] tail := ⟨fun entry mem => related.entries entry (List.mem_cons_of_mem _ mem),
        fun y mem => by
          have eq : y = name := List.mem_singleton.mp mem
          subst y
          simpa [equal] using related.covers name (List.mem_cons_self)⟩
      obtain ⟨a, b, h, left, right⟩ := ih env
      exact ⟨a, b, h, by simpa [side, close, Expr.subst.eq_1, equal] using left,
        by simpa [side, close, Expr.subst.eq_1, equal] using right⟩

theorem open_variable {target source : Program} {world : World} {rel : ResultRel} (name : String) :
    Open target source world rel (.var name) (.var name) := by
  intro env related n t s held
  obtain ⟨v, w, results, left, right⟩ := close_var_pair
    (show RelatedEnv rel [name] env from ⟨related.entries, fun x h =>
      related.covers x (by simp [freeNames] at *; exact h)⟩)
  rw [left, right]
  cases n with
  | zero => exact held
  | succ n => exact ⟨held, .inl ⟨v, w, by cases v <;> rfl, by cases w <;> rfl, results⟩⟩

theorem call_frame {target source : Program} {world : World} {rel : ResultRel}
    {name : String} {fnT fnS : Function}
    (lookupT : target name = some fnT) (lookupS : source name = some fnS)
    (bodies : ∀ {v w}, rel v w → Closed target source world rel (fnT.apply v) (fnS.apply w)) :
    FrameRule target source world rel (.callR (.val [.function name])) (.callR (.val [.function name])) := by
  constructor
  intro v w t s related initial
  have dispatch {program : Program} {fn : Function} (found : program name = some fn)
      (arg : Source.Result) (state : Sparse.State) :
      PrimStep (Entry.Allocation.Head program) (callExpr name arg) state (fn.apply arg) state [] :=
    ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.callPS found)))⟩
  exact ⟨_, _, t, s, dispatch lookupT v t, scheduled_step (dispatch lookupS w s), fun n => bodies related n t s initial⟩

private theorem close_call (env : List (String × Source.Result)) (name : String) (arg : Source.Expr) :
    close env (.call (.val [.function name]) arg) = .call (.val [.function name]) (close env arg) := by
  induction env generalizing arg with
  | nil => rfl
  | cons entry rest ih =>
    simpa only [close, List.foldl_cons, Expr.subst.eq_2, Expr.subst.eq_17] using ih (arg.subst entry.1 entry.2)

def open_call_frame {target source : Program} {world : World} {rel : ResultRel} {name : String}
    {fnT fnS : Function}
    (lookupT : target name = some fnT) (lookupS : source name = some fnS)
    (bodies : ∀ {v w}, rel v w → Closed target source world rel (fnT.apply v) (fnS.apply w)) :
    OpenFrameRule target source world rel (.callR (.val [.function name])) (.callR (.val [.function name])) where
  names := []
  targetFrame _ := .callR (.val [.function name])
  sourceFrame _ := .callR (.val [.function name])
  supports := by
    intro a b x mem
    simpa only [Source.Frame.fill, freeNames, List.nil_append, List.append_nil] using mem
  closeTarget env a := close_call (side Prod.fst env) name a
  closeSource env b := close_call (side Prod.snd env) name b
  frame _ _ := call_frame lookupT lookupS bodies

theorem open_call {target source : Program} {world : World} {rel : ResultRel} {name : String}
    {fnT fnS : Function} {a b : Source.Expr}
    (lookupT : target name = some fnT) (lookupS : source name = some fnS)
    (bodies : ∀ {v w}, rel v w → Closed target source world rel (fnT.apply v) (fnS.apply w))
    (arg : Open target source world rel a b) :
    Open target source world rel (.call (.val [.function name]) a) (.call (.val [.function name]) b) :=
  open_frame (open_call_frame lookupT lookupS bodies) arg

theorem open_fill {target source : Program} {world : World} {rel : ResultRel}
    {a b : Source.Expr} {k l : List Source.Frame}
    (frames : OpenFrames target source world rel k l) (hole : Open target source world rel a b) :
    Open target source world rel (Source.fill k a) (Source.fill l b) := by
  induction frames generalizing a b with
  | nil => exact hole
  | cons frame _ ih =>
    obtain ⟨rule⟩ := frame
    exact ih (open_frame rule hole)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
