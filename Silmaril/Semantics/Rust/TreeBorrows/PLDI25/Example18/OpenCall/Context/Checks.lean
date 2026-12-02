module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context

open Source (PrimStep)
open OpenCall (callExpr)

private def identityFn : Function := ⟨"arg", .var "arg"⟩

private def table (name : String) : Option Function :=
  if name = "f" then some identityFn else none

private def scalar (n : Int) : Source.Result := .val [.integer n]

private def shifted : ResultRel :=
  fun v w => ∃ n : Int, v = scalar n ∧ w = scalar (n - 1)

private def shadow : Source.Expr :=
  .letE (some "saved") (.var "saved") (.var "saved")

private def programExpr : Source.Expr :=
  .letE (some "saved") (.call (.val [.function "f"]) (.var "input")) shadow

private def incoming : Environment :=
  [("saved", scalar 7, scalar 6), ("input", scalar 41, scalar 40)]

private theorem identity_apply (v : Source.Result) : identityFn.apply v = v.toExpr := by
  simp [identityFn, Function.apply, Expr.subst.eq_1]

private theorem open_program (world : World) : Open table table world shifted programExpr programExpr := by
  have bodies {v w} (pair : shifted v w) : Closed table table world shifted (identityFn.apply v) (identityFn.apply w) := by
    intro n t s held
    simp only [identity_apply]
    cases n with
    | zero => exact held
    | succ n => exact ⟨held, .inl ⟨v, w, by cases v <;> rfl, by cases w <;> rfl, pair⟩⟩
  have frames : OpenFrames table table world shifted
      [.callR (.val [.function "f"]), .letRhs (some "saved") shadow]
      [.callR (.val [.function "f"]), .letRhs (some "saved") shadow] :=
    .cons ⟨open_call_frame (fnT := identityFn) (fnS := identityFn) rfl rfl bodies⟩
      (.cons ⟨open_let_frame (binder := some "saved") (open_let (open_variable "saved") (open_variable "saved"))⟩ .nil)
  exact open_fill frames (open_variable "input")

private theorem incoming_related : RelatedEnv shifted (freeNames programExpr ++ freeNames programExpr) incoming := by
  constructor
  · intro entry member
    simp only [incoming, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨7, rfl, rfl⟩
    · exact ⟨41, rfl, rfl⟩
  · intro name member
    have names : freeNames programExpr = ["input"] := by simp [programExpr, shadow, freeNames]
    simp only [names] at member
    have eq : name = "input" := by simpa using member
    subst name
    simp [incoming]

private def closedExpr (arg : Source.Result) : Source.Expr :=
  .letE (some "saved") (callExpr "f" arg) shadow

private theorem target_subst : close (side Prod.fst incoming) programExpr = closedExpr (scalar 41) := by
  simp [closedExpr, programExpr, shadow, callExpr, scalar, incoming, close, side, Result.toExpr,
    Expr.subst.eq_1, Expr.subst.eq_2, Expr.subst.eq_13, Expr.subst.eq_17]

private theorem source_subst : close (side Prod.snd incoming) programExpr = closedExpr (scalar 40) := by
  simp [closedExpr, programExpr, shadow, callExpr, scalar, incoming, close, side, Result.toExpr,
    Expr.subst.eq_1, Expr.subst.eq_2, Expr.subst.eq_13, Expr.subst.eq_17]

/-- The source selections follow from open compatibility. A different old
assignment to the let name is masked on both sides, and the pure execution
retains the caller's Reserved ownership and runtime protector. -/
private theorem literal_open_context {rel : ScalarRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {t s : Sparse.State}
    (framed : FramedState rel view owners call tag cell loc (.reserved false) t s) :
    Source.Steps (Entry.Scheduled.Head table) 3 (closedExpr (scalar 41)) t (.val [.integer 41]) t ∧
    ∃ final next, Source.Steps (Entry.Scheduled.Head table) 3 (closedExpr (scalar 40)) s final next ∧
      final.toResult = some (scalar 40) ∧ FramedState rel view owners call tag cell loc (.reserved false) t next := by
  let world := FramedState rel view owners call tag cell loc (.reserved false)
  have sim := open_program world incoming incoming_related 4 t s framed
  rw [target_subst, source_subst] at sim
  let v := scalar 41
  let e₁ : Source.Expr := .letE (some "saved") v.toExpr shadow
  let e₂ : Source.Expr := .letE (some "saved") v.toExpr (.var "saved")
  have one : PrimStep (Entry.Scheduled.Head table) (closedExpr v) t e₁ t [] := by
    refine ⟨[.letRhs (some "saved") shadow], _, _, rfl, ?_,
      .inl (.entry (.openCall (.pure (.callPS (show table "f" = some identityFn from rfl)))))⟩
    simp only [e₁, Source.fill, List.foldl_cons, List.foldl_nil, Source.Frame.fill, identity_apply]
  have two : PrimStep (Entry.Scheduled.Head table) e₁ t e₂ t [] := by
    refine ⟨[], _, _, rfl, ?_,
      .inl (.entry (.openCall (.pure (.letPS (r := v) rfl))))⟩
    simp [e₂, shadow, Source.fill, Expr.bindResult, Expr.subst.eq_13, Expr.subst.eq_1]
  have three : PrimStep (Entry.Scheduled.Head table) e₂ t v.toExpr t [] := by
    refine ⟨[], _, _, rfl, ?_,
      .inl (.entry (.openCall (.pure (.letPS (r := v) rfl))))⟩
    simp [Source.fill, Expr.bindResult, Expr.subst.eq_1]
  obtain ⟨b₁, s₁, first, sim₁⟩ := match_advance sim rfl one
  obtain ⟨b₂, s₂, second, sim₂⟩ := match_advance sim₁ rfl two
  obtain ⟨b₃, s₃, third, sim₃⟩ := match_advance sim₂ rfl three
  refine ⟨⟨_, _, one, _, _, two, _, _, three, rfl, rfl⟩,
    b₃, s₃, ⟨_, _, first, _, _, second, _, _, third, rfl, rfl⟩, ?_, sim₃.1⟩
  rcases sim₃.2 with ⟨u, w, eq, atS, n, eqT, eqS⟩ | impossible
  · cases Option.some.inj (show some v = some u from eq)
    have same : (41 : Int) = n := by simpa [v, scalar] using eqT
    subst n
    simpa [eqS, scalar] using atS
  · cases impossible.1

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
