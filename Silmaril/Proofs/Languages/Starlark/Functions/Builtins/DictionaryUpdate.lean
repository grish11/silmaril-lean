module

public import Silmaril.Languages.Starlark.Functions.Builtins.DictionaryUpdate.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions (Actual)
open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration (Cursor acquireIterator enterIterator restoreIterators)

private theorem write_eq {state : State} {address : Address} {key value : Value} {out : Outcome Unit}
    (ran : UpdateWrites state address key value out) : writeDict address key value state = out := by
  cases ran with
  | dangling read => simp [writeDict, editCell, getCell, read, bind, EStateM.bind]
  | frozen read => simp [writeDict, editCell, getCell, read, bind, EStateM.bind]
  | active read active => simp [writeDict, editCell, getCell, read, active, bind, EStateM.bind]
  | @wrongKind contents read idle wrong =>
    cases contents <;> first
    | exact (wrong _ rfl).elim
    | simp [writeDict, editCell, getCell, read, idle, bind, EStateM.bind]
  | invalidKey read idle encoded =>
    simp [writeDict, editCell, getCell, read, idle, encoded, bind, EStateM.bind, Except.bind]
  | stored read idle encoded =>
    simp [writeDict, editCell, getCell, read, idle, encoded, bind, EStateM.bind, Except.bind, pure,
      Except.pure, Contents.sameMutableKind]

theorem updateWrites_iff_writeDict (state : State) (address : Address) (key value : Value) (out : Outcome Unit) :
    UpdateWrites state address key value out ↔ writeDict address key value state = out := by
  refine ⟨write_eq, fun equal => ?_⟩
  rw [← equal]
  have exactWrite (out : Outcome Unit) (ran : UpdateWrites state address key value out) := write_eq ran ▸ ran
  cases read : state.heap[address]? with
  | none => exact exactWrite _ (.dangling read)
  | some cell =>
    obtain ⟨contents, frozen⟩ := cell
    cases frozen with
    | true => exact exactWrite _ (.frozen read)
    | false =>
      by_cases active : address ∈ state.iterators
      · exact exactWrite _ (.active read active)
      · cases contents with
        | dict rows =>
          cases encoded : state.keyOf key with
          | error => exact exactWrite _ (.invalidKey read active encoded)
          | ok => exact exactWrite _ (.stored read active encoded)
        | _ => exact exactWrite _ (.wrongKind read active (by intro _ equal; cases equal))

private theorem rows_eq {address : Address} {state : State} {rows : List (Value × Value)} {out : Outcome Unit}
    (ran : UpdateRows address state rows out) : writeUpdateRows address rows state = out := by
  induction ran with
  | done => rfl
  | failed write => simp [writeUpdateRows, bind, EStateM.bind, write_eq write]
  | next write _ ih => simp [writeUpdateRows, bind, EStateM.bind, write_eq write, ih]

private theorem rows_run (address : Address) (state : State) (rows : List (Value × Value)) :
    UpdateRows address state rows (writeUpdateRows address rows state) := by
  induction rows generalizing state with
  | nil => exact .done
  | cons row rest ih =>
    obtain ⟨key, value⟩ := row
    simp only [writeUpdateRows, bind, EStateM.bind]
    cases wrote : writeDict address key value state with
    | error error reached => exact .failed ((updateWrites_iff_writeDict ..).mpr wrote)
    | ok result reached => cases result; exact .next ((updateWrites_iff_writeDict ..).mpr wrote) (ih reached)

private theorem keywords_eq {address : Address} {state : State} {keywords : List (String × Value)}
    {out : Outcome Value} (ran : UpdateKeywords address state keywords out) :
    updateKeywords address keywords state = out := by
  cases ran with
  | writeError wrote => simp [updateKeywords, bind, EStateM.bind, rows_eq wrote]
  | duplicate wrote repeated =>
    simp [updateKeywords, bind, EStateM.bind, rows_eq wrote, repeated]; rfl
  | done wrote noRepeat => simp [updateKeywords, bind, EStateM.bind, rows_eq wrote, noRepeat]; rfl

private theorem keywords_run (address : Address) (state : State) (keywords : List (String × Value)) :
    UpdateKeywords address state keywords (updateKeywords address keywords state) := by
  have wrote := rows_run address state (keywords.map fun (name, value) => (.string name, value))
  simp only [updateKeywords, bind, EStateM.bind]
  cases writes : writeUpdateRows address (keywords.map fun (name, value) => (.string name, value)) state with
  | error error reached => exact .writeError (writes ▸ wrote)
  | ok result reached =>
    cases result
    cases repeated : repeatedUpdateKeyword [] (keywords.map Prod.fst) with
    | none => exact .done (writes ▸ wrote) repeated
    | some => exact .duplicate (writes ▸ wrote) repeated

private theorem pair_eq {state : State} {index : Nat} {pair : Value}
    {out : Outcome (Option Address × (Value × Value))} (ran : UpdatePairReads state index pair out) :
    readUpdatePair index pair state = out := by
  cases ran with
  | invalid read => simp [readUpdatePair, read]
  | readError notIterable read => simp [readUpdatePair, read, notIterable]
  | length read fields => simp [readUpdatePair, read, fields]
  | fields read fields => simp [readUpdatePair, read, fields]

private theorem pair_run (state : State) (index : Nat) (pair : Value) :
    UpdatePairReads state index pair (readUpdatePair index pair state) := by
  unfold readUpdatePair
  cases read : acquireIterator pair state with
  | error error reached =>
    by_cases invalid : error = .notIterable
    · subst error; exact .invalid read
    · simp only [ite_eq_right invalid]; exact .readError invalid read
  | ok acquired reached =>
    obtain ⟨guard, cursor⟩ := acquired
    change UpdatePairReads state index pair (match updatePairFields cursor with
      | some fields => .ok (guard, fields) reached
      | none => .error (.dictionaryUpdatePairLength index cursor.remaining) reached)
    cases fields : updatePairFields cursor with
    | none => exact .length read fields
    | some row => cases row; exact .fields read fields

private theorem pairs_eq {address : Address} {keywords : List (String × Value)} {cursor : Cursor}
    {index : Nat} {state : State} {out : Outcome Value} (ran : UpdatePairs address keywords cursor index state out) :
    updatePairCursor address keywords cursor index state = out := by
  induction ran with
  | done exhausted keywords => rw [updatePairCursor, exhausted]; exact keywords_eq keywords
  | pairError step read => rw [updatePairCursor, step]; simp [Outcome.resume, pair_eq read]
  | writeError step read write => rw [updatePairCursor, step]; simp [Outcome.resume, pair_eq read, write_eq write]
  | next step read write _ ih =>
    rw [updatePairCursor, step]; simp [Outcome.resume, pair_eq read, write_eq write, ih]

private theorem pairs_run (address : Address) (keywords : List (String × Value)) (cursor : Cursor)
    (index : Nat) (state : State) : UpdatePairs address keywords cursor index state
      (updatePairCursor address keywords cursor index state) := by
  rw [updatePairCursor]
  cases step : cursor.advance with
  | none => exact .done step (keywords_run ..)
  | some item =>
    obtain ⟨pair, rest⟩ := item
    have read := pair_run state index pair
    cases observed : readUpdatePair index pair state with
    | error error reached =>
      simpa only [Outcome.resume, observed] using
        (UpdatePairs.pairError (address := address) (keywords := keywords) step (observed ▸ read))
    | ok acquired reached =>
      obtain ⟨guard, key, value⟩ := acquired
      simp only [Outcome.resume, observed]
      cases wrote : writeDict address key value (enterIterator reached guard) with
      | error error stopped => exact .writeError step (observed ▸ read) ((updateWrites_iff_writeDict ..).mpr wrote)
      | ok result next =>
        cases result
        exact .next step (observed ▸ read) ((updateWrites_iff_writeDict ..).mpr wrote)
          (pairs_run address keywords rest (index + 1) next)
termination_by cursor.remaining
decreasing_by exact Cursor.advance_decreases step

private theorem iterable_eq (address : Address) (source : Value) (keywords : List (String × Value))
    (notMapping : ∀ mapping, source ≠ .dict mapping) :
    updateAt address (some source) keywords = updateIterable address source keywords := by
  cases source <;> first | exact (notMapping _ rfl).elim | rfl

private theorem sources_eq {address : Address} {state : State} {keywords : List (String × Value)}
    {source : Option Value} {out : Outcome Value} (ran : UpdateSources address state keywords source out) :
    updateAt address source keywords state = out := by
  cases ran with
  | keywords ran => exact keywords_eq ran
  | mappingReadError read => simp [updateAt, bind, EStateM.bind, read]
  | mappingWriteError read wrote => simp [updateAt, bind, EStateM.bind, read, rows_eq wrote]
  | mapping read wrote words => simp [updateAt, bind, EStateM.bind, read, rows_eq wrote, keywords_eq words]
  | invalid notMapping read => simp [iterable_eq _ _ _ notMapping, updateIterable, read]
  | iteratorError notMapping valid read => simp [iterable_eq _ _ _ notMapping, updateIterable, read, valid]
  | pairs notMapping read ran => simp [iterable_eq _ _ _ notMapping, updateIterable, read, pairs_eq ran]

private theorem iterable_run (address : Address) (state : State) (source : Value)
    (keywords : List (String × Value)) (notMapping : ∀ mapping, source ≠ .dict mapping) :
    UpdateSources address state keywords (some source) (updateAt address (some source) keywords state) := by
  rw [iterable_eq _ _ _ notMapping, updateIterable]
  cases read : acquireIterator source state with
  | error error reached =>
    by_cases invalid : error = .notIterable
    · subst error; exact .invalid notMapping read
    · simp only [ite_eq_right invalid]; exact .iteratorError notMapping invalid read
  | ok acquired reached =>
    obtain ⟨guard, cursor⟩ := acquired
    exact .pairs notMapping read (pairs_run ..)

private theorem sources_run (address : Address) (state : State) (source : Option Value)
    (keywords : List (String × Value)) :
    UpdateSources address state keywords source (updateAt address source keywords state) := by
  cases source with
  | none => exact .keywords (keywords_run ..)
  | some value =>
    cases value
    case dict mapping =>
      simp only [updateAt, bind, EStateM.bind]
      cases read : dictEntries mapping state with
      | error error reached => exact .mappingReadError read
      | ok rows reached =>
        have wrote := rows_run address reached (rows.map fun row => (row.key, row.value))
        cases writes : writeUpdateRows address (rows.map fun row => (row.key, row.value)) reached with
        | error error stopped =>
          simpa only [writes] using
            (UpdateSources.mappingWriteError (address := address) (keywords := keywords) read (writes ▸ wrote))
        | ok result next =>
          cases result
          simpa only [writes] using
            (UpdateSources.mapping read (writes ▸ wrote) (keywords_run address next keywords))
    all_goals exact iterable_run address state _ keywords (by intro _ equal; cases equal)

theorem dictUpdates_iff_updateCall (address : Address) (state : State) (actual : Actual) (out : Outcome Value) :
    DictUpdates address state actual out ↔ updateCall address actual state = out := by
  constructor
  · intro ran
    cases ran with
    | none ran | one ran => exact sources_eq ran
    | extra => rfl
  · intro equal
    rw [← equal]
    obtain ⟨positional, keywords⟩ := actual
    rcases positional with _ | ⟨source, _ | ⟨second, rest⟩⟩
    · exact .none (sources_run ..)
    · exact .one (sources_run ..)
    · exact .extra

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
