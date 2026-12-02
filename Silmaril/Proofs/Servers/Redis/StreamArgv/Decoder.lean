module

public import Silmaril.Servers.Redis.StreamArgv.Defs
import Silmaril.Servers.Redis.ListArgv.Thms
import Silmaril.Servers.Redis.StringArgv.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.StreamArgv

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.StreamArgv
open Data.Stream (ID)

theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token := by
  constructor
  · intro h
    by_cases trim : word = Name.xtrim.token
    · have selected : Name.xtrim = name := by simpa [name?, trim] using h
      exact trim.trans (congrArg Name.token selected)
    · have found : baseName? word = some name := by simpa [name?, trim] using h
      exact beq_iff_eq.mp (List.find?_some (p := fun n : Name => word == n.token) found)
  · intro h
    rw [h]
    cases name <;> rfl

private theorem decodeArgs_of_ne {name : Name} (h : name ≠ .xtrim) (args : List Bytes) :
    decodeArgs name args = (decodeBaseArgs name args).map Request.base := by
  cases name <;> simp_all [decodeArgs]

theorem decode_nontrim (word : Bytes) (args : List Bytes) (h : foldName word ≠ Name.xtrim.token) :
    decode (word :: args) = (decodeBase (word :: args)).map (·.map Request.base) := by
  cases found : baseName? (foldName word) with
  | none => simp [decode, decodeBase, name?, h, found]
  | some name =>
    have token := beq_iff_eq.mp (List.find?_some (p := fun n : Name => foldName word == n.token) found)
    have different : name ≠ .xtrim := fun same => h (same ▸ token)
    simp [decode, decodeBase, name?, h, found, decodeArgs_of_ne different]

theorem component_iff (word : Bytes) (value : UInt64) :
    component? word = some value ↔ Grammar.Component word value := by
  constructor
  · intro h
    unfold component? at h
    split at h
    · rename_i valid
      dsimp only at h
      split at h
      · rename_i fits
        cases h
        exact ⟨_, ⟨valid.2.1, valid.2.2.1, List.all_eq_true.mp valid.2.2.2, rfl⟩,
          valid.1, fits, rfl⟩
      · cases h
    · cases h
  · rintro ⟨_, ⟨nonempty, zeros, digits, rfl⟩, length, fits, rfl⟩
    rw [component?, ite_eq_left ⟨length, nonempty, zeros, List.all_eq_true.mpr digits⟩, ite_eq_left fits]

theorem id_iff (word : Bytes) (id : ID) : id? word = some id ↔
    word.length ≤ 41 ∧ ∃ ms seq, word.splitOn 0x2d = [ms, seq] ∧
      Grammar.Component ms id.ms ∧ Grammar.Component seq id.seq := by
  by_cases length : word.length ≤ 41
  · have bounded : (word.drop 41).isEmpty :=
      List.isEmpty_iff.mpr (List.drop_eq_nil_iff.mpr length)
    rw [id?, ite_eq_left bounded, and_iff_right length]
    constructor
    · intro h
      split at h
      · rename_i ms seq parts
        cases hm : component? ms <;> cases hs : component? seq <;>
          simp [hm, hs, bind, Option.bind, pure] at h
        subst id
        exact ⟨ms, seq, parts, (component_iff ..).mp hm, (component_iff ..).mp hs⟩
      · cases h
    · rintro ⟨ms, seq, parts, hm, hs⟩
      cases id
      simp [parts, (component_iff ..).mpr hm, (component_iff ..).mpr hs, bind, Option.bind, pure]
  · have unbounded : ¬ (word.drop 41).isEmpty :=
      fun h => length (List.drop_eq_nil_iff.mp (List.isEmpty_iff.mp h))
    simp [id?, unbounded, length]

private theorem readRange_sound {key lo hi : Bytes} {opts : List Bytes} {rev : Bool} {request : Data.Stream.Command}
    (h : readRange key lo hi opts rev = .ok request) :
    ∃ start stop count, bound? lo = some start ∧ bound? hi = some stop ∧ readCount opts = .ok count ∧
      request = (if rev then .xrevrange key stop start count else .xrange key start stop count) := by
  cases loRead : bound? lo <;> cases hiRead : bound? hi <;> cases countRead : readCount opts <;>
    simp [readRange, loRead, hiRead, countRead, require, Option.elim, bind, Except.bind, pure,
      Except.pure] at h
  exact ⟨_, _, _, rfl, rfl, rfl, h.symm⟩

private theorem decodeBaseArgs_sound {name : Name} {args : List Bytes} {request : Data.Stream.Command}
    (h : decodeBaseArgs name args = .ok request) : Grammar.BaseArguments name args request := by
  unfold decodeBaseArgs at h
  split at h
  · rename_i key word field value rest
    cases pairs : StringArgv.Internal.readPairs rest [] <;> cases idRead : id? word <;>
      simp [pairs, idRead, require, Option.elim, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i within
      cases h
      exact .xadd idRead (StringArgv.pairs_iff.mp pairs) (Nat.le_of_not_gt within)
  · cases h; exact .xlen
  · rename_i key word rest
    cases idRead : id? word <;> cases ids : rest.mapM id? <;>
      simp [idRead, ids, require, Option.elim, bind, Except.bind, pure, Except.pure] at h
    cases h
    exact .xdel idRead ids
  · obtain ⟨_, _, _, lo, hi, count, rfl⟩ := readRange_sound h
    exact .xrange lo hi count
  · obtain ⟨_, _, _, lo, hi, count, rfl⟩ := readRange_sound h
    exact .xrevrange lo hi count
  · cases h

private theorem decodeBaseArgs_complete {name : Name} {args : List Bytes} {request : Data.Stream.Command}
    (h : Grammar.BaseArguments name args request) : decodeBaseArgs name args = .ok request := by
  cases h with
  | xadd idRead pairs within =>
    simp [decodeBaseArgs, idRead, StringArgv.pairs_iff.mpr pairs, Nat.not_lt_of_ge within,
      require, Option.elim, bind, Except.bind]
  | _ => simp [decodeBaseArgs, readRange, *, require, Option.elim, bind, Except.bind, pure, Except.pure]

private theorem readTrimThreshold_sound {args : List Bytes} {word : Bytes}
    (h : readTrimThreshold args = .ok word) : Grammar.ExactThreshold args word := by
  unfold readTrimThreshold at h
  split at h
  · cases h
    exact .inl rfl
  · split at h
    · rename_i marker
      cases h
      exact .inr (by rw [marker])
    · cases h
  · cases h

private theorem readTrim_sound {key tag : Bytes} {args : List Bytes} {request : Request}
    (h : readTrim key tag args = .ok request) :
    Grammar.Arguments .xtrim (key :: tag :: args) request := by
  cases threshold : readTrimThreshold args with
  | error reason => simp [readTrim, threshold, bind, Except.bind] at h
  | ok word =>
    have exactForm := readTrimThreshold_sound threshold
    simp only [readTrim, threshold, bind, Except.bind] at h
    split at h
    · rename_i maxlen
      cases count : ListArgv.signed? word with
      | none => simp [require, count, Option.elim] at h
      | some n =>
        simp only [require, count, Option.elim] at h
        split at h
        · rename_i nonnegative
          cases h
          exact .xtrimMaxLen maxlen exactForm ((ListArgv.signed_iff ..).mp count) nonnegative
        · cases h
    · split at h
      · rename_i minid
        cases cutoff : id? word <;> simp [require, cutoff, Option.elim, pure, Except.pure] at h
        subst request
        exact .xtrimMinID minid exactForm cutoff
      · cases h

private theorem decodeArgs_sound {name : Name} {args : List Bytes} {request : Request}
    (h : decodeArgs name args = .ok request) : Grammar.Arguments name args request := by
  unfold decodeArgs at h
  split at h
  · exact readTrim_sound h
  · cases h
  · cases base : decodeBaseArgs name args <;> simp [Except.map, base] at h
    subst request
    exact .base (decodeBaseArgs_sound base)

private theorem decodeArgs_complete {name : Name} {args : List Bytes} {request : Request}
    (h : Grammar.Arguments name args request) : decodeArgs name args = .ok request := by
  cases h with
  | base parsed =>
    have different : name ≠ .xtrim := by cases parsed <;> decide
    simp [decodeArgs_of_ne different, decodeBaseArgs_complete parsed, Except.map]
  | xtrimMaxLen maxlen form signed nonnegative =>
    have count := (ListArgv.signed_iff ..).mpr signed
    rcases form with rfl | rfl <;>
      simp [decodeArgs, readTrim, readTrimThreshold, maxlen, count, nonnegative,
        require, Option.elim, bind, Except.bind, pure, Except.pure]
  | xtrimMinID minid form cutoff =>
    have notMax : ¬ ListArgv.Keyword _ "MAXLEN" := fun h => by
      have impossible := h.symm.trans minid
      exact (by decide : ListArgv.ascii "MAXLEN" ≠ ListArgv.ascii "MINID") impossible
    rcases form with rfl | rfl <;>
      simp [decodeArgs, readTrim, readTrimThreshold, minid, notMax, cutoff,
        require, Option.elim, bind, Except.bind, pure, Except.pure]

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = some (.ok request) ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => intro h; cases h
    | cons word args =>
      cases selected : name? (foldName word) with
      | none => simp [decode, selected]
      | some name =>
        intro h
        exact .command ((name_iff ..).mp selected)
          (decodeArgs_sound (by simpa [decode, selected] using h))
  · rintro ⟨token, parsed⟩
    simp [decode, (name_iff ..).mpr token, decodeArgs_complete parsed]

end Silmaril.Proofs.Servers.Redis.StreamArgv
