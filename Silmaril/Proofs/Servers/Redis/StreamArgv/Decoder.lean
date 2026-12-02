module

public import Silmaril.Servers.Redis.StreamArgv.Defs
import Silmaril.Servers.Redis.ListArgv.Thms
import Silmaril.Servers.Redis.StringArgv.Thms
import Init.Data.List.SplitOn.Lemmas

public section

namespace Silmaril.Proofs.Servers.Redis.StreamArgv

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.StreamArgv
open Data.Stream (ID Entry)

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

private theorem decodeArgs_of_ne {name : Name} (h : name ≠ .xtrim) (args : List Bytes)
    (hadd : name = .xadd → decodeAddTrim args = none) :
    decodeArgs name args = (decodeBaseArgs name args).map Request.base := by
  cases name <;> simp_all [decodeArgs]

theorem decode_nontrim (word : Bytes) (args : List Bytes) (h : foldName word ≠ Name.xtrim.token)
    (hadd : foldName word = Name.xadd.token → decodeAddTrim args = none) :
    decode (word :: args) = (decodeBase (word :: args)).map (·.map Request.base) := by
  cases found : baseName? (foldName word) with
  | none => simp [decode, decodeBase, name?, h, found]
  | some name =>
    have token := beq_iff_eq.mp (List.find?_some (p := fun n : Name => foldName word == n.token) found)
    have different : name ≠ .xtrim := fun same => h (same ▸ token)
    simp [decode, decodeBase, name?, h, found, decodeArgs_of_ne different args
      (fun same => hadd (same ▸ token))]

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

private theorem id_not_keyword {word : Bytes} {id : ID} {tag : String}
    (parsed : id? word = some id) (noDash : (0x2d : UInt8) ∉ ListArgv.ascii tag) :
    ¬ ListArgv.Keyword word tag := by
  intro keyword
  obtain ⟨_, ms, seq, splitID, _⟩ := (id_iff ..).mp parsed
  have dash : (0x2d : UInt8) ∈ word := by
    by_contra absent
    rw [List.splitOn_eq_singleton absent] at splitID
    simp at splitID
  apply noDash
  rw [← keyword]
  exact List.mem_map.mpr ⟨0x2d, dash, rfl⟩

theorem decode_plainXadd {word key token : Bytes} {args : List Bytes} {id : ID}
    (name : foldName word = Name.xadd.token) (parsed : id? token = some id) :
    decode (word :: key :: token :: args) =
      some ((decodeBaseArgs .xadd (key :: token :: args)).map Request.base) := by
  have maxlen := id_not_keyword parsed (tag := "MAXLEN") (by decide)
  have minid := id_not_keyword parsed (tag := "MINID") (by decide)
  rw [decode, (name_iff ..).mpr name]
  cases args with
  | nil => rfl
  | cons first rest =>
    cases rest <;> simp [decodeArgs, decodeAddTrim, maxlen, minid]

private theorem readRange_sound {key lo hi : Bytes} {opts : List Bytes} {rev : Bool} {request : Data.Stream.Command}
    (h : readRange key lo hi opts rev = .ok request) :
    ∃ start stop count, bound? lo = some start ∧ bound? hi = some stop ∧ readCount opts = .ok count ∧
      request = (if rev then .xrevrange key stop start count else .xrange key start stop count) := by
  cases loRead : bound? lo <;> cases hiRead : bound? hi <;> cases countRead : readCount opts <;>
    simp [readRange, loRead, hiRead, countRead, require, Option.elim, bind, Except.bind, pure,
      Except.pure] at h
  exact ⟨_, _, _, rfl, rfl, rfl, h.symm⟩

private theorem readEntry_iff {word : Bytes} {payload : List Bytes} {entry : Entry} :
    readEntry word payload = .ok entry ↔ Grammar.EntryArguments word payload entry := by
  constructor
  · intro h
    cases idRead : id? word <;> simp [readEntry, idRead, require, Option.elim, bind, Except.bind] at h
    split at h
    · rename_i field value rest
      cases pairs : StringArgv.Internal.readPairs rest [] <;> simp [pairs] at h
      split at h
      · cases h
      · rename_i within
        cases h
        exact .entry idRead (StringArgv.pairs_iff.mp pairs) (Nat.le_of_not_gt within)
    · cases h
  · intro h
    cases h with
    | entry idRead pairs within =>
      simp [readEntry, idRead, StringArgv.pairs_iff.mpr pairs, Nat.not_lt_of_ge within,
        require, Option.elim, bind, Except.bind]

private theorem decodeBaseArgs_sound {name : Name} {args : List Bytes} {request : Data.Stream.Command}
    (h : decodeBaseArgs name args = .ok request) : Grammar.BaseArguments name args request := by
  unfold decodeBaseArgs at h
  split at h
  · rename_i key word field value rest
    cases parsed : readEntry word (field :: value :: rest) <;> simp [Except.map, parsed] at h
    subst request
    cases readEntry_iff.mp parsed with
    | entry idRead pairs within => exact .xadd idRead pairs within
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
    simp [decodeBaseArgs, readEntry_iff.mpr (.entry idRead pairs within), Except.map]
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

private theorem readMaxLen_iff {word : Bytes} {maxlen : Nat} :
    readMaxLen word = .ok maxlen ↔
      ∃ count, ListArgv.Grammar.Signed word count ∧ 0 ≤ count ∧ count.toNat = maxlen := by
  simp only [← ListArgv.signed_iff]
  cases parsed : ListArgv.signed? word with
  | none => simp [readMaxLen, parsed, require, Option.elim, bind, Except.bind]
  | some count =>
    by_cases nonnegative : 0 ≤ count <;>
      simp [readMaxLen, parsed, require, Option.elim, bind, Except.bind, pure, Except.pure,
        nonnegative]

private theorem keyword_not_maxlen {tag : Bytes} (minid : ListArgv.Keyword tag "MINID") :
    ¬ ListArgv.Keyword tag "MAXLEN" := fun h =>
  (by decide : ListArgv.ascii "MAXLEN" ≠ ListArgv.ascii "MINID") (h.symm.trans minid)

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
      cases count : readMaxLen word <;> simp [count, pure, Except.pure] at h
      subst request
      obtain ⟨_, signed, nonnegative, rfl⟩ := readMaxLen_iff.mp count
      exact .xtrimMaxLen maxlen exactForm signed nonnegative
    · split at h
      · rename_i minid
        cases cutoff : id? word <;> simp [require, cutoff, Option.elim, pure, Except.pure] at h
        subst request
        exact .xtrimMinID minid exactForm cutoff
      · cases h

private theorem splitAddThreshold_sound (first second : Bytes) (rest : List Bytes) :
    ∃ thresholdArgs, Grammar.ExactThreshold thresholdArgs (splitAddThreshold first second rest).1 ∧
      first :: second :: rest = thresholdArgs ++ (splitAddThreshold first second rest).2 := by
  by_cases exactMarker : first = ListArgv.ascii "="
  · subst first
    exact ⟨[ListArgv.ascii "=", second], .inr rfl, rfl⟩
  · refine ⟨[first], .inl ?_, ?_⟩ <;> simp [splitAddThreshold, exactMarker]

private theorem readAddEntry_sound {args : List Bytes} {entry : Entry}
    (h : readAddEntry args = .ok entry) :
    ∃ word payload, args = word :: payload ∧ Grammar.EntryArguments word payload entry := by
  cases args with
  | nil => cases h
  | cons word payload => exact ⟨word, payload, rfl, readEntry_iff.mp h⟩

private theorem decodeAddTrim_sound {args : List Bytes} {request : Request}
    (h : decodeAddTrim args = some (.ok request)) : Grammar.Arguments .xadd args request := by
  unfold decodeAddTrim at h
  split at h
  · rename_i key tag first second rest
    obtain ⟨thresholdArgs, threshold, form⟩ := splitAddThreshold_sound first second rest
    cases split : splitAddThreshold first second rest with
    | mk word entryArgs =>
      simp only [split] at h threshold form
      split at h
      · rename_i maxlen
        cases count : readMaxLen word <;> cases entry : readAddEntry entryArgs <;>
          simp [count, entry, bind, Except.bind, pure, Except.pure] at h
        subst request
        obtain ⟨_, signed, nonnegative, rfl⟩ := readMaxLen_iff.mp count
        obtain ⟨id, payload, rfl, parsed⟩ := readAddEntry_sound entry
        rw [form]
        exact .xaddMaxLen maxlen threshold signed nonnegative parsed
      · split at h
        · rename_i minid
          cases cutoff : id? word <;> cases entry : readAddEntry entryArgs <;>
            simp [cutoff, entry, require, Option.elim, bind, Except.bind, pure, Except.pure] at h
          subst request
          obtain ⟨id, payload, rfl, parsed⟩ := readAddEntry_sound entry
          rw [form]
          exact .xaddMinID minid threshold cutoff parsed
        · cases h
  · cases h

private theorem decodeArgs_sound {name : Name} {args : List Bytes} {request : Request}
    (h : decodeArgs name args = .ok request) : Grammar.Arguments name args request := by
  unfold decodeArgs at h
  split at h
  · exact readTrim_sound h
  · cases h
  · cases selected : decodeAddTrim args with
    | none =>
      cases base : decodeBaseArgs .xadd args <;> simp [selected, Except.map, base] at h
      subst request
      exact .base (decodeBaseArgs_sound base)
    | some result =>
      exact decodeAddTrim_sound (by simpa [selected] using h)
  · cases base : decodeBaseArgs name args <;> simp [Except.map, base] at h
    subst request
    exact .base (decodeBaseArgs_sound base)

private theorem decodeArgs_complete {name : Name} {args : List Bytes} {request : Request}
    (h : Grammar.Arguments name args request) : decodeArgs name args = .ok request := by
  cases h with
  | base parsed =>
    have different : name ≠ .xtrim := by cases parsed <;> decide
    have unselected : name = .xadd → decodeAddTrim args = none := by
      intro same
      subst name
      cases parsed with
      | xadd idRead =>
        simp [decodeAddTrim, id_not_keyword idRead (tag := "MAXLEN") (by decide),
          id_not_keyword idRead (tag := "MINID") (by decide)]
    rw [decodeArgs_of_ne different args unselected, decodeBaseArgs_complete parsed]
    rfl
  | xtrimMaxLen maxlen form signed nonnegative =>
    have count := readMaxLen_iff.mpr ⟨_, signed, nonnegative, rfl⟩
    rcases form with rfl | rfl <;>
      simp [decodeArgs, readTrim, readTrimThreshold, maxlen, count, bind, Except.bind, pure, Except.pure]
  | xtrimMinID minid form cutoff =>
    rcases form with rfl | rfl <;>
      simp [decodeArgs, readTrim, readTrimThreshold, minid, keyword_not_maxlen minid, cutoff,
        require, Option.elim, bind, Except.bind, pure, Except.pure]
  | @xaddMaxLen key tag threshold word count id payload entry maxlen form signed nonnegative parsed =>
    have countRead := readMaxLen_iff.mpr ⟨_, signed, nonnegative, rfl⟩
    have entryRead := readEntry_iff.mpr parsed
    have nonMarker : word ≠ ListArgv.ascii "=" := fun same => by
      rw [same] at countRead
      cases countRead
    cases parsed
    rcases form with rfl | rfl <;>
      simp [decodeArgs, decodeAddTrim, splitAddThreshold, nonMarker, maxlen,
        readAddEntry, countRead, entryRead, bind, Except.bind, pure, Except.pure]
  | @xaddMinID key tag threshold word cutoffID id payload entry minid form cutoff parsed =>
    have entryRead := readEntry_iff.mpr parsed
    have nonMarker : word ≠ ListArgv.ascii "=" := fun same =>
      id_not_keyword cutoff (tag := "=") (by decide) (same ▸ rfl)
    cases parsed
    rcases form with rfl | rfl <;>
      simp [decodeArgs, decodeAddTrim, splitAddThreshold, nonMarker, minid,
        keyword_not_maxlen minid, readAddEntry, cutoff, entryRead, require, Option.elim,
        bind, Except.bind, pure, Except.pure]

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
