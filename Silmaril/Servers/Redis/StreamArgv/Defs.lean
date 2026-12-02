module

public import Silmaril.Servers.Redis.Data.Stream.AddMinID.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs
public import Silmaril.Servers.Redis.StringArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.StreamArgv

open Data.Stream (ID Bound Entry)
open ListArgv (Keyword ascii signed?)

inductive Name where
  | xadd | xlen | xdel | xrange | xrevrange | xtrim
  deriving DecidableEq, Repr

def Name.token : Name → Bytes
  | .xadd => ascii "XADD"
  | .xlen => ascii "XLEN"
  | .xdel => ascii "XDEL"
  | .xrange => ascii "XRANGE"
  | .xrevrange => ascii "XREVRANGE"
  | .xtrim => ascii "XTRIM"

def baseName? (word : Bytes) : Option Name :=
  ([.xadd, .xlen, .xdel, .xrange, .xrevrange] : List Name).find? (fun name => word == name.token)

def name? (word : Bytes) : Option Name :=
  if word = Name.xtrim.token then some .xtrim else baseName? word

/-- The stream requests in the unclocked byte profile. -/
inductive Request where
  | base (command : Data.Stream.Command)
  | xtrimMaxLen (key : Key) (maxlen : Nat)
  | xtrimMinID (key : Key) (cutoff : ID)
  | xaddMaxLen (key : Key) (maxlen : Nat) (entry : Entry)
  | xaddMinID (key : Key) (cutoff : ID) (entry : Entry)
  deriving DecidableEq, Repr

/-- The selected explicit-ID and trim handlers do not read time. -/
def Request.step (store : Data.Store) : Request → Data.Response × Data.Store
  | .base command => Data.Stream.step store command
  | .xtrimMaxLen key maxlen => Data.Stream.Trim.step 0 store (.xtrimMaxLen key maxlen)
  | .xtrimMinID key cutoff => Data.Stream.TrimMinID.step 0 store (.xtrimMinID key cutoff)
  | .xaddMaxLen key maxlen entry => Data.Stream.AddMaxLen.step 0 store (.xaddMaxLen key maxlen entry)
  | .xaddMinID key cutoff entry => Data.Stream.AddMinID.step 0 store (.xaddMinID key cutoff entry)

inductive Error where
  | wrongArity (name : Name)
  | invalidID
  | entryTooLarge
  | rangeOptions
  | rangeInteger
  | trimOptions
  | trimInteger
  | trimNegative
  deriving DecidableEq, Repr

/-- Read one canonical unsigned 64-bit decimal component before converting to UInt64. -/
def component? (word : Bytes) : Option UInt64 :=
  if word.length ≤ 20 ∧ word ≠ [] ∧
      (word.head? = some 0x30 → word.length = 1) ∧ word.all Resp.Grammar.isDigit then
    let value := Resp.Grammar.decimalValue word
    if value < UInt64.size then some (UInt64.ofNat value) else none
  else none

/-- The longest full spelling uses two 20-digit components and one separator. -/
def id? (word : Bytes) : Option ID :=
  if (word.drop 41).isEmpty then do
    let [ms, seq] := word.splitOn 0x2d | none
    return ⟨← component? ms, ← component? seq⟩
  else none

/-- The sentinels only occur in ranges. A numeric endpoint is inclusive and complete. -/
def bound? (word : Bytes) : Option Bound :=
  if word = ascii "-" then some .minimum
  else if word = ascii "+" then some .maximum
  else (id? word).map fun id => .id id false

def payloadSize (args : List Bytes) : Nat :=
  args.foldl (fun size arg => size + arg.length) 0

def maxEntryBytes : Nat := 1024 * 1024 * 1024

def require {α : Type} (reason : Error) (result : Option α) : Except Error α :=
  result.elim (.error reason) .ok

def readCount : List Bytes → Except Error (Option Int)
  | [] => .ok none
  | [tag, count] =>
    if Keyword tag "COUNT" then require .rangeInteger ((signed? count).map some)
    else .error .rangeOptions
  | _ => .error .rangeOptions

def readRange (key lo hi : Bytes) (options : List Bytes) (reverse : Bool) : Except Error Data.Stream.Command := do
  let start ← require .invalidID (bound? lo)
  let stop ← require .invalidID (bound? hi)
  let count ← readCount options
  return if reverse then .xrevrange key stop start count else .xrange key start stop count

def readEntry (word : Bytes) (payload : List Bytes) : Except Error Entry := do
  let id ← require .invalidID (id? word)
  let field :: value :: rest := payload | .error (.wrongArity .xadd)
  let fields ← require (.wrongArity .xadd) (StringArgv.Internal.readPairs rest [])
  if payloadSize payload > maxEntryBytes then .error .entryTooLarge
  else .ok ⟨id, (field, value), fields⟩

def decodeBaseArgs : Name → List Bytes → Except Error Data.Stream.Command
  | .xadd, key :: word :: field :: value :: rest =>
    (readEntry word (field :: value :: rest)).map fun entry => .xadd key entry false
  | .xlen, [key] => .ok (.xlen key)
  | .xdel, key :: word :: rest => do
    let id ← require .invalidID (id? word)
    let ids ← require .invalidID (rest.mapM id?)
    return .xdel key id ids
  | .xrange, key :: lo :: hi :: opts => readRange key lo hi opts false
  | .xrevrange, key :: hi :: lo :: opts => readRange key lo hi opts true
  | name, _ => .error (.wrongArity name)

def readTrimThreshold : List Bytes → Except Error Bytes
  | [word] => .ok word
  | [marker, word] => if marker = ascii "=" then .ok word else .error .trimOptions
  | _ => .error .trimOptions

def readMaxLen (word : Bytes) : Except Error Nat := do
  let count ← require .trimInteger (signed? word)
  if 0 ≤ count then return count.toNat else .error .trimNegative

def readTrim (key tag : Bytes) (threshold : List Bytes) : Except Error Request := do
  let word ← readTrimThreshold threshold
  if Keyword tag "MAXLEN" then
    return .xtrimMaxLen key (← readMaxLen word)
  else if Keyword tag "MINID" then
    return .xtrimMinID key (← require .invalidID (id? word))
  else .error .trimOptions

/-- An exact marker consumes a token only when a threshold follows it. -/
def splitAddThreshold (first second : Bytes) (rest : List Bytes) : Bytes × List Bytes :=
  if first = ascii "=" then (second, rest) else (first, second :: rest)

def readAddEntry : List Bytes → Except Error Entry
  | word :: payload => readEntry word payload
  | [] => .error (.wrongArity .xadd)

/-- Select a trim strategy before the entry ID. This pattern enforces registry arity
before reading the threshold. Field/value arity is checked after the entry ID. -/
def decodeAddTrim : List Bytes → Option (Except Error Request)
  | key :: tag :: first :: second :: rest =>
    let (word, entryArgs) := splitAddThreshold first second rest
    if Keyword tag "MAXLEN" then some do
      let maxlen ← readMaxLen word
      return .xaddMaxLen key maxlen (← readAddEntry entryArgs)
    else if Keyword tag "MINID" then some do
      let cutoff ← require .invalidID (id? word)
      return .xaddMinID key cutoff (← readAddEntry entryArgs)
    else none
  | _ => none

def decodeArgs : Name → List Bytes → Except Error Request
  | .xtrim, key :: tag :: word :: rest => readTrim key tag (word :: rest)
  | .xtrim, _ => .error (.wrongArity .xtrim)
  | .xadd, args => (decodeAddTrim args).getD ((decodeBaseArgs .xadd args).map Request.base)
  | name, args => (decodeBaseArgs name args).map Request.base

def decodeBase : List Bytes → Option (Except Error Data.Stream.Command)
  | [] => none
  | word :: args => (baseName? (foldName word)).map fun name => decodeBaseArgs name args

/-- A selected name owns even its rejected arguments. None means an absent route. -/
def decode : List Bytes → Option (Except Error Request)
  | [] => none
  | word :: args => (name? (foldName word)).map fun name => decodeArgs name args

namespace Grammar

/-- Canonical unsigned components use the same digit grammar as RESP lengths. -/
def Component (word : Bytes) (component : UInt64) : Prop :=
  ∃ n, Resp.Grammar.Decimal word n ∧ word.length ≤ 20 ∧ n < UInt64.size ∧
    component = UInt64.ofNat n

inductive BaseArguments : Name → List Bytes → Data.Stream.Command → Prop where
  | xadd {key word field value rest id fields} :
      id? word = some id → StringArgv.Grammar.Pairs rest fields →
      payloadSize (field :: value :: rest) ≤ maxEntryBytes →
      BaseArguments .xadd (key :: word :: field :: value :: rest)
        (.xadd key ⟨id, (field, value), fields⟩ false)
  | xlen {key} : BaseArguments .xlen [key] (.xlen key)
  | xdel {key word rest id ids} : id? word = some id → rest.mapM id? = some ids →
      BaseArguments .xdel (key :: word :: rest) (.xdel key id ids)
  | xrange {key lo hi opts start stop count} :
      bound? lo = some start → bound? hi = some stop → readCount opts = .ok count →
      BaseArguments .xrange (key :: lo :: hi :: opts) (.xrange key start stop count)
  | xrevrange {key hi lo opts start stop count} :
      bound? lo = some start → bound? hi = some stop → readCount opts = .ok count →
      BaseArguments .xrevrange (key :: hi :: lo :: opts) (.xrevrange key stop start count)

def ExactThreshold (args : List Bytes) (word : Bytes) : Prop :=
  args = [word] ∨ args = [ascii "=", word]

inductive EntryArguments : Bytes → List Bytes → Entry → Prop where
  | entry {word field value rest id fields} :
      id? word = some id → StringArgv.Grammar.Pairs rest fields →
      payloadSize (field :: value :: rest) ≤ maxEntryBytes →
      EntryArguments word (field :: value :: rest) ⟨id, (field, value), fields⟩

inductive Arguments : Name → List Bytes → Request → Prop where
  | base {name args command} :
      BaseArguments name args command → Arguments name args (.base command)
  | xtrimMaxLen {key tag args word count} :
      Keyword tag "MAXLEN" → ExactThreshold args word → ListArgv.Grammar.Signed word count →
      0 ≤ count → Arguments .xtrim (key :: tag :: args) (.xtrimMaxLen key count.toNat)
  | xtrimMinID {key tag args word cutoff} :
      Keyword tag "MINID" → ExactThreshold args word → id? word = some cutoff →
      Arguments .xtrim (key :: tag :: args) (.xtrimMinID key cutoff)
  | xaddMaxLen {key tag threshold word count id payload entry} :
      Keyword tag "MAXLEN" → ExactThreshold threshold word → ListArgv.Grammar.Signed word count →
      0 ≤ count → EntryArguments id payload entry →
      Arguments .xadd (key :: tag :: (threshold ++ id :: payload)) (.xaddMaxLen key count.toNat entry)
  | xaddMinID {key tag threshold word cutoff id payload entry} :
      Keyword tag "MINID" → ExactThreshold threshold word → id? word = some cutoff →
      EntryArguments id payload entry →
      Arguments .xadd (key :: tag :: (threshold ++ id :: payload)) (.xaddMinID key cutoff entry)

end Grammar

inductive Parses : List Bytes → Request → Prop where
  | command {word args name request} : foldName word = name.token →
      Grammar.Arguments name args request → Parses (word :: args) request

end Silmaril.Servers.Redis.StreamArgv
