module

public import Silmaril.Servers.Redis.StreamArgv.Defs
import Silmaril.Proofs.Servers.Redis.StreamArgv.Decoder

public section

namespace Silmaril.Servers.Redis.StreamArgv

theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token :=
  Proofs.Servers.Redis.StreamArgv.name_iff word name

theorem component_iff (word : Bytes) (value : UInt64) :
    component? word = some value ↔ Grammar.Component word value :=
  Proofs.Servers.Redis.StreamArgv.component_iff word value

theorem id_iff (word : Bytes) (id : Data.Stream.ID) : id? word = some id ↔
    word.length ≤ 41 ∧ ∃ ms seq, word.splitOn 0x2d = [ms, seq] ∧
      Grammar.Component ms id.ms ∧ Grammar.Component seq id.seq :=
  Proofs.Servers.Redis.StreamArgv.id_iff word id

/-- Outside the trim routes, the base decoder still owns both admission and rejection. -/
theorem decode_nontrim (word : Bytes) (args : List Bytes) (h : foldName word ≠ Name.xtrim.token)
    (hadd : foldName word = Name.xadd.token → decodeAddTrim args = none) :
    decode (word :: args) = (decodeBase (word :: args)).map (·.map Request.base) :=
  Proofs.Servers.Redis.StreamArgv.decode_nontrim word args h hadd

/-- A canonical entry ID selects the original XADD parser for any field/value tail. -/
theorem decode_plainXadd {word key token : Bytes} {args : List Bytes} {id : Data.Stream.ID}
    (name : foldName word = Name.xadd.token) (parsed : id? token = some id) :
    decode (word :: key :: token :: args) =
      some ((decodeBaseArgs .xadd (key :: token :: args)).map Request.base) :=
  Proofs.Servers.Redis.StreamArgv.decode_plainXadd name parsed

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = some (.ok request) ↔ Parses argv request :=
  Proofs.Servers.Redis.StreamArgv.decode_iff argv request

end Silmaril.Servers.Redis.StreamArgv
