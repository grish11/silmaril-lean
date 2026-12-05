module

public import Silmaril.Servers.Redis.StreamArgv.Defs
import Silmaril.Servers.Redis.StringArgv.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.StreamArgv.Generated

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.StreamArgv

theorem decode_of_spec {argv : List Bytes} {request : Request}
    (parsed : Generated.Spec argv request) :
    Generated.decode argv = some (.ok request) := by
  cases parsed with
  | bare notNomk noID selected pairs within =>
    simp [Generated.decode, Generated.decodeArgs, Generated.read, Generated.readEntry, selected, noID,
      notNomk,
      StringArgv.pairs_iff.mpr pairs, Nat.not_lt_of_ge within,
      require, Option.elim, bind, Except.bind, pure, Except.pure]
  | nomkstream nomk noGenerated selected pairs within =>
    simp [Generated.decode, Generated.decodeArgs, Generated.read, Generated.readEntry, nomk, selected,
      StringArgv.pairs_iff.mpr pairs, Nat.not_lt_of_ge within,
      require, Option.elim, bind, Except.bind, pure, Except.pure]

theorem legacy_request_disjoint {argv : List Bytes} {request : Request}
    (parsed : StreamArgv.Grammar.Arguments .xadd argv request) :
    ∀ key ms fieldValue more noMkstream,
      request ≠ .generated key ms fieldValue more noMkstream := by
  cases parsed <;> intro key ms fieldValue more noMkstream <;> simp

end Silmaril.Proofs.Servers.Redis.StreamArgv.Generated
