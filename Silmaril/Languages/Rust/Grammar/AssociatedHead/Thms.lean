module

public import Silmaril.Languages.Rust.Grammar.Items
public import Silmaril.Languages.Rust.Grammar.Defs
public import Silmaril.Languages.Rust.Grammar.Generics
import Silmaril.Proofs.Languages.Rust.Grammar.AssociatedHead

namespace Silmaril.Languages.Rust.Grammar

/-- Independent pre-body partition over exact type/parameter/where delegates
at the original EOF, using their existing source-sized budgets. The result
is the original body input, not necessarily a valid brace body. -/
public theorem parseImplHeadPrefix_iff {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead} :
    parseImplHeadPrefix eofByte trees = .ok (head, body) ↔
      ImplHeadPrefix (fun ts => ∃ p tail, parseQualifiedPathPrefix .ty eofByte ts = .ok (p, tail))
        (fun ts g tail => parseGenericParamsPrefix eofByte ts = .ok (g, tail))
        (fun ts t tail => parseTyPrefix eofByte ts = .ok (t, tail))
        (fun ts w tail => parseWhereClausePrefix eofByte ts = .ok (w, tail)) trees head body :=
  Proofs.parseImplHeadPrefix_iff

/-- The trait declaration arm uses the same delegate scopes and leaves the
exact body input. Written clauses select the existing generic trait carrier. -/
public theorem parseTraitHeadPrefix_iff {eofByte : Nat} {trees body : List TokenTree} {head : TraitHead} :
    parseTraitHeadPrefix eofByte trees = .ok (head, body) ↔
      TraitHeadPrefix (fun ts n tail => parseIdentPrefix eofByte ts = .ok (n, tail))
        (fun ts g tail => parseGenericParamsPrefix eofByte ts = .ok (g, tail))
        (fun ts w tail => parseWhereClausePrefix eofByte ts = .ok (w, tail)) trees head body :=
  Proofs.parseTraitHeadPrefix_iff

/-- An unraw `for` commits even when its target does not parse. -/
public theorem implHead_for_commit {eofByte : Nat} {input firstStart afterFor : List TokenTree}
    {first : Ty} {generics : Option GenericParams} {span : Span} {d : Diagnostic}
    (precheck : ¬ ∃ s sp tail, input = .leaf s (.punct '<' sp) :: tail ∧
      ∃ p rest, parseQualifiedPathPrefix .ty eofByte input = .ok (p, rest))
    (params : parseGenericParamsPrefix eofByte input = .ok (generics, firstStart))
    (firstType : parseTyPrefix eofByte firstStart = .ok (first, .leaf span (.word "for") :: afterFor))
    (missingTarget : parseTyPrefix eofByte afterFor = .error d) :
    parseImplHeadPrefix eofByte input = .error d :=
  Proofs.implHead_for_commit precheck params firstType missingTarget

/-- Failure of a written `where` is propagated before type-profile admission
or body parsing, in either impl arm. -/
public theorem implHead_where_commit {eofByte : Nat} {input firstStart afterFirst selfStart tail : List TokenTree}
    {first self : Ty} {generics : Option GenericParams} {tr : Option ImplTrait} {span : Span} {d : Diagnostic}
    (precheck : ¬ ∃ s sp ts, input = .leaf s (.punct '<' sp) :: ts ∧
      ∃ p rest, parseQualifiedPathPrefix .ty eofByte input = .ok (p, rest))
    (params : parseGenericParamsPrefix eofByte input = .ok (generics, firstStart))
    (firstType : parseTyPrefix eofByte firstStart = .ok (first, afterFirst))
    (target : ImplTargetPrefix (fun ts t r => parseTyPrefix eofByte ts = .ok (t, r))
      first firstStart afterFirst tr self selfStart (.leaf span (.word "where") :: tail))
    (malformed : parseWhereClausePrefix eofByte (.leaf span (.word "where") :: tail) = .error d) :
    parseImplHeadPrefix eofByte input = .error d :=
  Proofs.implHead_where_commit precheck params firstType target malformed

/-- Trait definitions likewise propagate a failed written `where`. -/
public theorem traitHead_where_commit {eofByte : Nat} {input afterName tail : List TokenTree}
    {name : Ident} {generics : Option GenericParams} {span : Span} {d : Diagnostic}
    (nameRead : parseIdentPrefix eofByte input = .ok (name, afterName))
    (params : parseGenericParamsPrefix eofByte afterName = .ok (generics, .leaf span (.word "where") :: tail))
    (malformed : parseWhereClausePrefix eofByte (.leaf span (.word "where") :: tail) = .error d) :
    parseTraitHeadPrefix eofByte input = .error d :=
  Proofs.traitHead_where_commit nameRead params malformed

end Silmaril.Languages.Rust.Grammar
