module

public import Silmaril.Languages.Rust.Grammar.Items
public import Silmaril.Languages.Rust.Grammar.Generics
public import Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Items

namespace Silmaril.Languages.Rust.Grammar

private theorem initial_iff {eofByte : Nat} {trees : List TokenTree} :
    checkInitialImplQualification eofByte trees = .ok () ↔
      ¬ ∃ span spacing tail, trees = .leaf span (.punct '<' spacing) :: tail ∧
        ∃ path rest, parseQualifiedPathPrefix .ty eofByte trees = .ok (path, rest) := by
  unfold checkInitialImplQualification
  split
  · split
    · split <;> simp_all [throwThe, throw, bind, Except.bind]
    · rename_i h
      constructor
      · rintro _ ⟨_, _, _, _, path, rest, he⟩
        exact h path rest he
      · intro _; rfl
  · rename_i h
    exact ⟨fun _ ⟨s, sp, ts, hts, _⟩ => h s sp ts hts, fun _ => rfl⟩

private theorem target_iff {eofByte : Nat} {first self : Ty}
    {start trees selfStart rest : List TokenTree} {traitRef : Option ImplTrait} :
    parseImplTarget eofByte first start trees = .ok (traitRef, self, selfStart, rest) ↔
      ImplTargetPrefix (fun ts t tail => parseTyPrefix eofByte ts = .ok (t, tail))
        first start trees traitRef self selfStart rest := by
  constructor
  · intro h
    unfold parseImplTarget at h
    split at h
    · rename_i span afterFor
      cases ht : parseTyPrefix eofByte afterFor with
      | error => simp [ht, bind, Except.bind] at h
      | ok out =>
        obtain ⟨target, suffix⟩ := out
        simp only [ht, bind, Except.bind, pure, Except.pure] at h
        cases h
        exact .positive ht
    · rename_i absent
      cases h
      exact .inherent absent
  · intro h
    cases h with
    | inherent absent => unfold parseImplTarget; split <;> first | rfl | exact False.elim (absent _ _ rfl)
    | positive ht => simp [parseImplTarget, ht, bind, Except.bind, pure, Except.pure]

private theorem pathArgs_iff (t : Ty) : hasImplPathArguments t = true ↔ WrittenImplArgs t := by
  cases t <;> simp [hasImplPathArguments, WrittenImplArgs, List.any_eq_true, or_assoc]

private theorem plain_iff (t : Ty) : requirePlainImplPath t = .ok () ↔ PlainImplType t := by
  cases t <;> simp [requirePlainImplPath, PlainImplType, ← pathArgs_iff, throw, pure, Except.pure]

private theorem extended_iff (traitRef : Option ImplTrait) (self : Ty) :
    checkImplTypes true traitRef self = .ok () ↔
      ExtendedImplType self ∧ (∀ tr, traitRef = some tr → ExtendedImplType tr.path) := by
  cases traitRef with
  | none => cases self <;> simp [checkImplTypes, isUnqualifiedImplPath, ExtendedImplType,
      bind, Except.bind, pure, Except.pure]
  | some tr =>
    obtain ⟨path, _⟩ := tr
    cases path <;> cases self <;> simp [checkImplTypes, isUnqualifiedImplPath, ExtendedImplType,
      throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]

private theorem plainTypes_iff (traitRef : Option ImplTrait) (self : Ty) :
    checkImplTypes false traitRef self = .ok () ↔
      PlainImplType self ∧ (∀ tr, traitRef = some tr → PlainImplType tr.path) := by
  cases traitRef with
  | none => simpa [checkImplTypes] using plain_iff self
  | some tr =>
    cases ht : requirePlainImplPath tr.path with
    | error => simp [checkImplTypes, bind, Except.bind, ht, ← plain_iff]
    | ok v => cases v; simp [checkImplTypes, bind, Except.bind, ht, ← plain_iff]

private theorem branch_iff (generics : Option GenericParams) (clause : Option WhereClause)
    (first self : Ty) (traitRef : Option ImplTrait) (kind : ImplHeadKind) :
    (let clauses := generics.isSome || clause.isSome
     let args := hasImplPathArguments first || (traitRef.isSome && hasImplPathArguments self)
     checkImplTypes (clauses || args) traitRef self = .ok () ∧
       (if clauses then .generic else if args then .parameterized else .plain) = kind) ↔
      ImplHeadBranch generics clause first self traitRef kind := by
  have hc : (generics.isSome || clause.isSome) = true ↔ ImplHasClauses generics clause := by
    cases generics <;> cases clause <;> simp [ImplHasClauses]
  have ha : (hasImplPathArguments first || (traitRef.isSome && hasImplPathArguments self)) = true ↔
      WrittenImplArgs first ∨ (traitRef ≠ none ∧ WrittenImplArgs self) := by
    cases traitRef <;> simp [pathArgs_iff]
  dsimp only
  cases cg : (generics.isSome || clause.isSome) <;>
    cases ca : (hasImplPathArguments first || (traitRef.isSome && hasImplPathArguments self))
  all_goals
    constructor
    · rintro ⟨hv, rfl⟩
      first
      | exact .plain (by simpa [cg] using hc.symm) (by simpa [ca] using ha.symm)
          (plainTypes_iff _ _ |>.mp hv).1 (plainTypes_iff _ _ |>.mp hv).2
      | exact .parameterized (by simpa [cg] using hc.symm) (ha.mp ca)
          (extended_iff _ _ |>.mp hv).1 (extended_iff _ _ |>.mp hv).2
      | exact .generic (hc.mp cg) (extended_iff _ _ |>.mp hv).1 (extended_iff _ _ |>.mp hv).2
    · intro h
      cases h with
      | generic hw hs ht => simp_all [extended_iff]
      | parameterized hn hw hs ht => simp_all [extended_iff]
      | plain hn hw hs ht => simp_all [plainTypes_iff]

public theorem Proofs.parseImplHeadPrefix_iff {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead} :
    parseImplHeadPrefix eofByte trees = .ok (head, body) ↔
      ImplHeadPrefix (fun ts => ∃ p tail, parseQualifiedPathPrefix .ty eofByte ts = .ok (p, tail))
        (fun ts g tail => parseGenericParamsPrefix eofByte ts = .ok (g, tail))
        (fun ts t tail => parseTyPrefix eofByte ts = .ok (t, tail))
        (fun ts w tail => parseWhereClausePrefix eofByte ts = .ok (w, tail)) trees head body := by
  constructor
  · intro h
    simp only [parseImplHeadPrefix, bind, Except.bind, pure, Except.pure] at h
    cases hq : checkInitialImplQualification eofByte trees with
    | error => simp [hq] at h
    | ok v =>
      cases v
      simp only [hq] at h
      cases hg : parseGenericParamsPrefix eofByte trees with
      | error => simp [hg] at h
      | ok g =>
        obtain ⟨generics, firstStart⟩ := g
        simp only [hg] at h
        cases ht : parseTyPrefix eofByte firstStart with
        | error => simp [ht] at h
        | ok t =>
          obtain ⟨first, afterFirst⟩ := t
          simp only [ht] at h
          cases hs : parseImplTarget eofByte first firstStart afterFirst with
          | error => simp [hs] at h
          | ok u =>
            obtain ⟨tr, self, selfStart, afterTarget⟩ := u
            simp only [hs] at h
            cases hw : parseWhereClausePrefix eofByte afterTarget with
            | error => simp [hw] at h
            | ok w =>
              obtain ⟨clause, suffix⟩ := w
              simp only [hw] at h
              cases hv : checkImplTypes ((generics.isSome || clause.isSome) ||
                  (hasImplPathArguments first || (tr.isSome && hasImplPathArguments self))) tr self with
              | error => simp [hv] at h
              | ok v =>
                cases v
                simp only [hv] at h
                cases h
                exact .written (initial_iff.mp hq) hg ht (target_iff.mp hs) hw
                  ((branch_iff ..).mp ⟨hv, rfl⟩)
  · intro h
    cases h with
    | written hq hg ht hs hw hb =>
      obtain ⟨hv, hk⟩ := (branch_iff ..).mpr hb
      simp only [parseImplHeadPrefix, bind, Except.bind, pure, Except.pure, initial_iff.mpr hq,
        hg, ht, target_iff.mpr hs, hw, hv, hk]

public theorem Proofs.parseTraitHeadPrefix_iff {eofByte : Nat} {trees body : List TokenTree} {head : TraitHead} :
    parseTraitHeadPrefix eofByte trees = .ok (head, body) ↔
      TraitHeadPrefix (fun ts n tail => parseIdentPrefix eofByte ts = .ok (n, tail))
        (fun ts g tail => parseGenericParamsPrefix eofByte ts = .ok (g, tail))
        (fun ts w tail => parseWhereClausePrefix eofByte ts = .ok (w, tail)) trees head body := by
  constructor
  · intro h
    simp only [parseTraitHeadPrefix, bind, Except.bind, pure, Except.pure] at h
    cases hn : parseIdentPrefix eofByte trees with
    | error => simp [hn] at h
    | ok n =>
      obtain ⟨name, afterName⟩ := n
      simp only [hn] at h
      cases hg : parseGenericParamsPrefix eofByte afterName with
      | error => simp [hg] at h
      | ok g =>
        obtain ⟨generics, afterParams⟩ := g
        simp only [hg] at h
        cases hw : parseWhereClausePrefix eofByte afterParams with
        | error => simp [hw] at h
        | ok w =>
          obtain ⟨clause, suffix⟩ := w
          simp only [hw] at h
          cases h
          exact .written hn hg hw
  · rintro ⟨hn, hg, hw⟩
    simp only [parseTraitHeadPrefix, bind, Except.bind, pure, Except.pure, hn, hg, hw]

public theorem Proofs.implHead_for_commit {eofByte : Nat} {input firstStart afterFor : List TokenTree}
    {first : Ty} {generics : Option GenericParams} {span : Span} {d : Diagnostic}
    (precheck : ¬ ∃ s sp tail, input = .leaf s (.punct '<' sp) :: tail ∧
      ∃ p rest, parseQualifiedPathPrefix .ty eofByte input = .ok (p, rest))
    (params : parseGenericParamsPrefix eofByte input = .ok (generics, firstStart))
    (firstType : parseTyPrefix eofByte firstStart = .ok (first, .leaf span (.word "for") :: afterFor))
    (missingTarget : parseTyPrefix eofByte afterFor = .error d) :
    parseImplHeadPrefix eofByte input = .error d := by
  simp [parseImplHeadPrefix, initial_iff.mpr precheck, params, firstType, parseImplTarget, missingTarget,
    bind, Except.bind]

public theorem Proofs.implHead_where_commit {eofByte : Nat} {input firstStart afterFirst selfStart tail : List TokenTree}
    {first self : Ty} {generics : Option GenericParams} {tr : Option ImplTrait} {span : Span} {d : Diagnostic}
    (precheck : ¬ ∃ s sp ts, input = .leaf s (.punct '<' sp) :: ts ∧
      ∃ p rest, parseQualifiedPathPrefix .ty eofByte input = .ok (p, rest))
    (params : parseGenericParamsPrefix eofByte input = .ok (generics, firstStart))
    (firstType : parseTyPrefix eofByte firstStart = .ok (first, afterFirst))
    (target : ImplTargetPrefix (fun ts t r => parseTyPrefix eofByte ts = .ok (t, r))
      first firstStart afterFirst tr self selfStart (.leaf span (.word "where") :: tail))
    (malformed : parseWhereClausePrefix eofByte (.leaf span (.word "where") :: tail) = .error d) :
    parseImplHeadPrefix eofByte input = .error d := by
  simp [parseImplHeadPrefix, initial_iff.mpr precheck, params, firstType, target_iff.mpr target, malformed,
    bind, Except.bind]

public theorem Proofs.traitHead_where_commit {eofByte : Nat} {input afterName tail : List TokenTree}
    {name : Ident} {generics : Option GenericParams} {span : Span} {d : Diagnostic}
    (nameRead : parseIdentPrefix eofByte input = .ok (name, afterName))
    (params : parseGenericParamsPrefix eofByte afterName = .ok (generics, .leaf span (.word "where") :: tail))
    (malformed : parseWhereClausePrefix eofByte (.leaf span (.word "where") :: tail) = .error d) :
    parseTraitHeadPrefix eofByte input = .error d := by
  simp [parseTraitHeadPrefix, nameRead, params, malformed, bind, Except.bind]

end Silmaril.Languages.Rust.Grammar
