module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.Items
import all Silmaril.Languages.Rust.Frontend.Defs
import Silmaril.Languages.Rust.Grammar.AssociatedItem.Thms
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Generics
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Source.Defs
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
meta import Silmaril.Languages.Rust.Frontend.Items

/-! # Rust trait and impl source regressions -/

namespace Silmaril.Languages.Rust.Frontend

private def bareAttr (start : Nat) (spelling : String) (inner : Bool := false) : Attribute :=
  let bracket := start + if inner then 2 else 1
  ⟨⟨start, bracket + 3⟩, ⟨start, start + 1⟩,
    if inner then .inner ⟨start + 1, bracket⟩ else .outer,
    ⟨bracket, bracket + 1⟩, ⟨bracket + 2, bracket + 3⟩, none,
    ⟨⟨bracket + 1, bracket + 2⟩, none, ⟨⟨bracket + 1, bracket + 2⟩, spelling⟩, []⟩, .bare⟩

private def itemPrefix (source : String) : Except Diagnostic (Decorated Item × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseItemPrefix stream.eofByte stream.trees

example : itemPrefix
      "/*é*/ #[o] pub trait r#type { #![i] #[a] #[b] fn r#gen(x: u8) -> u8; fn run() {} } next!{}" =
    .ok (⟨⟨[bareAttr 7 "o"], some (.pub ⟨12, 15⟩)⟩,
      .traitItem ⟨⟨16, 83⟩, ⟨16, 21⟩, ⟨⟨22, 28⟩, "type", true⟩,
        ⟨⟨29, 30⟩, ⟨82, 83⟩, [bareAttr 31 "i" true],
          [⟨⟨[bareAttr 37 "a", bareAttr 42 "b"], none⟩,
            ⟨⟨47, 69⟩, ⟨⟨47, 49⟩, ⟨⟨50, 55⟩, "gen", true⟩, ⟨55, 56⟩, ⟨61, 62⟩,
              [⟨⟨56, 61⟩, ⟨⟨56, 57⟩, ⟨⟨56, 57⟩, "x", false⟩, .immutable⟩,
                .path ⟨59, 61⟩ ⟨⟨59, 61⟩, "u8", false⟩ []⟩],
              some (⟨63, 65⟩, .path ⟨66, 68⟩ ⟨⟨66, 68⟩, "u8", false⟩ [])⟩,
              .declaration ⟨68, 69⟩⟩⟩,
           ⟨⟨[], none⟩, ⟨⟨70, 81⟩, ⟨⟨70, 72⟩, ⟨⟨73, 76⟩, "run", false⟩, ⟨76, 77⟩, ⟨77, 78⟩,
             [], none⟩, .definition ⟨79, 80⟩ ⟨80, 81⟩ ⟨⟨79, 81⟩, [], none⟩⟩⟩]⟩⟩⟩,
      [.leaf ⟨84, 88⟩ (.word "next"), .leaf ⟨88, 89⟩ (.punct '!' .alone),
        .group .brace ⟨89, 90⟩ ⟨90, 91⟩ []]) := by cbv

example : itemPrefix "impl api::Tr for T {};" =
    .ok (⟨⟨[], none⟩, .implItem ⟨⟨0, 21⟩, ⟨0, 4⟩,
        some ⟨.multiPath ⟨5, 12⟩
          ⟨⟨⟨⟨5, 8⟩, "api", false⟩, none⟩, ⟨⟨8, 10⟩, ⟨⟨⟨10, 12⟩, "Tr", false⟩, none⟩⟩, []⟩,
          ⟨13, 16⟩⟩,
        .path ⟨17, 18⟩ ⟨⟨17, 18⟩, "T", false⟩ [], ⟨⟨19, 20⟩, ⟨20, 21⟩, [], []⟩⟩⟩,
      [.leaf ⟨21, 22⟩ (.punct ';' .alone)]) := by cbv

#guard match parseItemFile ("mod m { trait Empty {} impl S {} " ++
    "impl a::S { #![a] /// make\n pub(crate) fn new(x: u8) -> u8 { x } } " ++
    "impl a::Tr for a::S { fn run() {} } } r#trait!{} r#impl!{}") with
  | .ok ⟨_, _, [⟨_, .modItem ⟨_, _, _, .inline _ _ []
      [⟨_, .traitItem ⟨_, _, _, ⟨_, _, [], []⟩⟩⟩,
       ⟨_, .implItem ⟨_, _, none, .path .., ⟨_, _, [], []⟩⟩⟩,
       ⟨_, .implItem ⟨_, _, none, .multiPath .., ⟨_, _, [_],
         [⟨⟨[doc], some (.restricted _ _ .crate _ _)⟩, ⟨_, _, .definition _ _ block⟩⟩]⟩⟩⟩,
       ⟨_, .implItem ⟨_, _, some _, .multiPath .., ⟨_, _, [],
         [⟨_, ⟨_, _, .definition ..⟩⟩]⟩⟩⟩]⟩⟩, ⟨_, .macroItem _⟩, ⟨_, .macroItem _⟩]⟩ =>
    doc.path.head.spelling == "doc" && (match block.tail with
      | some (.path _ name []) => name.text == "x"
      | _ => false)
  | _ => false

-- These visibility prefixes parse in Rust 1.85 and fail later with E0449.
#guard match parseItemFile "pub impl S {} trait T { pub fn f(); } impl T for S { pub(super) fn f() {} }" with
  | .ok ⟨_, _, [⟨⟨[], some (.pub _)⟩, .implItem _⟩,
      ⟨_, .traitItem ⟨_, _, _, ⟨_, _, [], [⟨⟨[], some (.pub _)⟩, _⟩]⟩⟩⟩,
      ⟨_, .implItem ⟨_, _, some _, _, ⟨_, _, [], [⟨⟨[], some (.restricted _ _ .super _ _)⟩, _⟩]⟩⟩⟩]⟩ =>
    true
  | _ => false

private def isParseError (source : String) : Bool :=
  match parseItemFile source with
  | .error d => d.phase == .parse
  | .ok _ => false

#guard ([
  "impl S { fn f(); }", "impl T for S { fn f(); }", "trait T { fn f() }",
  "trait T { fn f() {} ; }", "trait T;", "trait T { #[a] }",
  "impl S { fn f() {} #![a] }", "trait T { #[a] #![b] fn f(); }",
  "trait T { fn f(&self); }", "impl S { fn f(self: S) {} }",
  "trait T { fn f<T>(); }", "trait T: Super {}",
  "impl &S {}", "impl () {}", "impl ::S {}", "impl crate::S {}", "impl Tr for {}",
  "unsafe impl T for S {}", "unsafe trait T {}", "impl !T for S {}",
  "trait T { const fn f(); }", "impl S { const C: u8 = 0; }", "trait T { type A; }",
  "impl S { fn f() { const {} } }", "impl S { fn f() { value!() } }",
  "trait T { m!{} }", "impl S!{}", "impl!{}", "trait!{}"].all isParseError)

private def rejectsImplHeaderType (before ty after : String) : Bool :=
  match parseItemFile (before ++ ty ++ after) with
  | .error d => d.phase == .parse && d.code == .unsupported &&
      d.span == ⟨before.utf8ByteSize, before.utf8ByteSize + ty.utf8ByteSize⟩
  | .ok _ => false

#guard ["(T)", "(T,)", "[T]", "[T; 1]", "*const T", "*mut T", "<T>::A", "<T as Tr>::A"].all fun ty =>
  rejectsImplHeaderType "impl " ty " {}" &&
  rejectsImplHeaderType "impl " ty " for T {}" &&
  rejectsImplHeaderType "impl Tr for " ty " {}"

-- A missing terminator inside the body is diagnosed at its closing brace.
#guard match parseItemFile "trait T {fn f()} mod m {}" with
  | .error d => d.code == .expected && d.span == ⟨15, 15⟩
  | .ok _ => false

private def orderedPrefix (source : String) : Except Diagnostic (Decorated OrderedAssociatedItem × List TokenTree) := do
  let stream ← tokenize source
  Grammar.parseOrderedAssociatedItemPrefix stream.eofByte stream.trees

private def identAt (a b : Nat) (text : String) : Ident := ⟨⟨a, b⟩, text, false⟩
private def typeAt (a b : Nat) (text : String) : Ty := .path ⟨a, b⟩ (identAt a b text) []

private def emptyFnHead (start nm : Nat) (text : String) : AssociatedFnHeader :=
  ⟨⟨start, start + 2⟩, identAt nm (nm + 1) text,
    ⟨nm + 1, nm + 2⟩, ⟨nm + 2, nm + 3⟩, [], none⟩

private def emptyFnDef (start nm brace : Nat) (text : String) : AssociatedFn :=
  ⟨⟨start, brace + 2⟩, emptyFnHead start nm text,
    .definition ⟨brace, brace + 1⟩ ⟨brace + 1, brace + 2⟩ ⟨⟨brace, brace + 2⟩, [], none⟩⟩

private def undecorated {α : Type} (a : α) : Decorated α := ⟨⟨[], none⟩, a⟩

private def mixedTraitBody : OrderedAssociatedBody :=
  ⟨⟨8, 9⟩, ⟨47, 48⟩, [bareAttr 10 "i" true],
    [undecorated (.function ⟨⟨16, 23⟩, emptyFnHead 16 19 "f", .declaration ⟨22, 23⟩⟩),
     ⟨⟨[bareAttr 24 "a"], none⟩, .typeItem ⟨⟨29, 36⟩, ⟨29, 33⟩, identAt 34 35 "A", .required ⟨35, 36⟩⟩⟩,
     undecorated (.function (emptyFnDef 37 40 44 "g"))]⟩

example : orderedPrefix "trait T { #![i] fn f(); #[a] type A; fn g() {} } tail!{}" =
    .ok (undecorated ⟨.traitItem ⟨⟨0, 48⟩, ⟨0, 5⟩, identAt 6 7 "T", mixedTraitBody.functionsOnly⟩,
        mixedTraitBody.members⟩,
      [.leaf ⟨49, 53⟩ (.word "tail"), .leaf ⟨53, 54⟩ (.punct '!' .alone), .group .brace ⟨54, 55⟩ ⟨55, 56⟩ []]) := by cbv

private def mixedImplBody : OrderedAssociatedBody :=
  ⟨⟨13, 14⟩, ⟨48, 49⟩, [],
    [undecorated (.function (emptyFnDef 15 18 22 "f")),
     undecorated (.typeItem ⟨⟨25, 37⟩, ⟨25, 29⟩, identAt 30 31 "A",
       .definition ⟨32, 33⟩ (typeAt 34 36 "u8") ⟨36, 37⟩⟩),
     undecorated (.function (emptyFnDef 38 41 45 "g"))]⟩

example : orderedPrefix "impl T for S { fn f() {} type A = u8; fn g() {} } more!{}" =
    .ok (undecorated ⟨.implItem ⟨⟨0, 49⟩, ⟨0, 4⟩, some ⟨typeAt 5 6 "T", ⟨7, 10⟩⟩,
        typeAt 11 12 "S", mixedImplBody.functionsOnly⟩, mixedImplBody.members⟩,
      [.leaf ⟨50, 54⟩ (.word "more"), .leaf ⟨54, 55⟩ (.punct '!' .alone), .group .brace ⟨55, 56⟩ ⟨56, 57⟩ []]) := by cbv

private def requiredTrees : List TokenTree :=
  [.leaf ⟨1, 5⟩ (.word "type"), .leaf ⟨6, 7⟩ (.word "A"), .leaf ⟨7, 8⟩ (.punct ';' .alone)]

private def requiredItem : Decorated AssociatedItem := undecorated
  (.typeItem ⟨⟨1, 8⟩, ⟨1, 5⟩, identAt 6 7 "A", .required ⟨7, 8⟩⟩)

example (suffix : List TokenTree) : Grammar.parseOrderedAssociatedBodyPrefix .traitDecl 9
    (.group .brace ⟨0, 1⟩ ⟨8, 9⟩ requiredTrees :: suffix) =
    .ok (⟨⟨0, 1⟩, ⟨8, 9⟩, [], [requiredItem]⟩, suffix) := by
  apply Grammar.parseOrderedAssociatedBodyPrefix_iff.mpr
  refine .brace (children := requiredTrees) ?_
  unfold requiredItem undecorated
  refine Grammar.AssociatedEntries.member (next := []) (fuel := 3) (by simp [requiredTrees]) (by cbv) ?_ (.done (by cbv))
  apply Grammar.AssociatedMemberPrefix.typeItem (keyword := ⟨1, 5⟩) (suffix := requiredTrees.drop 1)
  · cbv
  · apply Grammar.AssociatedTypePrefix.required (semi := ⟨7, 8⟩) (spacing := .alone)
    cbv

example : (Grammar.ItemSequence.contents "trait or impl body" 8 (Grammar.parseAssociatedMemberPrefix .traitDecl 8)
    1 requiredTrees [] [] []).mapError (fun d => (d.phase, d.code, d.span)) =
    .error (.parse, .unsupported, ⟨8, 8⟩) := by cbv
example : Grammar.ItemSequence.contents "trait or impl body" 8 (Grammar.parseAssociatedMemberPrefix .traitDecl 8)
    2 requiredTrees [] [] [] = .ok ([], [requiredItem]) := by cbv

private def orderedIssue (source : String) : Option (Phase × ErrorCode × Span × String) :=
  match orderedPrefix source with
  | .error d => some (d.phase, d.code, d.span, d.message)
  | .ok _ => none

example : orderedIssue "trait T { type A }" = some (.parse, .expected, ⟨17, 17⟩, "expected ;") := by cbv
example : orderedIssue "impl T for S { type A = u8 }" = some (.parse, .expected, ⟨27, 27⟩, "expected ;") := by cbv
example : orderedIssue "trait T { type A = u8; }" = some (.parse, .expected, ⟨17, 18⟩, "expected ;") := by cbv
example : orderedIssue "impl T for S { type A; }" = some (.parse, .expected, ⟨21, 22⟩, "expected =") := by cbv
example : orderedIssue "impl S { type A = u8; }" = some (.parse, .unsupported, ⟨7, 23⟩,
    "ordered associated items require a trait or trait impl") := by cbv
example : orderedIssue "trait T { type A; #![a] }" = some (.parse, .unsupported, ⟨18, 23⟩,
    "inner attributes are supported only at the beginning of a trait or impl body") := by cbv

example : ["impl T for S { type A = }", "trait T { #[a] }", "trait T { pub type A; }",
    "trait T { type A<X>; }", "trait T { type A: Copy; }", "trait T { const N: u8; }", "trait T { m!(); }",
    "trait T { r#type A; }", "impl T for { type A = u8; }", "impl T for &S { type A = u8; }",
    "impl ::T for S { type A = u8; }", "type A = u8;", "mod m { trait T { type A; } }"].all
      (fun source => !(orderedPrefix source).isOk) = true := by cbv

-- The opt-in header adapter still uses the existing parameterized and generic branches.
example : ["trait T<X> { type A; }", "impl<X> T for S<X> { type A = X; }",
    "impl T<u8> for S { type A = u8; }"].all (fun source => (orderedPrefix source).isOk) = true := by cbv

private def projectOrdered (source : String) : Except Diagnostic (Decorated Item × List TokenTree) :=
  (orderedPrefix source).map fun (item, suffix) => (⟨item.decoration, item.value.headerAndFunctions⟩, suffix)

example : projectOrdered "trait T { #![i] #[a] fn f(); fn g() {} } tail!{}" =
    itemPrefix "trait T { #![i] #[a] fn f(); fn g() {} } tail!{}" := by cbv
example : projectOrdered "impl<X> T for S<X> { #[a] fn f() {} } tail!{}" =
    itemPrefix "impl<X> T for S<X> { #[a] fn f() {} } tail!{}" := by cbv
example : (parseItemFile "mod m { trait T { type A; } }").isOk = false := by cbv
example : (parseFile "trait T { type A; }").isOk = false := by cbv

#print axioms Grammar.parseAssociatedMemberPrefix_iff
#print axioms Grammar.parseOrderedAssociatedBodyPrefix_iff

end Silmaril.Languages.Rust.Frontend
