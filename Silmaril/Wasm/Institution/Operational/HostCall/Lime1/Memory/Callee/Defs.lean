module

public import Silmaril.Wasm.Institution.Operational.HostCall.Lime1.Defs
public import Silmaril.Wasm.Institution.Operational.MemoryWrite.Native.Defs

@[expose] public section

namespace Silmaril.Wasm.Institution.Operational.HostCall.Lime1.MemoryCallee

open Execution.Runtime (Frame Result Value)
open CallContinuation.OuterCall.Computed
open Wasm.Lime1.Execution
open CallContinuation.OuterCall.Ranked

inductive LoopType where
  | unindexed (result : Option NumType)
  | indexed (index : TypeIdx) (signature : Wasm.V1.FuncType)

def LoopType.signature : LoopType → Wasm.Lime1.FuncType
  | .unindexed result => ⟨[], result.toList⟩
  | .indexed _ signature => signature

def LoopType.blockType : LoopType → Wasm.Lime1.BlockType
  | .unindexed result => Wasm.V1.BlockType.toLime result
  | .indexed index _ => .typeIdx index

def LoopType.op : LoopType → List Graph.Memory32.Op → Graph.Memory32.Op
  | .unindexed result, body => .loop result body
  | .indexed index signature, body => .indexedLoop index signature body

def LoopType.Resolved (type : LoopType) (callee : MemoryTarget) : Prop :=
  blockType? callee.fn.declaration.module.types type.blockType = some type.signature

/-- After entry the arguments determine the same frame until it is popped.
The relation carries live bytes separately from the frame and its operands. -/
inductive Phase (H : Type) where
  | invoke (args : List Value)
  | body (args stack : List Value) (ops : List Graph.Memory32.Op)
  | ifBlock (args saved : List Value) (type : Option NumType) (arm rest : List Graph.Memory32.Op)
  | arm (args saved : List Value) (type : Option NumType) (phase : Phase H) (rest : List Graph.Memory32.Op)
  | loop (args saved : List Value) (type : LoopType) (body : List Graph.Memory32.Op)
      (phase : Phase H) (rest : List Graph.Memory32.Op)
  /-- A loop label has been replaced by its source continuation. -/
  | restart (args payload : List Value)
  | child (args saved : List Value) (callee : MemoryTarget) (phase : Phase H) (rest : List Graph.Memory32.Op)
  | hostInvoke (args saved : List Value) (target : Site H) (operands : List Value) (rest : List Graph.Memory32.Op)
  | branch (args stack : List Value) (depth : LabelIdx) (result : List NumType) (rest : List Graph.Memory32.Op)
  /-- The current label has been removed, leaving a branch for the enclosing label. -/
  | lowered (args stack : List Value) (depth : LabelIdx) (result : List NumType)
  | trapped (args stack : List Value) (rest : List Admin)
  | exit (args : List Value) (out : Result)
  | done (out : Result)

abbrev expr := Graph.Memory32.limeCode

def code (ops : List Graph.Memory32.Op) : List Admin :=
  expression (expr ops)

def blockType (type : Option NumType) : Wasm.Lime1.BlockType := Wasm.V1.BlockType.toLime type

/-- The active native label's continuation and branch arity are tied to its kind.
A loop's fallthrough types remain part of the surrounding region check. -/
inductive Scope where
  | exit
  | loop (type : LoopType) (body : List Graph.Memory32.Op)

@[simp] def Scope.branchArity : Scope → Nat → Nat
  | .exit, arity => arity
  | .loop type _, _ => type.signature.params.length

@[simp] def Scope.branchTypes : Scope → List NumType → List NumType
  | .exit, types => types
  | .loop type _, _ => type.signature.params

@[simp] def Scope.continuation : Scope → Wasm.Lime1.Expr
  | .exit => []
  | .loop type body => [.loop type.blockType (expr body)]

def selectArm (guard : BitVec 32) (left right : List Graph.Memory32.Op) : List Graph.Memory32.Op :=
  if guard = 0 then right else left

def resultTyped (types : List NumType) : Result → Prop
  | .values vs => vs.map Value.type = types
  | .trap => True

def Typed (callee : MemoryTarget) (types : List NumType) (labels : List (List NumType))
    (stack : List Value) (ops : List Graph.Memory32.Op) : Prop :=
  callee.fn.checkRegion (Prefix.stackTypes stack) types ops labels = true

def InLabel {H : Type} (args : List Value) : Phase H → Prop
  | .body current .. | .ifBlock current .. | .arm current .. | .loop current .. | .child current ..
  | .hostInvoke current .. | .branch current .. | .trapped current .. => current = args
  | _ => False

def FromCode (callee : MemoryTarget) (ops : List Graph.Memory32.Op) : Prop :=
  MemoryTarget.sourceOps ops ⊆ MemoryTarget.sourceOps callee.fn.code

def BranchTyped (labels : List (List NumType)) (depth : LabelIdx) (result : List NumType) (stack : List Value) : Prop :=
  labels[depth.toNat]? = some result ∧ Graph.SuffixTyped result stack

def targetTypes (callee : MemoryTarget) (labels : List MemoryLabel) : List (List NumType) :=
  labels.map MemoryLabel.types ++ callee.fn.entryLabels

def exitLabels (labels : List MemoryLabel) : List Bool :=
  labels.map MemoryLabel.exits ++ [true]

/-- Entry and re-entry use the same typed split, so the suspended region
can resume with any replacement values of the declared parameter types. -/
def LoopReady (callee : MemoryTarget) (types : List NumType) (labels : List MemoryLabel)
    (saved : List Value) (type : LoopType) (body rest : List Graph.Memory32.Op) : Prop :=
  type.Resolved callee ∧
  callee.fn.checkRegion type.signature.params.reverse type.signature.results body
    (type.signature.params :: targetTypes callee labels) = true ∧
  ∀ vs : List Value, vs.map Value.type = type.signature.results →
    Typed callee types (targetTypes callee labels) (saved ++ vs) rest

/-- Live regions and suspended suffixes retain the type and source links
needed to resume with the ordered result of an arm or invocation. Here
`labels` holds explicit branch signatures, innermost first. A loop's
branch signature is its parameter list. The implicit function
label is the final target in both region and pending-branch checking. -/
def ReadyAt {H : Type} {base : Store H} (mem : Memory32 base) (host : HostSemantics H) (site : IndirectSite)
    (callee : MemoryTarget) (scope : Scope) (types : List NumType) (labels : List MemoryLabel) : Phase H → Prop
  | .invoke args => args.map Value.type = callee.fn.declaration.params ∧
      types = callee.fn.declaration.results ∧ labels = [] ∧ scope = .exit
  | .branch args stack depth result _ => args.map Value.type = callee.fn.declaration.params ∧
      BranchTyped (targetTypes callee labels) depth result stack
  | .lowered args stack depth result => args.map Value.type = callee.fn.declaration.params ∧
      BranchTyped (targetTypes callee labels).tail depth result stack
  | .trapped args _ _ => args.map Value.type = callee.fn.declaration.params
  | .body args stack ops => args.map Value.type = callee.fn.declaration.params ∧
      ops.all (MemoryTarget.supportedOpAt mem.extent.growthEnabled (exitLabels labels)) = true ∧ Typed callee types (targetTypes callee labels) stack ops ∧
      FromCode callee ops
  | .ifBlock args saved type arm rest =>
      args.map Value.type = callee.fn.declaration.params ∧
      arm.all (MemoryTarget.supportedOpAt mem.extent.growthEnabled (true :: exitLabels labels)) = true ∧ FromCode callee arm ∧
      Typed callee type.toList (type.toList :: (targetTypes callee labels)) [] arm ∧
      rest.all (MemoryTarget.supportedOpAt mem.extent.growthEnabled (exitLabels labels)) = true ∧ FromCode callee rest ∧
      ∀ vs : List Value, vs.map Value.type = type.toList → Typed callee types (targetTypes callee labels) (saved ++ vs) rest
  | .arm args saved type phase rest =>
      args.map Value.type = callee.fn.declaration.params ∧ InLabel args phase ∧
      ReadyAt mem host site callee .exit type.toList (⟨type.toList, true⟩ :: labels) phase ∧
      rest.all (MemoryTarget.supportedOpAt mem.extent.growthEnabled (exitLabels labels)) = true ∧ FromCode callee rest ∧
      ∀ vs : List Value, vs.map Value.type = type.toList → Typed callee types (targetTypes callee labels) (saved ++ vs) rest
  | .loop args saved type body phase rest =>
      args.map Value.type = callee.fn.declaration.params ∧ InLabel args phase ∧
      ReadyAt mem host site callee (.loop type body) type.signature.results
        (⟨type.signature.params, false⟩ :: labels) phase ∧
      (type.op body :: rest).all (MemoryTarget.supportedOpAt mem.extent.growthEnabled (exitLabels labels)) = true ∧
      LoopReady callee types labels saved type body rest ∧
      FromCode callee (type.op body :: rest)
  | .restart args payload => args.map Value.type = callee.fn.declaration.params ∧
      match scope with
      | .exit => False
      | .loop type _ => payload.map Value.type = type.signature.params
  | .child args saved child phase rest =>
      args.map Value.type = callee.fn.declaration.params ∧
      site.memoryLookup child.address = some child.fn ∧ child.Allocated base ∧
      (∀ out, phase ≠ .done out) ∧ ReadyAt mem host site child .exit child.fn.declaration.results [] phase ∧
      rest.all (MemoryTarget.supportedOpAt mem.extent.growthEnabled (exitLabels labels)) = true ∧ FromCode callee rest ∧
      ∀ vs : List Value, vs.map Value.type = child.fn.declaration.results → Typed callee types (targetTypes callee labels) (saved ++ vs) rest
  | .hostInvoke args saved target operands rest =>
      args.map Value.type = callee.fn.declaration.params ∧
      target.Allocated base ∧ target.Arguments operands ∧ target.Contract mem host ∧
      rest.all (MemoryTarget.supportedOpAt mem.extent.growthEnabled (exitLabels labels)) = true ∧ FromCode callee rest ∧
      ∀ vs : List Value, target.TypedResult (.values vs) → Typed callee types (targetTypes callee labels) (saved ++ vs) rest
  | .exit args out => args.map Value.type = callee.fn.declaration.params ∧ resultTyped types out
  | .done out => resultTyped types out

abbrev Ready {H : Type} {base : Store H} (mem : Memory32 base) (host : HostSemantics H) (site : IndirectSite)
    (callee : MemoryTarget) : Phase H → Prop :=
  ReadyAt mem host site callee .exit callee.fn.declaration.results []

def frameCode : Bool → Nat → Frame → List Admin → List Admin
  | true, arity, frame, body => [.frame arity frame body]
  | false, _, _, body => body

/-- Function activation rendering and label-only rendering use the same
active body. Only actual calls install a native frame in rendered execution. -/
def renderUnder {H : Type} (callee : MemoryTarget) (arity : Nat) (boxed : Bool) (scope : Scope) : Phase H → List Admin
  | .invoke args => values args ++ [.invoke callee.address]
  | .body args stack ops => frameCode boxed arity (callee.fn.declaration.frame args)
      [.label (scope.branchArity arity) scope.continuation (values stack ++ code ops)]
  | .ifBlock args saved type arm rest => frameCode boxed arity (callee.fn.declaration.frame args)
      [.label (scope.branchArity arity) scope.continuation (values saved ++ .source (.block (blockType type) (expr arm)) :: code rest)]
  | .arm args saved type phase rest => frameCode boxed arity (callee.fn.declaration.frame args)
      [.label (scope.branchArity arity) scope.continuation (values saved ++ renderUnder callee type.toList.length false .exit phase ++ code rest)]
  | .loop args saved type body phase rest => frameCode boxed arity (callee.fn.declaration.frame args)
      [.label (scope.branchArity arity) scope.continuation
        (values saved ++ renderUnder callee type.signature.results.length false (.loop type body) phase ++ code rest)]
  | .restart args payload => frameCode boxed arity (callee.fn.declaration.frame args)
      (values payload ++ expression scope.continuation)
  | .child args saved child phase rest => frameCode boxed arity (callee.fn.declaration.frame args)
      [.label (scope.branchArity arity) scope.continuation (values saved ++ renderUnder child child.fn.declaration.results.length true .exit phase ++ code rest)]
  | .hostInvoke args saved target operands rest => frameCode boxed arity (callee.fn.declaration.frame args)
      [.label (scope.branchArity arity) scope.continuation (values (saved ++ operands) ++ .invoke target.address :: code rest)]
  | .branch args stack depth _ rest => frameCode boxed arity (callee.fn.declaration.frame args)
      [.label (scope.branchArity arity) scope.continuation (values stack ++ .source (.br depth) :: code rest)]
  | .lowered args stack depth _ => frameCode boxed arity (callee.fn.declaration.frame args)
      (values stack ++ [.source (.br depth)])
  | .trapped args stack rest => frameCode boxed arity (callee.fn.declaration.frame args)
      [.label (scope.branchArity arity) scope.continuation (values stack ++ .trap :: rest)]
  | .exit args out => frameCode boxed arity (callee.fn.declaration.frame args) (result out)
  | .done out => result out

abbrev renderAt {H : Type} (callee : MemoryTarget) (arity : Nat) : Phase H → List Admin :=
  renderUnder callee arity true .exit

abbrev render {H : Type} (callee : MemoryTarget) : Phase H → List Admin :=
  renderAt callee callee.fn.declaration.results.length

def afterBrIf {H : Type} (args stack : List Value) (depth : LabelIdx) (result : List NumType) (rest : List Graph.Memory32.Op)
    (guard : BitVec 32) : Phase H :=
  if guard = 0 then .body args stack rest else .branch args stack depth result rest

def afterArm {H : Type} (args saved : List Value) (type : Option NumType) (rest : List Graph.Memory32.Op) :
    Phase H → Phase H
  | .exit _ (.values vs) => .body args (saved ++ vs) rest
  | .exit _ .trap => .trapped args saved (code rest)
  | .lowered _ stack depth result => .branch args (saved ++ stack) depth result rest
  | phase => .arm args saved type phase rest

def afterLoop {H : Type} (args saved : List Value) (type : LoopType) (body rest : List Graph.Memory32.Op) :
    Phase H → Phase H
  | .restart _ payload => .body args (saved ++ payload) (type.op body :: rest)
  | .exit _ (.values vs) => .body args (saved ++ vs) rest
  | .exit _ .trap => .trapped args saved (code rest)
  | .lowered _ stack depth result => .branch args (saved ++ stack) depth result rest
  | phase => .loop args saved type body phase rest

def afterChild {H : Type} (args saved : List Value) (child : MemoryTarget) (rest : List Graph.Memory32.Op) : Phase H → Phase H
  | .done (.values vs) => .body args (saved ++ vs) rest
  | .done .trap => .trapped args saved (code rest)
  | phase => .child args saved child phase rest

def configIn {H : Type} {base : Store H} (mem : Memory32 base) (caller : Frame)
    (saved : List Value) (tail : List Admin) (callee : MemoryTarget) (arity : Nat) (bytes : ByteArray)
    (scope : Scope) (phase : Phase H) : Config H :=
  ⟨mem.store bytes, caller, values saved ++ renderUnder callee arity true scope phase ++ tail⟩

abbrev configAt {H : Type} {base : Store H} (mem : Memory32 base) (caller : Frame)
    (saved : List Value) (tail : List Admin) (callee : MemoryTarget) (arity : Nat) (bytes : ByteArray) :=
  configIn mem caller saved tail callee arity bytes Scope.exit (H := H)

abbrev config {H : Type} {base : Store H} (mem : Memory32 base) (caller : Frame)
    (saved : List Value) (tail : List Admin) (callee : MemoryTarget) (bytes : ByteArray)
    (phase : Phase H) : Config H :=
  configAt mem caller saved tail callee callee.fn.declaration.results.length bytes phase

/-- The page count encoded as the i32 result of a size or successful grow. -/
def pages (bytes : ByteArray) : Value :=
  .int .i32 (BitVec.ofNat 32 (Execution.Memory.size bytes))

inductive EdgeIn {H : Type} {base : Store H} (mem : Memory32 base)
    (host : HostSemantics H) (site : IndirectSite) : Scope → MemoryTarget → ByteArray → Phase H → ByteArray → Phase H → Prop where
  | enter {callee bytes args} : EdgeIn mem host site .exit callee bytes (.invoke args) bytes (.body args callee.fn.initial callee.fn.code)
  | get {scope callee bytes args stack index ops v}
      (found : (callee.fn.declaration.frame args).locals[index.toNat]? = some v) :
      EdgeIn mem host site scope callee bytes (.body args stack (.ranked (.numeric (.get index)) :: ops))
        bytes (.body args (stack ++ [v]) ops)
  | load {scope callee bytes args saved offset ptr ops bits}
      (read : MemoryQuery.EdgeAt bytes offset.val (.load ptr) (.value bits)) :
      EdgeIn mem host site scope callee bytes (.body args (saved ++ [Value.int .i32 ptr]) (.load offset :: ops))
        bytes (.body args (saved ++ [Value.int .i32 bits]) ops)
  | loadTrap {scope callee bytes args saved offset ptr ops}
      (read : MemoryQuery.EdgeAt bytes offset.val (.load ptr) .trap) :
      EdgeIn mem host site scope callee bytes (.body args (saved ++ [Value.int .i32 ptr]) (.load offset :: ops))
        bytes (.trapped args saved (code ops))
  | store {scope callee bytes written args saved offset ptr word ops}
      (write : MemoryWrite.EdgeAt bytes offset.val (.store ptr word) (.written written)) :
      EdgeIn mem host site scope callee bytes (.body args (saved ++ [Value.int .i32 ptr, Value.int .i32 word]) (.store offset :: ops))
        written (.body args saved ops)
  | storeTrap {scope callee bytes args saved offset ptr word ops}
      (write : MemoryWrite.EdgeAt bytes offset.val (.store ptr word) .trap) :
      EdgeIn mem host site scope callee bytes (.body args (saved ++ [Value.int .i32 ptr, Value.int .i32 word]) (.store offset :: ops))
        bytes (.trapped args saved (code ops))
  | size {scope callee bytes args stack ops} :
      EdgeIn mem host site scope callee bytes (.body args stack (.size :: ops)) bytes (.body args (stack ++ [pages bytes]) ops)
  | grow {scope callee bytes grown args saved delta ops} (enabled : mem.extent.growthEnabled = true)
      (move : MemoryGrow.Edge (mem.current bytes) (.request delta) (.grown grown)) :
      EdgeIn mem host site scope callee bytes (.body args (saved ++ [Value.int .i32 delta]) (.grow :: ops))
        grown (.body args (saved ++ [pages bytes]) ops)
  | growFail {scope callee bytes args saved delta ops} :
      EdgeIn mem host site scope callee bytes (.body args (saved ++ [Value.int .i32 delta]) (.grow :: ops))
        bytes (.body args (saved ++ [Value.int .i32 (-1)]) ops)
  | call {scope callee child bytes args saved operands target rest}
      (link : site.MemoryDirect (base := base) callee target child)
      (typed : operands.map Value.type = target.declaration.params) :
      EdgeIn mem host site scope callee bytes (.body args (saved ++ operands) (.ranked (.call target) :: rest))
        bytes (.child args saved child (.invoke operands) rest)
  | callHost {scope callee bytes args saved operands target rest hostCode}
      (link : MemoryDirectHost mem host callee target hostCode)
      (typed : operands.map Value.type = target.declaration.params) :
      EdgeIn mem host site scope callee bytes (.body args (saved ++ operands) (.ranked (.call target) :: rest))
        bytes (.hostInvoke args saved (Site.directTarget target hostCode) operands rest)
  | callIndirect {scope callee child bytes args saved operands index signature selector rest}
      (lookup : (site.memorySite index signature).Lookup base selector (some (.memory child)))
      (typed : operands.map Value.type = signature.params) :
      EdgeIn mem host site scope callee bytes (.body args ((saved ++ operands) ++ [Value.int .i32 selector])
        (.callIndirect index signature :: rest)) bytes (.child args saved child (.invoke operands) rest)
  | callIndirectHost {scope callee target bytes args saved operands index signature selector rest}
      (lookup : (site.memorySite index signature).Lookup base selector (some (.host target)))
      (typed : operands.map Value.type = signature.params) :
      EdgeIn mem host site scope callee bytes (.body args ((saved ++ operands) ++ [Value.int .i32 selector])
        (.callIndirect index signature :: rest)) bytes (.hostInvoke args saved target operands rest)
  | indirectTrap {scope callee bytes args stack index signature selector rest}
      (lookup : (site.memorySite index signature).Lookup base selector none) :
      EdgeIn mem host site scope callee bytes (.body args (stack ++ [Value.int .i32 selector])
        (.callIndirect index signature :: rest)) bytes (.trapped args stack (code rest))
  | hostReturned {scope callee target bytes written args saved operands rest vs} (live : mem.Live written)
      (typed : target.TypedResult (.values vs))
      (answer : host target.code (mem.store bytes) operands (.returned (mem.store written) (.values vs))) :
      EdgeIn mem host site scope callee bytes (.hostInvoke args saved target operands rest)
        written (.body args (saved ++ vs) rest)
  | hostTrapped {scope callee target bytes written args saved operands rest} (live : mem.Live written)
      (answer : host target.code (mem.store bytes) operands (.returned (mem.store written) .trap)) :
      EdgeIn mem host site scope callee bytes (.hostInvoke args saved target operands rest)
        written (.trapped args saved (code rest))
  | hostDiverged {scope callee target bytes args saved operands rest}
      (answer : host target.code (mem.store bytes) operands .diverged) :
      EdgeIn mem host site scope callee bytes (.hostInvoke args saved target operands rest)
        bytes (.hostInvoke args saved target operands rest)
  | brIf {scope callee bytes args stack depth result rest guard} :
      EdgeIn mem host site scope callee bytes (.body args (stack ++ [Value.int .i32 guard])
        (.ranked (.brIf depth result) :: rest)) bytes (afterBrIf args stack depth result rest guard)
  | branchDone {callee bytes args scratch payload result rest} (typed : payload.map Value.type = result) :
      EdgeIn mem host site .exit callee bytes (.branch args (scratch ++ payload) ⟨0⟩ result rest) bytes (.exit args (.values payload))
  | branchLower {scope callee bytes args stack depth result rest} (outer : 0 < depth.toNat) :
      EdgeIn mem host site scope callee bytes (.branch args stack depth result rest)
        bytes (.lowered args stack (lowerLabel depth) result)
  | ifSelect {scope callee bytes args saved type left right rest guard} :
      EdgeIn mem host site scope callee bytes (.body args (saved ++ [Value.int .i32 guard]) (.if_ type left right :: rest))
        bytes (.ifBlock args saved type (selectArm guard left right) rest)
  | ifEnter {scope callee bytes args saved type arm rest} :
      EdgeIn mem host site scope callee bytes (.ifBlock args saved type arm rest) bytes (.arm args saved type (.body args [] arm) rest)
  | armStep {scope callee bytes written args saved type phase next rest}
      (entered : InLabel args phase) (move : EdgeIn mem host site .exit callee bytes phase written next) :
      EdgeIn mem host site scope callee bytes (.arm args saved type phase rest) written (afterArm args saved type rest next)
  | loopEnter {scope callee bytes args saved params type body rest}
      (typed : params.map Value.type = type.signature.params) :
      EdgeIn mem host site scope callee bytes (.body args (saved ++ params) (type.op body :: rest))
        bytes (.loop args saved type body (.body args params body) rest)
  | loopRestart {callee bytes args scratch payload type body rest}
      (typed : payload.map Value.type = type.signature.params) :
      EdgeIn mem host site (.loop type body) callee bytes
        (.branch args (scratch ++ payload) ⟨0⟩ type.signature.params rest) bytes (.restart args payload)
  | loopStep {scope callee bytes written args saved type body phase next rest}
      (entered : InLabel args phase) (move : EdgeIn mem host site (.loop type body) callee bytes phase written next) :
      EdgeIn mem host site scope callee bytes (.loop args saved type body phase rest)
        written (afterLoop args saved type body rest next)
  | child {scope callee child bytes written args saved phase next rest}
      (move : EdgeIn mem host site .exit child bytes phase written next) :
      EdgeIn mem host site scope callee bytes (.child args saved child phase rest)
        written (afterChild args saved child rest next)
  | erase {scope callee bytes args stack kept removed before cut rest}
      (split : stack = kept ++ removed) (suffix : before = cut ++ rest) (active : removed ≠ [] ∨ cut ≠ []) :
      EdgeIn mem host site scope callee bytes (.trapped args stack before) bytes (.trapped args kept rest)
  | labelDone {scope callee bytes args vs} : EdgeIn mem host site scope callee bytes (.body args vs []) bytes (.exit args (.values vs))
  | labelTrap {scope callee bytes args} : EdgeIn mem host site scope callee bytes (.trapped args [] []) bytes (.exit args .trap)
  | frameDone {scope callee bytes args out} : EdgeIn mem host site scope callee bytes (.exit args out) bytes (.done out)

abbrev Edge {H : Type} {base : Store H} (mem : Memory32 base) (host : HostSemantics H) (site : IndirectSite) :=
  EdgeIn mem host site Scope.exit

end Silmaril.Wasm.Institution.Operational.HostCall.Lime1.MemoryCallee
