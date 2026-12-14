module

public import Silmaril.Wasm.Execution.ForthLinked.Bytes
public import Silmaril.Wasm.Execution.ForthLinked.Spec
public import Silmaril.Wasm.Execution.Core.Entry.Defs
public import Silmaril.Wasm.SingleThreaded.Exec.InvokeRun
public import Silmaril.Wasm.Binary.Core.DecodeSound
import Silmaril.Proofs.Wasm.Execution.ForthLinked.Bytes
import Silmaril.Proofs.Wasm.Execution.ForthLinked.Link
import Silmaril.Proofs.Wasm.Execution.ForthLinked.Invoke
import Silmaril.Proofs.Wasm.Execution.ForthLinked.Source
import Silmaril.Proofs.Wasm.Execution.ForthLinked.Providers
import Silmaril.Proofs.Wasm.Execution.ForthLinked.Adequacy

/-! # Linking the packed Forth interpreter to a supplied Wasm module -/

public section
namespace Silmaril.Wasm.Execution.ForthLinked

open Core Numerics Validation
open ForthVM (Cell)
open SingleThreaded (profile GrowOracle)
open SingleThreaded.Det (noHost)

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {fi : FuncInst H}
  {a b : Nat} {code input : Cell} {r : Result}

/-! ## Module bytes and validation -/

theorem decode_eq : Binary.Core.decode? bytes = some module :=
  Proofs.decode_eq

theorem encodes : Binary.Core.Encodes bytes.data.toList module :=
  Binary.Core.decode?_sound decode_eq

theorem valid : ModuleOk module moduleType :=
  Proofs.valid

/-! ## Instantiation and named import resolution -/

/-- No start or initialization remains to run. The import can be at any valid address. -/
theorem instantiate (P : Profile) (host : HostSemantics H)
    (ha : ExternAddrOk s (.func a) (.func wordType)) :
    Instantiate P host s module [.func a]
      ⟨linked s a, {module := modInst a s.funcs.length}, []⟩ :=
  Proofs.instantiate P host ha

theorem export_eq (a b : Nat) : Game.Accept.exportFunc? (modInst a b) "eval" = some b := rfl

theorem linked_ok (hs : StoreOk s) (ha : ExternAddrOk s (.func a) (.func wordType)) :
    StoreOk (linked s a) :=
  Proofs.linked_ok hs ha

/-- In particular, the imported function still executes in its own module. -/
theorem preserved {i : Nat} (a : Nat) (hf : s.funcs[i]? = some fi) :
    (linked s a).funcs[i]? = some fi :=
  Proofs.preserved a hf

theorem installed (hf : s.funcs[a]? = some fi) : Installed (linked s a) a s.funcs.length :=
  Proofs.installed hf

/-- Checked resolution agrees with Core export lookup and requires a Wasm body. -/
theorem resolveWord?_iff {dict : ModuleInst} :
    resolveWord? s dict = some a ↔ Game.Accept.exportFunc? dict "word" = some a ∧
      ∃ mi fn, s.funcs[a]? = some ⟨wordType, mi, .wasm fn⟩ :=
  Proofs.resolveWord?_iff

/-- Input may be the ready instance of any provider, after its own imports,
segments and start. Linking preserves the import and establishes the run invariant. -/
theorem link_word (P : Profile) (host : HostSemantics H) {dict : Entry.Ready H}
    (h : resolveWord? dict.store dict.instance_ = some a) :
    let s := linked dict.store a
    let b := dict.store.funcs.length
    Entry.ReadyAfter P host ⟨dict.store, module, [.func a]⟩ ⟨s, modInst a b⟩ ∧
    resolveWord? s dict.instance_ = some a ∧ Installed s a b :=
  Proofs.link_word P host h

theorem word_invoke_ok {dict : ModuleInst} (h : resolveWord? s dict = some a) (x : Cell) :
    InvokeOk s a [.i32 x] :=
  Proofs.word_invoke_ok h x

/-! ## From a packed source execution to a Core invocation -/

/-- The dispatch tree implements the independently specified Forth instruction. -/
theorem action_eq (code : Cell) (st : ForthVM.Stack) :
    ForthVM.action code st = instruction code st :=
  Proofs.action_eq code st

theorem invoke_ok (hi : Installed s a b) (code input : Cell) :
    InvokeOk s b [.i32 code, .i32 input] :=
  Proofs.invoke_ok hi code input

theorem invoke_typed (hs : StoreOk s) (hi : Installed s a b) (code input : Cell) :
    ConfigOk (invoke s b [.i32 code, .i32 input]) [.num (.int .i64)] :=
  Proofs.invoke_typed hs hi code input

/-- Every finite open-machine run is a run of the exported Core function.
The final store is shared, including on a trap or an exception. -/
theorem invoke_steps (keep : KeepsFunctions host) (hi : Installed s a b)
    (run : Runs P host a s code (.one input) t r) :
    Steps P host (invoke s b [.i32 code, .i32 input]) ⟨t, {}, r.toAdmin⟩ :=
  Proofs.invoke_steps keep hi run

/-- The installed code can be reused even after a stateful or trapping call. -/
theorem installed_after {c c' : Config H} (keep : KeepsFunctions host)
    (hi : Installed c.store a b) (run : Steps P host c c') : Installed c'.store a b :=
  Proofs.installed_of_prefix hi
    (Proofs.steps_prefix keep run)

/-- Agreement even on programs containing an unreachable seven. -/
theorem closed_runs (code input : Cell) (ok : ForthVM.spec code input ≠ -1) :
    Runs P host a s code (.one input) s (.values [.i64 (ForthVM.spec code input)]) :=
  Proofs.closed_runs code input ok

theorem closed_steps (hi : Installed s a b) (ok : ForthVM.spec code input ≠ -1) :
    Steps P host (invoke s b [.i32 code, .i32 input]) ⟨s, {}, vals [.i64 (ForthVM.spec code input)]⟩ :=
  Proofs.closed_steps hi ok

/-- A pure word model is applicable when the real export realizes it in the
linked store. This supplies an open-machine run for every packed program. -/
theorem pure_runs {word : Cell → Cell}
    (realizes : ∀ x, Steps P host (invoke s a [.i32 x]) ⟨s, {}, vals [.i32 (word x)]⟩)
    (code input : Cell) :
    Runs P host a s code (.one input) s (.values [.i64 (pureSpec word code input)]) :=
  Proofs.pure_runs realizes code input

/-- A local invocation contract suffices for every eight-digit program. -/
theorem exists_run {I : Store H → Prop} (word : WordFinishesOn P host a I) (hs : I s)
    (code input : Cell) : ∃ t r, Runs P host a s code (.one input) t r :=
  Proofs.exists_run word hs code input

/-! ## Deterministic host-free execution -/

/-- At a deterministic profile without host calls, the witnessed run gives
exactly all finite Core observations, down to the final frame and store. -/
theorem finishes_iff {o : GrowOracle} {q : Result} {dest : Config H}
    (hi : Installed s a b) (h : Runs (profile o) noHost a s code (.one input) t r) :
    Entry.Finishes (profile o) noHost (invoke s b [.i32 code, .i32 input]) dest q ↔
      dest = ⟨t, {}, r.toAdmin⟩ ∧ q = r :=
  Proofs.finishes_iff hi h

/-- Soundness and completeness for a terminating dictionary in a deterministic,
host-free Core profile. The invariant may describe mutable state. -/
theorem adequate {I : Store H → Prop} {o : GrowOracle} (hi : Installed s a b)
    (word : WordFinishesOn (profile o) noHost a I) (hs : I s) :
    Runs (profile o) noHost a s code (.one input) t r ↔
    Entry.Finishes (profile o) noHost (invoke s b [.i32 code, .i32 input]) ⟨t, {}, r.toAdmin⟩ r :=
  Proofs.adequate hi word hs

theorem not_diverges {o : GrowOracle} (hi : Installed s a b)
    (run : Runs (profile o) noHost a s code (.one input) t r) :
    ¬ Diverges (profile o) noHost (invoke s b [.i32 code, .i32 input]) :=
  Proofs.not_diverges hi run

/-- On a well-formed store a sufficient fuel exists for the executable Core
interpreter. The bound depends on the provider. -/
theorem runInvoke_complete {o : GrowOracle} (hs : StoreOk s) (hi : Installed s a b)
    (run : Runs (profile o) noHost a s code (.one input) t r) :
    ∃ fuel, SingleThreaded.Exec.runInvoke? o fuel s b [.i32 code, .i32 input] =
      some (⟨t, {}, r.toAdmin⟩, true, some r) :=
  Proofs.runInvoke_complete hs hi run

/-! ## Two concrete Wasm dictionaries -/

theorem example_decode_eq (e : Example) : Binary.Core.decode? e.bytes = some e.module :=
  Proofs.example_decode_eq e

theorem example_valid (e : Example) : ModuleOk e.module exampleType :=
  Proofs.example_valid e

theorem example_instantiate (P : Profile) (host : HostSemantics H) (e : Example) :
    Instantiate P host {} e.module [] ⟨e.store H, {module := exampleInst}, []⟩ :=
  Proofs.example_instantiate P host e

theorem example_store_ok (e : Example) (H : Type) : StoreOk (e.store H) :=
  Proofs.example_store_ok e H

theorem example_export_eq : Game.Accept.exportFunc? exampleInst "word" = some 0 := rfl

theorem example_import_ok (e : Example) (H : Type) :
    ExternAddrOk (e.store H) (.func 0) (.func wordType) :=
  .func (fi := ⟨wordType, exampleInst, .wasm e.func⟩) rfl

theorem example_resolves (e : Example) (H : Type) : resolveWord? (e.store H) exampleInst = some 0 :=
  resolveWord?_iff.mpr ⟨example_export_eq, exampleInst, e.func, rfl⟩

theorem example_word_steps {e : Example} {mi : ModuleInst}
    (h : s.funcs[a]? = some ⟨wordType, mi, .wasm e.func⟩) (x : Cell) :
    Steps P host (invoke s a [.i32 x]) ⟨s, {}, vals [.i32 (e.apply x)]⟩ :=
  Proofs.example_word_steps h x

theorem example_runs (P : Profile) (host : HostSemantics H) (e : Example) (code input : Cell) :
    let s := linked (e.store H) 0
    Runs P host 0 s code (.one input) s (.values [.i64 (pureSpec e.apply code input)]) :=
  Proofs.example_runs P host e code input

/-- Both example modules realize their word on every input, at any profile and host. -/
theorem example_invoke_steps (P : Profile) (host : HostSemantics H) (e : Example) (code input : Cell) :
    let s := linked (e.store H) 0
    Steps P host (invoke s 1 [.i32 code, .i32 input])
      ⟨s, {}, vals [.i64 (pureSpec e.apply code input)]⟩ :=
  Proofs.example_invoke_steps P host e code input

end Silmaril.Wasm.Execution.ForthLinked
