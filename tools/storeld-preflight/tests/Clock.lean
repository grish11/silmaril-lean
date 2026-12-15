module

meta import all StoreldPreflight
meta import Silmaril.Elf.Link.Storeld.Example.Files.Defs

open StoreldPreflight

private meta def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private meta def testClock : IO Unit := IO.FS.withTempDir fun dir => do
  require ((← dumpFixtures dir.toString) == 0) "could not dump STORELD fixtures"
  let admission := dir / "admission"
  let loader := dir / "recorder"
  let marker := dir / "loader-ran"
  IO.FS.writeFile loader "#!/bin/sh\nprintf yes > \"$4\"\nexit 73\n"
  let chmod ← IO.Process.output { cmd := "chmod", args := #["+x", loader.toString] }
  require (chmod.exitCode == 0) "could not enable the fixture loader"
  let some root := pathString? Silmaril.Elf.Link.Storeld.Example.rootImage.name
    | throw (IO.userError "invalid fixture root path")
  let opts : Options := {
    fsRoot := some (dir / "ok").toString
    unsafeDispatch := true
    loader := some loader.toString
    root := some root
    args := [marker.toString]
    kairosStore := some (admission / "kairos.store").toString
    kairosCert := some (admission / "kairos.cert").toString
    chronosStore := some (admission / "chronos.store").toString
    chronosCert := some (admission / "chronos.cert").toString }
  let samples ← IO.mkRef 0
  let time ← IO.mkRef 1500
  let clock := do samples.modify (· + 1); pure (some (← time.get))
  let readAcrossExpiry := fun base root => do
    let files ← readSnapshot base root
    time.set 2000
    pure files
  require ((← runWithClock opts clock readAcrossExpiry) == 126)
    "a witness expiring during snapshot work must be refused"
  require ((← samples.get) == 1 && !(← marker.pathExists))
    "initial Chronos refusal should use one late reading and never spawn"

  samples.set 0
  let dispatchClock := do
    samples.modify (· + 1)
    pure (some (if (← samples.get) == 1 then 1500 else 2000))
  let lateStatus ← runWithClock opts dispatchClock readSnapshot
  require (lateStatus == 126)
    s!"late dispatch must refuse (status {lateStatus}, samples {← samples.get})"
  require ((← samples.get) == 2 && !(← marker.pathExists))
    "expiry at the final gate should prevent spawn"

  samples.set 0
  require ((← runWithClock { opts with pin := some 0 } clock readSnapshot) == 126)
    "a wrong root pin must refuse before Chronos"
  require ((← samples.get) == 0 && !(← marker.pathExists))
    "the clock should not be sampled before preflight's digest checks"

  require ((← runWithClock { opts with now := some 2000 } clock readSnapshot) == 126)
    "fixed expiry must refuse"
  require ((← samples.get) == 0 && !(← marker.pathExists))
    "explicit --now must not read the live clock on refusal"
  require ((← runWithClock { opts with now := some 1500 } clock readAcrossExpiry) == 73)
    "explicit --now must use the fixed time and pass through the loader status"
  require ((← samples.get) == 0 && (← marker.pathExists))
    "explicit --now must not read the live clock on acceptance"
  IO.FS.removeFile marker

  time.set 1500
  require ((← runWithClock opts clock readSnapshot) == 73)
    "a witness valid at both live readings must launch"
  require ((← samples.get) == 2 && (← marker.pathExists))
    "live dispatch must recheck time and start the loader only on success"
  IO.println "STORELD dispatch clock regressions passed"

#eval testClock
