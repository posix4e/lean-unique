module

public import Unique.Instrument
public import Unique.Check

/-!
# Installing the passes

`@[cpass]` adds a pass to the compiler pipeline of every module that imports this one.
-/

public meta section

namespace Unique
open Lean Compiler LCNF

/-- Markers go in before `init`, so the version saved for inlining elsewhere carries them too. -/
@[cpass] def instrumentInstaller : PassInstaller :=
  .installBefore .base `init fun _ => instrumentPass

/-- The checker reads the code right after reference counting has been made explicit. -/
@[cpass] def checkInstaller : PassInstaller :=
  .installAfter .impure `explicitRc fun _ => checkPass

end Unique
