module

public import Unique

/-!
# From a file that uses the module system

The checker's own code is all `meta`: it runs while a file that imports it is compiled and is not
part of what that file's program needs at run time. A program whose files are all `module`s
therefore gets the annotation, the markers and the check without Lean's compiler being linked into
it. `scripts/test` reads this file's C to confirm that.
-/

@[expose] public section

namespace UniqueTest.Module

def bump (xs : @* ByteArray) (i : Nat) : @* ByteArray := xs.set! i 0

/--
error: `UniqueTest.Module.bump` needs `xs` to be unique, but `xs` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
def twice (xs : @* ByteArray) : ByteArray × ByteArray := (bump xs 0, bump xs 1)

end UniqueTest.Module
