import Unique.Summary

/-!
# Trusted summaries for operations implemented outside Lean

These functions are written in C, so the checker cannot infer what they do. Each entry is a claim
about the runtime, and the claims are the trusted part of the checker. Keep the table small.

Two kinds of entry:

* **fresh**: the result is always held by the caller alone. `Array.push` and friends update in
  place when their argument is unique and copy it when it is not, so either way the caller gets
  the only reference. Borrowed arguments are not kept.
* **reads**: nothing passed by reference is kept, and the result carries no promise.
-/

namespace Unique
open Lean

private def fresh : Summary := { result := .tracked #[] #[] }

private def reads : Summary := { result := .shared }

def primTable : Std.HashMap Name Summary := Std.HashMap.ofList [
  (``Array.mkEmpty, fresh),
  (``Array.emptyWithCapacity, fresh),
  (``Array.replicate, fresh),
  (``Array.push, fresh),
  (``Array.pop, fresh),
  (``Array.set!, fresh),
  (``Array.setIfInBounds, fresh),
  (``Array.set, fresh),
  (``Array.uset, fresh),
  (``Array.swap, fresh),
  (``Array.swapIfInBounds, fresh),
  (``Array.size, reads),
  (``Array.usize, reads),
  (``Array.get!Internal, reads),
  (`Array.get!InternalBorrowed, reads),
  (``Array.getInternal, reads),
  (`Array.getInternalBorrowed, reads),
  (``ByteArray.emptyWithCapacity, fresh),
  (``ByteArray.push, fresh),
  (``ByteArray.set!, fresh),
  (``ByteArray.set, fresh),
  (``ByteArray.uset, fresh),
  (``ByteArray.size, reads),
  (``ByteArray.usize, reads),
  (``ByteArray.get!, reads),
  (``ByteArray.get, reads),
  (``ByteArray.uget, reads)
]

end Unique
