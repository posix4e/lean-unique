import UniqueTest.Common

/-!
# When the fixed point does not settle

The checker iterates a batch's summaries until a round changes nothing. If its rounds run out
first, the summaries it holds are not a fixed point, and nothing may be concluded from them: the
functions are recorded as unknown, an error says so where a contract is at stake, and their
run-time markers stay even under `unique.strip`.

One round is never enough to confirm anything, so `unique.rounds 1` shows the case on a function
that needs two.
-/

set_option compiler.check true

namespace Rounds

set_option unique.rounds 1 in
set_option unique.strip true in
/--
error: the uniqueness checker did not settle on this function within its rounds (`unique.rounds`), and a `@*` contract depends on it, so nothing here is proved; split it up, raise the limit, or leave it unchecked with `set_option unique.check false in`
-/
#guard_msgs in
@[noinline] def unsettled (xs : @* Array Nat) (i : Nat) : @* Array Nat := xs.set! i 0

-- Nothing is known of `unsettled`, so this caller is not told off; the marker is what speaks.
#guard_msgs in
@[noinline] def runUnsettled (n : Nat) : Nat := let a := mk n; (unsettled a 0).size + a.size

/--
info: shared RC uniq:Rounds.unsettled/xs
---
info: 6
-/
#guard_msgs in
#eval runUnsettled 3

-- Two rounds settle the same function: accepted, and stripped.
set_option unique.rounds 2 in
set_option unique.strip true in
#guard_msgs in
@[noinline] def settled (xs : @* Array Nat) (i : Nat) : @* Array Nat := xs.set! i 0

end Rounds
