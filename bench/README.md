# What dropping the checks would buy

An upper bound, measured before building anything. `Checks.lean` has two loops that do nothing but
update in place: one writes every element of a 1,024-element array, one rebuilds a two-field
structure 1,024 times, pushing to its array each time. Compile it to C, then edit the C by hand to
remove the check a proof of uniqueness would make unnecessary, and time both.

    lean -c Checks.c Checks.lean && leanc -O3 -o checks Checks.c && ./checks 20000

- **Array write.** `lean_array_set` is a call into the runtime that unboxes the index, checks the
  bound and checks that the array is exclusive. Replaced by an inline function with the bound check
  kept: once with the exclusivity check, once without.
- **Structure rebuild.** `isSharedCheck = !lean_is_exclusive(b)` replaced by `0`, which also lets the
  C compiler delete the copying path.

Minimum of 11 runs, Apple M5 Max, Lean 4.36.0, machine not idle (run-to-run spread about 5%):

| | ns per 1,024 updates | against today |
|---|---|---|
| array write, as compiled today | 1,977 | |
| array write, inlined, exclusivity check kept | 1,880 | -5% |
| array write, inlined, no exclusivity check | 1,807 | -9% |
| structure rebuild, as compiled today | 2,721 | |
| structure rebuild, no shared check | 2,485 | -9% |

So in loops that are nothing but in-place updates, dropping the checks is worth about 9%, and for the
array write half of that comes from inlining, which needs no proof at all. Code that does anything
else between updates gains less. This is the benefit side of a change whose cost side is that a
wrong verdict stops costing a copy and starts costing memory safety.
