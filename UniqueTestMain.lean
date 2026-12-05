import UniqueTest

/-!
The same drivers as the `#eval`s in the suites, compiled to native code, so the run-time evidence
does not rest on the interpreter alone. Markers print to stderr; `scripts/test` compares the
combined output with `UniqueTest/native.expected`.
-/

def main (args : List String) : IO Unit := do
  -- A run-time value, so nothing below is a compile-time constant.
  let n := args.length + 3
  let step (name : String) (value : Nat) : IO Unit := do
    IO.eprintln s!"{name} {value}"
  step "accept" (runAll n)
  step "twice" (runTwice n)
  step "alias" (runAlias n)
  step "leak" (runLeak n)
  step "lent" (runLent n)
  step "condBad" (runCondBad n)
  step "needsUnique" (runNeedsUnique n)
  step "literal" (runLiteral 1)
  step "twoFresh" (runTwoFresh n)
  step "keptAlive" (keptAlive n)
  step "viaUnknown" (runViaUnknown n)
  step "counters" (runCounters n)
  step "peekSteal" (runPeekSteal n)
  step "stealShared" (runStealShared n)
  step "taggedSteal" (runTaggedSteal n)
  step "fromShared" (runFromShared n)
  step "keepBuf" (runKeepBuf n)
  step "dupBuf" (runDupBuf n)
  step "givenAway" (runGivenAway n)
  step "elements" (runElements n)
  step "put" (runPut n)
  step "unmarked" (runUnmarked n)
  step "sameRows" (runSameRows n)
  step "addShared" (runAddShared n)
  step "twoOut" (runTwoOut n)
  step "keepRow" (runKeepRow n)
  step "twoSlots" (runTwoSlots n)
  step "lend" (runLend n)
  step "keepPart" (runKeepPart n)
  step "keepBufVia" (runKeepBufVia n)
  step "keepBoxed" (runKeepBoxed n)
  step "localStore" (runLocalStore n)
  step "closures" (runClosures n)
  step "twiceK" (runTwiceK n)
  step "reused" (runReused n)
  step "capShared" (runCapShared n)
  step "keptArg" (runKeptArg n)
  step "swapFar" (runSwapFar n)
  step "byteSetFar" (runByteSetFar n)
  step "copyFar" (runCopyFar n)
  step "prims" (runPrims n)
  step "manyBranches" (runManyBranches n)
  step "spare" (runSpare n)
  step "table" (runTable n)
  step "tableHeld" (runTableHeld n)
  step "tableImported" (runTableImported n)
  step "trueClaim" (runTrueClaim n)
  step "falseClaim" (runFalseClaim n)
  step "kept" (runKept n)
  step "stripped" (runStripped n)
  step "strippedBad" (runStrippedBad n)
  step "parts" (Parts.runParts n)
  step "useAliased" (Parts.useAliased n)
  step "keepPair" (Parts.keepPair n)
  step "useCountOf" (Parts.useCountOf n)
