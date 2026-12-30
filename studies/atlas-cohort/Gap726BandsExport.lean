import Gap726

/-- The table in Gap726.multiples. A missing upper multiplier is unbounded.
Failed offsets include the first endpoint and exclude the second. -/
def main : IO Unit := do
  IO.println "first_multiplier,last_multiplier,failed_from,failed_until"
  for b in AtlasFrontier.Short16.LLRRRLRLRRLLLR.bands do
    let hi := if b.hi == 0 then "" else toString b.hi
    for (a,z) in b.failed do
      IO.println s!"{b.lo},{hi},{a},{z}"
