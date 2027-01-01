import LeanChecker
open Lean

-- Replay the three roots against imports exactly as the pinned checker does,
-- leaving their submodules to the separate, explicit batches.
#eval do
  for n in [`Switch56,`Sweep56,`SwitchJoin] do
    replayFromImports n
    IO.println s!"replayed {n}"
