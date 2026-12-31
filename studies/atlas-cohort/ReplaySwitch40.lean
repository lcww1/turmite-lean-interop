import LeanChecker
open Lean

-- Replay the two roots against imports exactly as the pinned checker does,
-- leaving their submodules to the separate, explicit batches.
#eval do
  for n in [`Switch40,`Sweep40] do
    replayFromImports n
    IO.println s!"replayed {n}"
