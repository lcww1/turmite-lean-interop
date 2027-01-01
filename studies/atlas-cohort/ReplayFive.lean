import LeanChecker
open Lean

-- The command-line prefix Five would also replay the optional histories.
#eval do
  replayFromImports `Five
  IO.println "replayed Five"
