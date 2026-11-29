import LeanChecker

/-!
Exact replay of the root module `ResearchMath` with the bundled checker's single-module
primitive. The `leanchecker` command line selects modules by name prefix, so
`leanchecker ResearchMath` would replay the whole library at once (which crashes, see
SETUP_RESULT.md); `replayFromImports` replays exactly the named module. Reads the built
olean only. Run from the project root: `lake env lean scripts/ReplayRoot.lean`.
Suggested by the GPT final audit (AIP-261128-1442-C).
-/

#eval do
  replayFromImports `ResearchMath
  IO.println "REPLAY_OK ResearchMath (exact root)"
