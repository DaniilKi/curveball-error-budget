Lean 4.35.0-rc3, Mathlib revision c55e6e786f49471c72fbddbec5415808896aec1e (inputRev in the lake manifest of conjecture-E/agent3/lean, the project used by claude/papers/hardening/tools/leanrun.sh).
Nine files, each self-contained (imports specific Mathlib modules only), each with its compiler output <File>.out ending "leanrun: exit 0":
TimeChange, CurveballTheorem1, ForcedStructure, ProductGap, BlockArithmetic, Numerics6, Numerics18b, TVCriterion, GapEigen.
All #print axioms lines are [propext, Classical.choice, Quot.sound] or a subset; no sorry, no native_decide, no new axiom.
Compile one file at a time (never in a loop; Numerics18b needs about 75 s and 1-2 GB, ProductGap about 60 s):
  bash claude/papers/hardening/tools/leanrun.sh <abs path>/File.lean
Outside this workspace: from a Lean project with that Mathlib revision, `lake env lean -j 1 -M 6000 File.lean`.
superseded/ holds earlier or unsafe files (see its README.md); do not compile Numerics18.lean.DO-NOT-COMPILE (over 10 GB).
