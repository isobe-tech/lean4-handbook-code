# Lean 4 Mathematics Handbook

**EN-2026-12 · Lean and mathlib v4.37.1**

This is the compatibility project. It adapts the printed examples to the newer module system and mathlib APIs. Use the v4.32.0 project to follow the printed code line by line.

## Getting started

Install [elan](https://lean-lang.org/install/), then open the extracted directory containing `lakefile.toml`. Use a separate directory for each toolchain.

```sh
lean --version
lake exe cache get
lake build Handbook_EN
lake env lean Handbook_EN/C03_Setup/S01_FirstProof.lean
```

The last command checks an individual file. The two `#check` commands display the types of `Real.sqrt` and `Filter.Tendsto`. The archive contains project sources, the exact dependency manifest and an MIT license. Lake downloads the dependencies on the first run.

## Try a problem

Choose a chapter. For instance, to work on Problem 07, copy `Handbook_EN/Workshop/W07.lean` to a scratch file, hide the proof and try your own. Keep the imports and namespace. Reopen the original file to compare arguments.

A box is an excerpt of a file. Open the complete file for the context. Some examples in Appendix D reproduce errors on purpose with `#guard_msgs` and include the repair.

See the [revision guide](Handbook_EN/REVISION.md) for the research examples, migration notes and first-release snapshot. The first-release repository and this standalone project have different default build targets. The standalone project builds the English library only.
