# Lean 4 Mathematics Handbook

**EN-2026-12 · English companion · Compatibility project**

This copy uses Lean and mathlib **v4.37.1**. It contains 268 modules under `Handbook_EN/`. The file `Handbook_EN.lean` imports every one of them.

## Match a page to the code

The tab at the top of a shaded box gives the path. Search the file for the first line of the example. The markers `-- BOOK: begin` and `-- BOOK: end` identify the printed passages in the reference project. Surrounding declarations, imports and open namespaces can matter. Check the whole file first. Appendix D contains deliberate error demonstrations with tests that check the diagnostic.

- For a first proof, open `C03_Setup/S01_FirstProof.lean`.
- For a problem, use the chapter number. Problem 07 has its own statement and solution in the book. Its Lean proof lives in `Workshop/W07.lean`.
- For the sum of cubes, follow `C44_CaseStudy/S02_Explore.lean` back to the earlier proofs it imports.
- For the research reports, open `Afterword/Frontiers.lean`, `Afterword/Shear.lean` and `Afterword/TensorGeometry.lean`. These are the handbook's worked examples. The larger research developments cited in the reports have separate dependencies and review histories.

Module paths start with `Handbook_EN`. Lean declaration names inside the files usually start with `Handbook`. A namespace need not have the same name as the directory.

## Reproduce a proof

Use elan. Run these commands in the directory with `lean-toolchain` and `lakefile.toml`.

```sh
lean --version
lake exe cache get
lake build Handbook_EN
lake env lean Handbook_EN/Workshop/W07.lean
```

For the Appendix E experiment, create a file named `Read.lean` in that directory.

```lean
import Handbook_EN.Afterword.TensorGeometry
open Handbook.TensorGeometry
#check modularWidth
#print axioms modularWidth
```

Run `lake env lean Read.lean`. The proposition involves two matrices over the integers. Their product agrees with the identity modulo a prime. The intermediate dimension cannot be smaller than the dimension of the identity. In particular there is no condition here asking for a large prime.

## Choose a project

| Purpose | Lean and mathlib | Public repository path |
|---|---|---|
| Reproduce the printed code | v4.32.0 | Root |
| Work through the adaptations | v4.37.1 | `compatibility/lean-4.37.1/` |
| Read the August 2026 examples | v4.32.0 | [First release at f80239e](https://github.com/isobe-tech/lean4-handbook-code/tree/f80239ef4e6429be593b3448bbfbd7e744d7f461/Handbook_EN) |

Each standalone download is a separate Lake project. Keep its toolchain, manifest, sources and build directory together. In VS Code open the project root you intend to use. Install the appropriate toolchain with elan if needed.

Use the reference environment to reproduce the page. For a new development, check the [Lean release notes](https://lean-lang.org/doc/reference/latest/releases/) and follow the upgrade guidance for your toolchain. In particular the [v4.33.1 notes](https://lean-lang.org/doc/reference/latest/releases/v4.33.1/) describe fixes relevant to earlier versions.

The compatibility project uses the module system. Examples of changes include the computation import in Chapter 6, a probability measure in place of a probability mass function in Chapter 27, qualified group-theory names in Chapters 29 and 31, a tangent-space identification in Chapter 36 and a meta definition in Chapter 42. Compare both the statements and the proof terms.

See the [English errata](https://github.com/isobe-tech/lean4-handbook-code/blob/main/ERRATA.md#english). When reporting a discrepancy, include the revision, file, section, `lean --version` output and the smallest example you can reproduce. The repository's MIT license covers the companion code. The book text and illustrations remain under the author's copyright.
