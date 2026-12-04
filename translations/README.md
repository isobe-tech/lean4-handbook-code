# Lean 4 Mathematics Handbook — companion code for the six translations

This project contains the Lean examples printed in the December 2026 first editions of the six translations. The same files serve all six editions.

| Edition | Errata |
|---|---|
| 한국어 | [한국어판](../ERRATA.md#ko) |
| Deutsch | [Deutsche Ausgabe](../ERRATA.md#de) |
| Français | [Édition française](../ERRATA.md#fr) |
| Italiano | [Edizione italiana](../ERRATA.md#it) |
| Español | [Edición en español](../ERRATA.md#es) |
| हिंदी | [हिंदी संस्करण](../ERRATA.md#hi) |

## Build the examples

Install Lean through [elan](https://lean-lang.org/install/), then run these commands:

```sh
git clone https://github.com/isobe-tech/lean4-handbook-code.git
cd lean4-handbook-code/translations
lake exe cache get
lake build
```

Both Lean and mathlib are pinned to v4.32.0. Open the `translations/` directory in your editor, or run the commands from that directory. Paths printed on code blocks are relative to it. For example, `Handbook/C07_Equations/S01_Quadratic.lean` contains the quadratic bounds from Chapter 7. Code between `-- BOOK: begin` and `-- BOOK: end` markers is reproduced in the books. The complete file provides its imports and namespace.

To check an individual file, including an example outside the default build target, run `lake env lean FILE` from `translations/` with the path printed in the book. Appendix D's intentionally failing examples are checked with `#guard_msgs`.

The code is distributed under the [MIT license](../LICENSE). Report a book error using the instructions for your language in the [errata](../ERRATA.md).
