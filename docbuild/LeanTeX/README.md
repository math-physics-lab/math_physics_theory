# LeanTeX (vendored)

A LaTeX pretty printer for Lean expressions by Kyle Miller and contributors, under the Apache 2.0
license (`LICENSE`), copied from:

* <https://github.com/kmill/LeanTeX> at `d66db4582b6cb4d9fa0b6309168103a248a5fd46`;
* <https://github.com/kmill/LeanTeX-mathlib> at `02f8d141abf202f91ca634c0cac82c1a819a3095`
  (`Mathlib.lean`, from `LeanTeXMathlib/Basic.lean`).

It's vendored because upstream targets Lean 4.18. Changes from upstream:

* `RuleSyntax.lean`, `Builtins.lean`, `LatexCmd.lean`: ported to the current Lean version;
* `Defs.lean`, `Basic.lean`: `State.unsupported` records what was printed without a rule;
* `Builtins.lean`: an application without explicit arguments prints as `f`, not `f()`;
* `Mathlib.lean`: imports the files here;
* the ProofWidgets widget (`Widget.lean`) is left out.

The notation for this library's docs is in `../DocsLatex`, not here.
