# Mathematical Physics Theory

A Lean library of definitions and theorems from mathematical physics.

## Building

Install Lean via [elan](https://github.com/leanprover/elan), then:

```sh
lake exe cache get   # download prebuilt Mathlib
lake build           # build the library
```

## Tests

Tests live in `tests/`:

```sh
lake test
```

## Documentation

API docs are an [Astro](https://astro.build) site in `docs/site/`, deployed to
GitHub Pages from `main` (`.github/workflows/docs.yml`). `docbuild/` (a separate
Lake project) runs [doc-gen4](https://github.com/leanprover/doc-gen4) and exports
`docs.json`; the site renders it with the module notes. The front page is
`docs/ROOT.md`.

Build locally (Node.js version in `docs/site/.node-version`):

```sh
lake exe cache get
python3 docbuild/build_docs.py
cd docs/site && npm ci
npm run dev       # live reload at http://localhost:4321; or `npm run build`
```

When bumping Lean/Mathlib, match `rev` in `docbuild/lakefile.toml` and
`docbuild/lean-toolchain`, run `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update doc-gen4`
in `docbuild/`, and check the docs still render.

### Notation

Statements are shown as mathematics, with the Lean code behind a "Lean" toggle.
The LaTeX comes from the notation rules in `docbuild/DocsLatex/`: `Rules.lean` for
Mathlib and `Project.lean` for this library. A declaration that uses a Mathlib
constant without a rule is shown as Lean code, and the docs build lists it with
the missing constants. When adding a rule, pin its output in `Tests.lean`: a
wrong rule would misstate theorems.

The rules use [LeanTeX](https://github.com/kmill/LeanTeX), which is no longer
updated, so a copy adapted to the current Lean is in `docbuild/LeanTeX/`
(Apache-2.0); it may need fixes when bumping Lean.

### Notes

Notes for module `A.B` go in `A/B/NOTE.md`, next to `A/B.lean`. They're shown
after the module docstring and support `$...$`/`$$...$$` math, `` `name` `` links
to declarations, and Lean code blocks. A `NOTE.md` without a matching module
fails the build.
