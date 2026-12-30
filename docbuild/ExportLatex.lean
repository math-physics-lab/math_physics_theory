import DocsLatex.Export

/-!
Writes the LaTeX for the declarations in the docs. Run by `build_docs.py` as a script, from
`docbuild/`, since the notation rules only work in Lean's own process:

    DOCS_JSON=<docs.json> LATEX_JSON=<output> lake env lean ExportLatex.lean
-/

run_meta do
  let some docs ← IO.getEnv "DOCS_JSON" | throwError "DOCS_JSON is not set"
  let some output ← IO.getEnv "LATEX_JSON" | throwError "LATEX_JSON is not set"
  DocsLatex.exportLatex docs output
