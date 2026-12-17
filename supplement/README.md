# Hamming Approximation for 3-SAT at and Beyond Half Distance

Jiachen Ren · Southwest Petroleum University, China

[ORCID](https://orcid.org/0009-0003-6606-5413)

From the extracted root, run the following command three times to typeset the article and resolve its cross-references.

    pdflatex -halt-on-error outputs/sat-hamming/sat-hamming.tex

In the arXiv bundle the TeX file is at the top level. All other files are in anc/. The proof map in outputs/sat-hamming/README.md describes the finite reduction, larger-radius lemmas and their limits. With Python 3.9 or later, Lean 4.12.0 and its built mathlib4 release, run from the supplement root or the arXiv anc/ directory.

    python -B -X utf8 outputs/sat-hamming/verify.py --lean /path/to/lean --mathlib /path/to/mathlib
    python -B -X utf8 outputs/sat-hamming/controls.py

The author's text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The author's Lean sources and other code are licensed under the [Apache License 2.0](LICENSE). Third-party material retains its original notices and terms.
