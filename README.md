# Hamming Approximation for 3-SAT at and Beyond Half Distance

[**Jiachen Ren**](https://orcid.org/0009-0003-6606-5413) · Southwest Petroleum University, China · 2026

[Read the paper (PDF)](https://zenodo.org/records/25249046/files/sat-hamming.pdf?download=1) · [Zenodo DOI 10.5281/zenodo.25249046](https://doi.org/10.5281/zenodo.25249046) · [Download v1.0.0](https://github.com/JiachenRen/sat-hamming/releases/tag/v1.0.0) · [BibTeX](CITATION.bib)

Given a satisfiable 3-CNF on $N$ variables, can an algorithm return a word within Hamming distance $N/2$ of some satisfying assignment? The returned word may violate clauses. The deterministic polynomial-time guarantee is equivalent to $\mathrm{P}=\mathrm{NP}$. The paper also treats larger radii and randomized guarantees.

> [!IMPORTANT]
> **Citation required.** If you use this work in research, a publication, a presentation or software, you must cite **Jiachen Ren** and link the [Zenodo DOI](https://doi.org/10.5281/zenodo.25249046). Use [BibTeX](CITATION.bib) or GitHub’s **Cite this repository** button.

## Reading the proof

[Main theorem](supplement/outputs/sat-hamming/sat-hamming.tex#L51) · [Manuscript source](supplement/outputs/sat-hamming/sat-hamming.tex) · [Supplement guide](supplement/README.md) · [Verification log](supplement/outputs/sat-hamming/verification.txt)

Lean checks the first finite reduction and selected lemmas for the larger radius. The second construction’s full assembly, running time and complexity implications use written arguments. The [proof guide](supplement/outputs/sat-hamming/README.md) maps these claims to the corresponding files.

## Reproduce the checks

Run the finite checks from the repository root with Python 3.9 or later and assertions enabled. They use the standard library. Compare the results with the [published output](supplement/outputs/sat-hamming/README.md).

```sh
python -B -X utf8 supplement/outputs/sat-hamming/controls.py
```

For the Lean proofs, use Python 3.9 or later, Lean 4.12.0 and a built [Mathlib v4.12.0](https://github.com/leanprover-community/mathlib4/tree/v4.12.0). To prepare Mathlib, run `lake exe cache get` in a checkout of that tag. From the repository root, replace the two paths below with absolute paths to the Lean executable and the Mathlib directory.

```sh
python -B -X utf8 supplement/outputs/sat-hamming/verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
```

The [verification driver](supplement/outputs/sat-hamming/verify.py) compiles the local modules and replays their proofs. Look for the following line in the output.

```text
Kernel replay passed for 277 theorems from 17 local modules.
```

## Verify the archive

The [release](https://github.com/JiachenRen/sat-hamming/releases/tag/v1.0.0) includes the original Zenodo PDF and ZIP. All 25 files in [supplement/](supplement/) retain their archived paths and bytes. GitHub’s generated source archives also include the repository documentation.

Run `python -B scripts/verify.py` from the repository root to download both files from Zenodo, check their SHA-256 digests and compare every ZIP member with the checkout. The script writes no files. For an offline check, place `sat-hamming.pdf` and `sat-hamming-supplement.zip` in one directory and run `python -B scripts/verify.py --from-dir PATH` with that directory.

## Credit and licensing

Jiachen Ren (2026). *Hamming Approximation for 3-SAT at and Beyond Half Distance*. Zenodo, preprint. [https://doi.org/10.5281/zenodo.25249046](https://doi.org/10.5281/zenodo.25249046) · [Citation metadata](CITATION.cff)

The author supplied the main mathematical ideas. AI assisted with proofs, literature review, writing and computational checks.

The author’s text is licensed under [CC BY 4.0](LICENSE-CC-BY). When sharing it, credit Jiachen Ren, link the [source](https://doi.org/10.5281/zenodo.25249046) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate changes. The author’s code is licensed under the [Apache License 2.0](LICENSE). Retain applicable [notices](NOTICE) when redistributing it. Third-party material retains its own terms. The scholarly citation policy leaves the license terms unchanged.
