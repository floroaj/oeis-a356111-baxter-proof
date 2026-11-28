# Naturally labelled posets of width at most two and Baxter numbers

Archived release v1.0.0: [DOI 10.5281/zenodo.24627012](https://doi.org/10.5281/zenodo.24627012).

The paper proves Michael D. Weiner’s generating-function conjecture for [OEIS A356111](https://oeis.org/A356111). It relates the ordinal-sum decomposition of the posets to the Baxter numbers via ordered two-chain partitions and nested lattice paths.

**Florian Mayer (2026)** · [Paper PDF](paper/oeis_a356111_baxter.pdf) · [LaTeX source](paper/oeis_a356111_baxter.tex)

## Verify

The Lean project pins Lean 4.36.0 and Mathlib v4.36.0. The paper describes the scope of the formalization.

```sh
cd lean
lake exe cache get
lake --wfail build
lake env lean CheckAxioms.lean
lake env lean CheckAuditAxioms.lean
lake env leanchecker --fresh Baxter
```

Run the Python checks from the repository root with Python 3.12.

```sh
python3 -I scripts/verify_a356111.py
python3 -I scripts/independent_audit.py
```

Build the PDF with `tectonic paper/oeis_a356111_baxter.tex`. The repository is distributed under the [MIT License](LICENSE).
