# Source concordance

Brice Pouly, [Visible prime factors under neighbouring critical divisor weights](https://doi.org/10.5281/zenodo.24578867). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 10 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `Visible_Prime_Factors.pdf`


### `visible-prime-factors/main.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 2 | 58–78 | `Exact factor observations` |
| Theorem 1.2 | 3 | 96–103 | `The cofactor and the marked list` |
| Corollary 1.3 | 3 | 112–123 | `Keeping the neighbouring mark at every cutoff` |

### `visible-prime-factors/single.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 2.1 | 5 | 4–11 | `Small factors and repeated factors` |
| Proposition 2.2 | 6 | 28–35 | `The marked simplex` |

### `visible-prime-factors/transfer.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 3.1 | 7 | 11–20 | `One free prime` |

### `visible-prime-factors/limits.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 6.1 | 14 | 4–11 | `Conditional limits from the marked model` |
| Corollary 6.2 | 15 | 27–35 | `Frequency windows` |

### `visible-prime-factors/progressions.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition A.1 | 16 | 4–10 | — |

### `visible-prime-factors/targets.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem B.1 | 17 | 12–20 | `th:targets` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
