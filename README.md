# Visible prime factors under neighbouring critical divisor weights

This Lean 4 project studies [Brice Pouly’s paper](https://doi.org/10.5281/zenodo.24578867). It is a **partial formalization** for a single prospective Palomar record. The arithmetic transfer, the conditional limit law and other open inputs are identified in the [research log](docs/findings.md). Nothing has been submitted.

The [eight-page research note](docs/mark-and-windows.pdf) ([TeX](docs/mark-and-windows.tex)) gives the arguments and links to the [proof snapshot](https://github.com/Vulkin-prog/visible-prime-factors-lean/tree/5a151e1052c9c83d6512f54139c646309fb31eef).

## Two quantitative results

Let $s$ decrease to zero and let the integer cutoff $n$ diverge at an arbitrary rate. Draw an odd prime with the paper’s weights $c_p$ through $n$, independently of the Bernoulli pool with success probabilities $q_p$. Let $D$ be the variation distance between the joint laws of the prime and the pool before and after erasing its bit. The [exact cost](VisiblePrimes/Erasure.lean) and its [leading term](VisiblePrimes/Equivalent.lean) are

$$D=\frac{\sum c_p q_p}{\sum c_p},\qquad \frac{1-n^{-s}}{s^2} D\ \longrightarrow\ \sum_{p>2}\left(\frac{\log p}{p-2}\right)^2.$$

The sums range over primes. The [constant](VisiblePrimes/Constant.lean) lies between 2.01970 and 2.01993 according to a [separate calculation](docs/diagnostics.json). Lean proves convergence and strict positivity. For $n^{-s}\to0$ the cost is quadratic instead of the earlier upper estimate of order $s$.

For any real statistic $K$ on a finite probability space, let $E_0$ denote the average of $|\mathbb E e^{ivK}|^2$ on $[-h,h]$. Let $E_*$ allow any translated interval and any multiplier of modulus at most one held fixed over the interval. If $K'$ is an independent copy and $B=\Pr(h|K-K'|\le1)$, the [comparison](VisiblePrimes/Window.lean) gives

$$3B/8\le E_0\le E_*\le\min(4E_0,10B).$$

At Kolmogorov distance $\epsilon$ from a normal law of scale $S>0$, the [new bound](VisiblePrimes/Rate.lean) is $4/(hS)+20\epsilon$. The [two limits](VisiblePrimes/Windows.lean) in Corollary 6.2 use the conditional normal approximation as their explicit hypothesis. This improves the window exponent at the expense of a larger constant on the distributional error.

## Verification

Use [Lean 4.37.0-rc2](lean-toolchain) with the pinned manifest.

```sh
lake exe cache get
lake build
python3 scripts/axioms.py
python3 scripts/check_sources.py
python3 scripts/diagnostics.py /path/to/Visible_Prime_Factors_sources.zip
```

[Challenge](Challenge.lean) gives 62 independent statements. Its deliberate holes are listed in [comparator.json](comparator.json). [Solution](Solution.lean) proves them from the research library. The [axiom inventory](docs/axioms.json) covers 384 declarations including the wrappers. See the [local rendering report](docs/rendering.json) and [source concordance](docs/concordance.md).

All six kernels [accepted the clean local comparison](docs/comparator-report.json). The [validation record](docs/validation.json) pins the sources and lists the local metadata checks. Server-side validation remains separate.

OpenAI Codex (GPT-6) developed these additions for Brice Pouly. The code is [Apache-2.0](LICENSE). [NOTICE](NOTICE) records the mathematical source and reuse.
