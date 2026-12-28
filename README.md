# Two growth thresholds for shifted reciprocal sums

**Javi Lopez · December 2026**

[Reading note · 28 December](REVIEW-5yvyjj.md) · Proof details for Sections 4–9 and a Hausdorff dimension bound for exceptional targets.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean 4 proof of Section 3](formal/Erdos265.lean) · [Public checks](https://github.com/Javilop/erdos-265-shifted-reciprocals/actions/workflows/check.yml) · [Erdős #265](https://www.erdosproblems.com/265)

This is a **partial result** on the growth of a strictly increasing sequence of integers when both reciprocal sums, with denominators $a_n$ and $a_n-1$, are rational. The metric upper bounds below allow a null exceptional set. They do not give an upper bound on all rational pairs.

## The two-shift endpoint

Write $\rho=(\sqrt{13}-1)/2$, $U=2^{-124}$ and $V=U^2-3U\cdot 2^{-154}$. Starting at index zero there are continuum many strictly increasing sequences of integers at least two with

$$\sum_{n\ge0} \frac1{a_n}=U,\qquad \sum_{n\ge0} \frac1{a_n-1}=U+V,\qquad \lim_{n\to\infty}\frac{\log a_n}{\rho^n}=100\log 2.$$

One can choose either of two distinct denominators at every step. The same growth holds for each pair of targets in an explicit nonempty open region. The proof uses a quadratic equation and a rounding estimate that preserves the region. The positive finite limit is the endpoint assertion. It is different from divergence of the normalized logarithm at the endpoint.

## General results in the paper

For $d\ge 2$ distinct real shifts we identify two sharp bases on open sets of targets and prove matching almost-everywhere upper bounds.

* Sustained growth has base $\rho_d$, given by $\sum_{j=1}^d \rho_d^j=d+1$. The upper statement concerns expansions satisfying $\sum a_n^{-\eta}<\infty$ for some $0<\eta<1$.
* For growth on subsequences the base is $\sigma_d$, given by $\sum_{j=1}^{d-2}\sigma_d^j+2\sigma_d^{d-1}=d+1$. Almost every target has $\log a_n=o(\sigma_d^n)$ for every expansion. On a fixed open set containing rational vectors this convergence can be arbitrarily slow.

Sections 4–9 are written proofs. Section 2 and the references compare the theorems with results of Kovač and Tao, Erdős Problem a Day, Cam, Kitamura and Soriano.

## Reproduce the checks

Use Python 3.10 or later for the finite arithmetic. No third-party Python packages are needed.

```sh
python3 -B checks/branches.py
```

This constructs 256 distinct eight-term prefixes, checks 510 transitions, reconstructs the residuals from both sums, checks the scale inequalities at 1,000 indices and rejects four altered prefixes. The arithmetic is exact. The finite tests alone do not prove the infinite statements.

For the proof use Lean 4.36.0 and the Mathlib revision in [lake-manifest.json](formal/lake-manifest.json). From a checkout with the toolchain selected by elan, run

```sh
cd formal
lake exe cache get
lake build Erdos265
bash ci/check.sh
```

The check script reads the axioms of 16 declarations, requires Lean to reject four altered statements at specific lines and runs `leanchecker --fresh` on the module. [Negative.lean](formal/ci/Negative.lean) is intentionally ill-typed and outside the library. See [the workflow](.github/workflows/check.yml) for a selective Mathlib download on Linux. No additional axioms are declared.

| Lean declaration in namespace `Erdos265` | Statement |
|---|---|
| `two_choices` | Two distinct integers preserve the invariant. |
| `first_sum_rat`, `second_sum_rat` | The explicit sums for every path. |
| `endpoint` | An injection from infinite binary strings, both rational sums and the exact logarithmic limit. |
| `region_open`, `region_nonempty`, `region_attained` | The same conclusion for each target in an explicit open region, with the specified real sums. |
| `attained` | One explicit attainable lower bound in the expanded convention of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/265.lean). |

The GitHub workflow publishes the build, axiom, negative-control and kernel logs. The kernel replay uses Lean's own checker. It is separate from the proof build.

## Credits and reuse

Javi Lopez initiated and directed the project. OpenAI Codex (GPT-6) was used extensively for the mathematical arguments, literature searches, programming, formalization, verification and writing.

The code is under [MIT](LICENSE). The manuscript and original documentation are under [CC BY 4.0](LICENSE-DATA). Cite the paper and the exact revision used. The pinned dependencies retain their own licenses.
