# One matrix entry can recognize any computably enumerable set over the range of i B^i

[Revised article](one-entry-v2.pdf) · [Response](RESPONSE.md) · [Uniform fiber theorem](Article.lean) · [First edition](one-entry.pdf) · [LaTeX](one-entry-v2.tex) · [Lean declaration registry](lean/theorems.json) · [Fresh replay](lean/replay.txt) · [Upstream proof and licence](lean/vendor/README.md)

Willy Nilsson directed this research. ChatGPT and Codex developed the mathematical argument, manuscript, formalization and checks. OpenAI supplied the [single-fold polynomial representation](lean/OAI/NumberTheory/SingleFold/Main.lean). This is a fixed release of the companion to [certXiv 2612.00110v6](https://certxiv.org/abs/certxiv:2612.00110v6). Active development continues in [OpenAIAnthropicMathExtensions](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/main/research/frontier/decision).

## What is proved

Fix an integer $B\ge 2$. Each column takes a value $iB^i$ with $i\ge0$. Every row is a homogeneous linear equality or strict inequality. Just one entry in one equality is $z$, with all other coefficients fixed. The set of natural numbers $z$ giving a solution can be any computably enumerable set, with one full solution per member. This includes $z=0$. No efficient or small universal matrix is claimed. Equations alone would always admit the all-zero solution.

All names below have prefix `FixedQuery.Direct`.

| Manuscript | Evidence |
| --- | --- |
| Theorem 1 | [uniform_spectrum and spectrum](lean/FixedQuery/Spectrum.lean) and [matrix_re](lean/FixedQuery/DirectConverse.lean) |
| Theorem 2 | [uniform, Family.bounds, Family.inverse, Family.matrix and fibers](lean/FixedQuery/DirectMarker.lean) and [labeled_spectrum](lean/FixedQuery/Spectrum.lean) |
| Lemmas 3 and 4 | [FixedQuery.Square.guard_iff](lean/FixedQuery/Square.lean), [leading](lean/FixedQuery/DirectIndex.lean), [Valid.recover and extend](lean/FixedQuery/DirectValid.lean) and [Valid.sound](lean/FixedQuery/DirectBounds.lean) |
| Corollary 5 | [sparse_spectrum](lean/FixedQuery/Spectrum.lean) and [sparsification](lean/FixedQuery/DirectSparse.lean). The number of columns may grow in this version. |
| Corollary 6 | [finite_counts](lean/FixedQuery/DirectCount.lean) |

## Reproduce the release

From a clean checkout with Lean 4.33.1 and Python 3.11 or newer, run the following in Bash.

```bash
cd lean
mapfile -t roots < <(awk '/^import Mathlib\./ {print $2}' FixedQuery/*.lean OAI/NumberTheory/SingleFold/*.lean | sort -u)
lake exe cache get "${roots[@]}"
lake build
python3 -I -S -B check.py
```

The check compares source digests, pinned dependencies, fully qualified names, types and axioms. It builds 92 local and 28 OpenAI proof modules plus the umbrella in a new directory and runs `leanchecker --fresh -v FixedQuery`. The registry separates 805 local and 630 upstream public entries. These totals include lemmas throughout the larger development. The kernel accepted the combined proof. The checker uses Lean's own kernel. The local run, any hosted replay and independent human review are distinct. No human peer review or priority determination is claimed.

The article and original mathematical proof sources are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The 28 OpenAI modules retain [Apache 2.0](lean/vendor/LICENSE). Other dependencies retain their respective licences.
