# Single-fold Diophantine representations

OpenAI's [family 242](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/242.md) supplies the external representation theorem. The 28 Lean modules under [OAI/NumberTheory/SingleFold](../OAI/NumberTheory/SingleFold) come from [openai/math at d8a83e95](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/SingleFold) under the [Apache License 2.0](LICENSE). Willy Nilsson directed this integration. ChatGPT and Codex adapted the imports and conditional rewrite lemmas to this project's pinned Lean release.

[Main.lean](../OAI/NumberTheory/SingleFold/Main.lean) proves `OAI.SingleFold.main`. For each recursively enumerable set of natural tuples of positive arity, it provides an integer polynomial with one complete tuple of natural witnesses for each member and no witness for any nonmember. [Model.lean](../OAI/NumberTheory/SingleFold/Model.lean) defines the exact statement and evaluation. This stronger polynomial theorem suffices for the paper's exponential representation input. The transfer to the recurrence structure requires additional proofs in FixedQuery.

## Port to Lean 4.33.1

The upstream sources use Lean 4.34.1. The project keeps its original Lean 4.33.1 and Mathlib revision. Ten Lean files, including Main, are byte-identical to upstream. Eighteen carry modification notices. Every change is one of the following.

- Replace the umbrella Mathlib import with explicit imports. Later modules import further dependencies where first needed, including the decision procedure for rational squares in `Mathlib.Data.Rat.Sqrt`.
- Use the 4.33 names `if_pos`, `if_neg`, `dif_pos` and `dif_neg` for `ite_eq_left`, `ite_eq_right`, `dite_eq_left` and `dite_eq_right`, respectively.
- Add a notice identifying the changed source.

No comparator templates or precompiled artifacts are included. The finite rational point enumeration uses the upstream `decide +kernel`.

## Source verification

From the Lean project root, run `python3 vendor/check.py` to check the file set, licence and SHA-256 digests. The [manifest](manifest.json) records the source commit, toolchain revisions, upstream Git blob IDs, source and adapted SHA-256 hashes, and exact line edits. Each edit is a zero-based half-open range of original lines followed by its replacement text.

To replay the port, use a local Git checkout of [openai/math](https://github.com/openai/math) containing the pinned commit. The script reads blobs directly from the commit, leaving the checkout untouched.

```sh
python3 vendor/check.py --upstream /path/to/openai/math
```

Alternatively, pass `--source /path/to/openai/math/lean` for a source snapshot. Either mode verifies every original blob before reconstructing and checking the adapted files. An optional `--restore /path/to/new-directory` writes an inspected reconstruction there. The digest check verifies provenance. The Lean build and kernel replay separately check the mathematics.
