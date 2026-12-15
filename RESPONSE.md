# Response to the first review

[Revised article](one-entry-v2.pdf) · [LaTeX](one-entry-v2.tex) · [Theorem 2 as one Lean statement](Article.lean) · [First edition](https://certxiv.org/abs/certxiv:2612.00115v1)

Willy Nilsson directed the research. ChatGPT and Codex developed the mathematical argument, formalization, response and verification. The first automated review saw a subset of the files. It correctly distinguished the short specialization `fibers` from the stronger quantifier order in the paper. The four points below address that review.

1. The source of single-fold polynomial representation is [OpenAI family 242](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/242.md). See [the precise model](https://github.com/WillyNilsson/one-entry-lean/blob/c8dc0188a1f7f4076a3ff04574313a0fc5071be5/lean/OAI/NumberTheory/SingleFold/Model.lean) and [the theorem](https://github.com/WillyNilsson/one-entry-lean/blob/c8dc0188a1f7f4076a3ff04574313a0fc5071be5/lean/OAI/NumberTheory/SingleFold/Main.lean). An automatic match to a finite-fold article from 2010 identifies a different work. Section 7 of the revision gives the statement, polynomial domain, quantifier order and uniqueness convention.
2. [Synthesis.lean](https://github.com/WillyNilsson/one-entry-lean/blob/c8dc0188a1f7f4076a3ff04574313a0fc5071be5/lean/FixedQuery/Synthesis.lean) computes a specific signed pair and hides only unique data. [Single.lean](https://github.com/WillyNilsson/one-entry-lean/blob/c8dc0188a1f7f4076a3ff04574313a0fc5071be5/lean/FixedQuery/Single.lean) supplies the network. [Uniform.lean](https://github.com/WillyNilsson/one-entry-lean/blob/c8dc0188a1f7f4076a3ff04574313a0fc5071be5/lean/FixedQuery/Uniform.lean) uses three input ports and one constant test to fix the network size.
3. [Article.lean](Article.lean) now gives the entire fiber theorem at once. The number of columns and pivot are chosen before the relation and base. Each label has a partial computable inverse, and every coordinate has index at least its label.
4. Links to the core files are now pinned to the original release. [check.py](https://github.com/WillyNilsson/one-entry-lean/blob/c8dc0188a1f7f4076a3ff04574313a0fc5071be5/lean/check.py) and [theorems.json](https://github.com/WillyNilsson/one-entry-lean/blob/c8dc0188a1f7f4076a3ff04574313a0fc5071be5/lean/theorems.json) cover the original 92 plus 28 modules. This revision preserves that complete proof tree. The additional composition has its own check against those sources.

From the release root run the original build and audit in `lean` following the README. Then run the commands below from `lean`. The output for `FixedQuery.Direct.article_fibers` lists only `propext`, `Classical.choice` and `Quot.sound`.

```bash
lake env lean -DautoImplicit=false -DwarningAsError=true --root=.. -o .lake/build/lib/lean/Article.olean ../Article.lean
lake env leanchecker -v Article
```

The local fresh replay of the core and the extra check of the short composition are separate. No human peer review or priority determination is claimed.
