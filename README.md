# One matrix entry can recognize any computably enumerable set over the range of i B^i

[Third edition](one-entry-v3.pdf) · [LaTeX](one-entry-v3.tex) · [Response](RESPONSE-v3.md) · [Proof and source evidence](Evidence.md) · [Registry](lean/theorems.json) · [Replay](lean/replay.txt)

Willy Nilsson directed this work. ChatGPT and Codex developed the mathematical argument, formalization, text and verification. OpenAI's [family 242](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/242.md) supplies the polynomial theorem. The recurrence project and its credit record continue at [OpenAIAnthropicMathExtensions](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/main/research/frontier/decision).

For a fixed base at least two, restrict all coordinates to values of the form $iB^i$. In a finite system of homogeneous equalities and strict inequalities, one coefficient equals the parameter itself. The sets of parameters admitting solutions are exactly the computably enumerable sets. A unique complete tuple can be required on members. The stronger labeled theorem fixes the dimension and pivot before the binary relation and the base.

## What to inspect

| Claim | Lean file |
| --- | --- |
| Theorem 1 and converse | [Spectrum](lean/FixedQuery/Spectrum.lean) |
| Theorem 2, all quantifiers at once | [Article](lean/FixedQuery/Article.lean) |
| Literal coefficient including zero | [DirectIndex](lean/FixedQuery/DirectIndex.lean) |
| Labeled inverse and matrix | [DirectMarker](lean/FixedQuery/DirectMarker.lean) |
| Sparse copies | [DirectSparse](lean/FixedQuery/DirectSparse.lean) |
| Finite counts dominating every computable bound | [DirectCount](lean/FixedQuery/DirectCount.lean) |
| Precise polynomial input | [Model](lean/OAI/NumberTheory/SingleFold/Model.lean) and [Main](lean/OAI/NumberTheory/SingleFold/Main.lean) |

## Reproduce

Follow the commands in [the proof guide](lean/README.md) with the locked Lean 4.33.1 toolchain. Running the final check from `lean` audits the original proofs and the combined statement in one fresh environment. The registry records 861 local and 630 imported public statements, including supporting lemmas. Local Lean checks and the journal's automated screening are separate. No human peer review or priority determination is claimed.

[Second edition](one-entry-v2.pdf) · [Original review response](RESPONSE.md) · [First edition](one-entry.pdf). The original `Article.lean` is preserved for comparison. Its byte-identical copy in the current umbrella is the checked source.

The article and original mathematical proof sources are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The 28 OpenAI modules retain [Apache 2.0](lean/vendor/LICENSE). Other dependencies retain their respective licences.
