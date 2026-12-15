# One matrix entry, third edition

Willy Nilsson directed the research. ChatGPT and Codex developed the proofs, manuscript and checks. The imported theorem is credited separately below.

## What to check first

Read `FixedQuery.Direct.article_fibers` below. The common dimension and pivot precede the relation and the base. The code then supplies a matrix, the total decoder, the partial inverse with both graph and domain equalities and the coordinate-index bound. The root `Article.lean` in the [second release](https://github.com/WillyNilsson/one-entry-lean/tree/038999b0b33a050ed768d9f389f4af5eb0f948ff) is now included byte for byte as `lean/FixedQuery/Article.lean`. The proof import is `FixedQuery.Article`. The 92 local proof files of the earlier release and its 28 imported files are unchanged. The shared tree also includes 19 newer files on computability of fixed formulas. This theorem only imports DirectMarker and its prerequisites.

The fresh replay covers 112 local modules, the 28 imported modules and the umbrella. The registry includes 861 local and 630 imported public rows. In the transcript, search for `Checked FixedQuery.Article`, `replaying FixedQuery with --fresh` and `Kernel replay passed`. These counts include supporting lemmas. Every declaration in the audited namespaces is checked, including internal ones. The statement and axiom lists below are direct extracts from the audit.


## Primary source of the polynomial theorem

Use the [OpenAI family 242 record](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/242.md), commit `d8a83e95f2784780115951f4e26343f0de305676`. This is the polynomial theorem about single-fold representations. Matiyasevich's 2010 finite-fold paper is a different bibliographic record. His exponential theorem is used in the written argument of the fixed-query article. None of the coefficient proofs import a statement about powerful progressions.

In this archive the port lives under `lean/OAI/NumberTheory/SingleFold/`. The upstream header of Model imports Mathlib. The port replaces that import with explicit imports and adds a notice. All definitions in this file and the whole Main file are unchanged. Compare the file digests with `lean/vendor/manifest.json`. The two source extracts below reproduce the definitions and final proof from the upstream files under the [Apache 2.0 licence](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/LICENSE). The license is also included in `lean/vendor/LICENSE`.

**[Model.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/SingleFold/Model.lean)**

Upstream SHA-256 `e603583c55bb90f3db90b67f927df8fa0493a21f9812b5e042f9f58625a6ef51`

Port SHA-256 `98d177ac44d934265afdfea078d0045b4e4331b4f557ab9d6367dd3e1ecc32eb`

```lean
import Mathlib

namespace OAI

namespace SingleFold

/-- Evaluation over the integers of an integer polynomial at natural inputs. -/
noncomputable def evalNat {n m : ℕ} (P : MvPolynomial (Fin n ⊕ Fin m) ℤ)
    (a : Fin n → ℕ) (w : Fin m → ℕ) : ℤ :=
  MvPolynomial.eval (Sum.elim (fun i => (a i : ℤ)) (fun j => (w j : ℤ))) P

/-- Exact existence on members, no witness on nonmembers, and uniqueness of the
whole witness on every input. No coordinates are hidden outside `w`. -/
def Represents {n m : ℕ} (P : MvPolynomial (Fin n ⊕ Fin m) ℤ)
    (S : Set (Fin n → ℕ)) : Prop :=
  ∀ a, (a ∈ S ↔ ∃ w, evalNat P a w = 0) ∧
    ∀ w v, evalNat P a w = 0 → evalNat P a v = 0 → w = v

/-- Single-fold representation with positive input and witness lengths. -/
def MainStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (S : Set (Fin n → ℕ)), REPred (fun a => a ∈ S) →
    ∃ (m : ℕ), 1 ≤ m ∧ ∃ P : MvPolynomial (Fin n ⊕ Fin m) ℤ, Represents P S

end SingleFold

end OAI
```

**[Main.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/SingleFold/Main.lean)**

Upstream SHA-256 `ae4c93ba2a67225c9ffb640f9291de84e9b382d815e27fe46fb539f1d3412b31`

Port SHA-256 `ae4c93ba2a67225c9ffb640f9291de84e9b382d815e27fe46fb539f1d3412b31`

```lean
import OAI.NumberTheory.SingleFold.RecursiveEnumeration

namespace OAI

namespace SingleFold
open Compiler

theorem recursively_enumerable_sf {n : ℕ} {p : (Fin n → ℕ) → Prop} (hp : REPred p) : SF p := by
  obtain ⟨Q,hQ,hD,M,hM⟩:=TM2Macro.exists_counter hp
  let := hQ
  let := hD
  have hc := CounterCompilation.halts_sf M
  have hi : MapSF (TM2Macro.counterInput (n:=n)) := by
    apply MapSF.vector
    intro j
    cases hs : TM2Macro.inputSlot j with
    | none => simpa only [TM2Macro.counterInput,hs,Option.elim_none] using (ScalarSF.const (α:=Fin n) 0)
    | some i => simpa only [TM2Macro.counterInput,hs,Option.elim_some] using ScalarSF.proj i
  exact (hi.pullback hc).congr (fun a=>(hM a).symm)

theorem main : MainStatement := by
  intro n _ S hS
  obtain ⟨r⟩:=recursively_enumerable_sf hS
  obtain ⟨m,hm,P,hP,hU⟩:=export_polynomial r
  exact ⟨m,hm,P,fun a=>⟨hP a,hU a⟩⟩
end SingleFold

end OAI
```

To compare the port with an independent checkout of openai/math that contains this commit, run the following command inside `lean`.

```bash
python3 -I -S -B vendor/check.py --upstream /path/to/openai/math
```

The check compares 28 upstream Lean objects and the license, applies the recorded edits in memory and verifies the local bytes. A fresh kernel replay is a separate step. In a release checkout, enter `lean`, follow its README to obtain the pinned Mathlib cache and run `python3 -I -S -B check.py`. The test aborts on a changed source, a missing module in the import closure, a disallowed axiom, a failed replay or a mismatch with the registry. This local procedure is independent of the journal's automated screening.


## Printed Lean statements

### FixedQuery.Direct.article_fibers

Source `lean/FixedQuery/Article.lean`

```lean
∃ n a,
  ∀ (S : Set (Fin 2 → ℕ)),
    (REPred fun x => x ∈ S) →
      ∀ (B : ℕ),
        1 < B →
          ∃ m A s d f,
            FixedQuery.Direct.SingleEntry a A s ∧
              Computable d ∧
                Partrec₂ f ∧
                  (∀ (z t : ℕ), (f z t).Dom ↔ FixedQuery.Wiring.pair z t ∈ S) ∧
                    (∀ (z t : ℕ) (x : FixedQuery.Raw.Vec n),
                        x ∈ f z t ↔ FixedQuery.Direct.Solves B A s z x ∧ d x = t) ∧
                      ∀ (z : ℕ) (x : FixedQuery.Raw.Vec n),
                        FixedQuery.Direct.Solves B A s z x →
                          ∀ (i : Fin n), ∃ k ≥ d x, x i = k * B ^ k
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Direct.matrix_re

Source `lean/FixedQuery/DirectConverse.lean`

```lean
∀ {n m B : ℕ},
  1 < B →
    ∀ (a : Fin n) (A : ℕ → Fin (m + 1) → Fin n → ℤ) (strict : Fin (m + 1) → Bool),
      (∀ (z : ℕ), A z 0 a = ↑z) →
        (∀ (z w : ℕ) (i : Fin (m + 1)) (j : Fin n), i ≠ 0 ∨ j ≠ a → A z i j = A w i j) →
          REPred fun z =>
            ∃ x,
              (∀ (j : Fin n), FixedQuery.Numerical.rangeB B (x j)) ∧
                ∀ (i : Fin (m + 1)),
                  if strict i = true then FixedQuery.Direct.dot (A z i) x < 0
                  else FixedQuery.Direct.dot (A z i) x = 0
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Direct.uniform_spectrum

Source `lean/FixedQuery/Spectrum.lean`

```lean
∃ n a,
  ∀ (P : ℕ → Prop),
    REPred P →
      ∀ (B : ℕ),
        1 < B →
          ∃ m A s,
            FixedQuery.Direct.SingleEntry a A s ∧
              (∀ (z : ℕ), P z ↔ ∃ x, FixedQuery.Direct.Solves B A s z x) ∧
                ∀ (z : ℕ) (x y : FixedQuery.Raw.Vec n),
                  FixedQuery.Direct.Solves B A s z x → FixedQuery.Direct.Solves B A s z y → x = y
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Direct.spectrum

Source `lean/FixedQuery/Spectrum.lean`

```lean
∀ {B : ℕ},
  1 < B →
    ∀ (P : ℕ → Prop),
      REPred P ↔
        ∃ n m a A s,
          FixedQuery.Direct.SingleEntry a A s ∧
            (∀ (z : ℕ), P z ↔ ∃ x, FixedQuery.Direct.Solves B A s z x) ∧
              ∀ (z : ℕ) (x y : FixedQuery.Raw.Vec n),
                FixedQuery.Direct.Solves B A s z x → FixedQuery.Direct.Solves B A s z y → x = y
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Direct.labeled_spectrum

Source `lean/FixedQuery/Spectrum.lean`

```lean
∀ {B : ℕ},
  1 < B →
    ∀ (S : Set (Fin 2 → ℕ)),
      (REPred fun p => p ∈ S) ↔
        ∃ n m a A s d,
          FixedQuery.Direct.SingleEntry a A s ∧
            Computable d ∧
              (∀ (p : Fin 2 → ℕ), p ∈ S ↔ ∃ x, FixedQuery.Direct.Solves B A s (p 0) x ∧ d x = p 1) ∧
                ∀ (z : ℕ) (x y : FixedQuery.Raw.Vec n),
                  FixedQuery.Direct.Solves B A s z x →
                    FixedQuery.Direct.Solves B A s z y → d x = d y → x = y
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Direct.sparse_spectrum

Source `lean/FixedQuery/Spectrum.lean`

```lean
∀ {B : ℕ},
  1 < B →
    ∀ (P : ℕ → Prop),
      REPred P ↔
        ∃ n m a A s,
          FixedQuery.Direct.SingleEntry a A s ∧
            FixedQuery.Direct.Sparse a A ∧
              (∀ (z : ℕ), P z ↔ ∃ x, FixedQuery.Direct.Solves B A s z x) ∧
                ∀ (z : ℕ) (x y : FixedQuery.Raw.Vec n),
                  FixedQuery.Direct.Solves B A s z x → FixedQuery.Direct.Solves B A s z y → x = y
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Direct.finite_counts

Source `lean/FixedQuery/DirectCount.lean`

```lean
∃ C n a,
  (∀ (z : ℕ), 0 < C z) ∧
    StrictMono C ∧
      (∀ (f : ℕ → ℕ), Computable f → ∃ k, ∀ z ≥ k, f z < C z) ∧
        ∀ (B : ℕ),
          1 < B →
            ∃ m A s,
              FixedQuery.Direct.SingleEntry a A s ∧
                ∀ (z : ℕ),
                  Finite { x // FixedQuery.Direct.Solves B A s z x } ∧
                    Nat.card { x // FixedQuery.Direct.Solves B A s z x } = C z
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Synthesis.signed

Source `lean/FixedQuery/Synthesis.lean`

```lean
∀ {I : Type} (p : MvPolynomial I ℤ),
  ∃ f g,
    FixedQuery.Synthesis.Computes f ∧
      FixedQuery.Synthesis.Computes g ∧
        ∀ (v : I → ℕ), (MvPolynomial.eval fun i => ↑(v i)) p = ↑(f v) - ↑(g v)
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Synthesis.Realizes.hide

Source `lean/FixedQuery/Synthesis.lean`

```lean
∀ {I A : Type} [Fintype A] {R : (I ⊕ A → ℕ) → Prop},
  FixedQuery.Synthesis.Realizes R →
    (∀ (v : I → ℕ) (u u' : A → ℕ), R (Sum.elim v u) → R (Sum.elim v u') → u = u') →
      FixedQuery.Synthesis.Realizes fun v => ∃ u, R (Sum.elim v u)
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Synthesis.networks

Source `lean/FixedQuery/Single.lean`

```lean
∀ {n : ℕ},
  1 ≤ n →
    ∀ (S : Set (Fin n → ℕ)),
      (REPred fun a => a ∈ S) →
        ∃ h l ports g,
          Function.Injective ports ∧
            ∀ (a : Fin n → ℕ),
              ∃ u,
                ∀ (v : Fin h → ℕ),
                  (v ∘ ports = a ∧ ∀ (i : Fin l), FixedQuery.Wiring.Atom.Holds v (g i)) ↔
                    a ∈ S ∧ v = u
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Synthesis.uniform_core

Source `lean/FixedQuery/Uniform.lean`

```lean
∃ h l r g,
  Function.Injective r ∧
    ∀ (S : Set (Fin 2 → ℕ)),
      (REPred fun a => a ∈ S) →
        ∃ k, FixedQuery.Synthesis.Represents (r 1) (r 2) (FixedQuery.Synthesis.stamp (r 0) g k) S
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### OAI.SingleFold.main

Source `lean/OAI/NumberTheory/SingleFold/Main.lean`

```lean
OAI.SingleFold.MainStatement
```

The recorded axioms are Classical.choice, Quot.sound, propext.
