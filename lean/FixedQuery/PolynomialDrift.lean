import FixedQuery.Differences
import FixedQuery.TailEstimate

/-!
# Multiplication from a rational polynomial perturbation

The full range assertion of Theorem 1.3. Integrality is assumed for each
term of the source sequence. The predicate retains only nonnegative terms.
-/

namespace FixedQuery.GeneralDrift

open Drift

/-- Rational polynomials with the stated degrees and sign give the tail
and both linear combinations needed for multiplication. -/
theorem polynomial_recovery {B : ℕ} (hB : 2 ≤ B) (P Q : Polynomial ℚ)
    (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree) (hl : 0 < P.leadingCoeff)
    {f : ℕ → ℤ} (hf : ∀ n : ℕ, (f n : ℚ) = P.eval (n : ℚ) * (B : ℚ) ^ n + Q.eval (n : ℚ)) :
    Nonempty (Recovery B f) := by
  obtain ⟨D⟩ := polynomial_tail hB P Q hl hf
  obtain ⟨hi, ha⟩ := span_recovery hB P Q hp hq
  obtain ⟨I⟩ := hi.extraction (G := id) f hf D.N
  have hw : Span (fun n => P.eval (n : ℚ) * (B : ℚ) ^ n + Q.eval (n : ℚ))
      (fun n => ((n * B ^ n : ℕ) : ℚ)) :=
    ha.congr fun n => by simp
  obtain ⟨A⟩ := hw.extraction (G := fun n => n * B ^ n) f hf D.N
  exact ⟨⟨D, I, A⟩⟩

/-- Nonnegative range of the original rational expression on natural inputs. -/
def PolynomialRange (B : ℕ) (P Q : Polynomial ℚ) (x : ℕ) : Prop :=
  ∃ n : ℕ, (x : ℚ) = P.eval (n : ℚ) * (B : ℚ) ^ n + Q.eval (n : ℚ)

/-- Positive existential multiplication with arbitrary additive arguments. -/
theorem polynomial_multiplication_pe {B : ℕ} (hB : 2 ≤ B) (P Q : Polynomial ℚ)
    (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree) (hl : 0 < P.leadingCoeff)
    (hInt : ∀ n : ℕ, ∃ z : ℤ, (z : ℚ) = P.eval (n : ℚ) * (B : ℚ) ^ n + Q.eval (n : ℚ))
    {Γ : Type} {s t a : Γ → ℕ} (hs : Linear s) (ht : Linear t) (ha : Linear a) :
    PE (PolynomialRange B P Q) (fun d => a d = s d * t d) := by
  let f : ℕ → ℤ := fun n => Classical.choose (hInt n)
  have hf : ∀ n : ℕ, (f n : ℚ) = P.eval (n : ℚ) * (B : ℚ) ^ n + Q.eval (n : ℚ) :=
    fun n => Classical.choose_spec (hInt n)
  have hR : PolynomialRange B P Q = Range f := by
    funext x
    apply propext
    unfold PolynomialRange Range
    apply exists_congr
    intro n
    rw [← hf n]
    norm_cast
  obtain ⟨H⟩ := polynomial_recovery hB P Q hp hq hl hf
  rw [hR]
  exact H.tail.multiplication_pe hB H.index H.weighted hs ht ha

/-- Theorem 1.3 with three independent free variables. -/
theorem polynomial_multiplication_definable {B : ℕ} (hB : 2 ≤ B) (P Q : Polynomial ℚ)
    (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree) (hl : 0 < P.leadingCoeff)
    (hInt : ∀ n : ℕ, ∃ z : ℤ, (z : ℚ) = P.eval (n : ℚ) * (B : ℚ) ^ n + Q.eval (n : ℚ)) :
    PE (PolynomialRange B P Q)
      (fun d : ((Unit × ℕ) × ℕ) × ℕ => d.2 = d.1.1.2 * d.1.2) :=
  polynomial_multiplication_pe hB P Q hp hq hl hInt
    Linear.last.shift.shift Linear.last.shift Linear.last

end FixedQuery.GeneralDrift
