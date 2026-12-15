import FixedQuery.GeneralDrift
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Rat

/-!
# An elementary bound for the polynomial perturbation

The top difference of a polynomial is constant. A positive top difference
gives an eventual positive lower bound. Every sequence with a vanishing
difference is eventually dominated by any positive multiple of a geometric
sequence of base at least two. Together these facts separate successive
readings using the integer ratio `B + 1`.
-/

namespace FixedQuery.GeneralDrift

open Polynomial

namespace Tail

private theorem prefix_bound (f : ℕ → ℤ) (N : ℕ) :
    ∃ C : ℕ, ∀ i, i < N → f i ≤ (C : ℤ) := by
  induction N with
  | zero => exact ⟨0, fun i h => by omega⟩
  | succ N ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C + (f N).toNat, fun i hi => ?_⟩
    by_cases h : i = N
    · subst i
      omega
    · have := hC i (by omega)
      omega

/-- Move the start past the exceptional initial values, using discreteness
of the range and the least index above a finite threshold. -/
theorem of_eventual {f : ℕ → ℤ} (N p : ℕ)
    (hr : ∀ i, N ≤ i → f i < f (i + 1))
    (hn : ∀ i, N ≤ i → f (i + 1) < (p : ℤ) * f i)
    (hf : ∀ i, N ≤ i → (p : ℤ) * f i ≤ f (i + 2)) : Nonempty (Tail f) := by
  obtain ⟨C, hC⟩ := prefix_bound f N
  have grow (k : ℕ) : f N + k ≤ f (N + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hr (N + k) (by omega)
      rw [← Nat.add_assoc]
      omega
  have ex : ∃ i, (C : ℤ) < f i := by
    let k := ((C : ℤ) - f N + 1).toNat
    refine ⟨N + k, ?_⟩
    have := grow k
    unfold k at *
    omega
  let M := Nat.find ex
  have hM : (C : ℤ) < f M := Nat.find_spec ex
  have hNM : N ≤ M := le_of_not_gt fun h => hM.not_ge (hC M h)
  refine ⟨⟨M, C, p, 1, Nat.one_pos, ?_, fun i hi => hr i (hNM.trans hi), ?_, ?_⟩⟩
  · intro i
    constructor
    · intro hi
      induction i, hi using Nat.le_induction with
      | base => exact hM
      | succ i hi ih => exact ih.trans (hr i (hNM.trans hi))
    · intro hi
      exact Nat.find_min' ex hi
  · intro i hi
    simpa using hn i (hNM.trans hi)
  · intro i hi
    simpa using hf i (hNM.trans hi)

end Tail

namespace Estimate

private abbrev delta : (ℚ → ℚ) → ℚ → ℚ := fwdDiff 1

/-- A fixed positive gain per step gives any prescribed lower bound. -/
private theorem grow (g : ℕ → ℚ) {c : ℚ} (hc : 0 < c) (N : ℕ)
    (h : ∀ n, N ≤ n → c ≤ g (n + 1) - g n) (y : ℚ) :
    ∃ M, ∀ n, M ≤ n → y ≤ g n := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((y - g N) / c)
  have he := (div_lt_iff₀ hc).mp hk
  have bound (j : ℕ) : g N + j * c ≤ g (N + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith only [ih, h (N + j) (by omega)]
  refine ⟨N + k, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => linarith only [he, bound k]
  | succ n hn ih => linarith only [ih, h n (by omega), hc]

private theorem positive {d : ℕ} {g : ℚ → ℚ} {c : ℚ} (hc : 0 < c)
    (ht : ∀ x, delta^[d] g x = c) :
    ∃ e : ℚ, 0 < e ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e ≤ g n := by
  induction d generalizing g with
  | zero => exact ⟨c, hc, 0, fun n _ => (ht n).ge⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply] at ht
    obtain ⟨e, he, N, hN⟩ := ih ht
    refine ⟨1, zero_lt_one, grow (fun n => g n) he N (fun n hn => ?_) 1⟩
    rw [Nat.cast_succ]
    exact hN n hn

private theorem dominated {B d : ℕ} (hB : 2 ≤ B) {g : ℚ → ℚ}
    (ht : delta^[d] g = 0) {e : ℚ} (he : 0 < e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ e * (B : ℚ) ^ n := by
  have hb : (2 : ℚ) ≤ B := by exact_mod_cast hB
  have hb' : (1 : ℚ) ≤ B := by linarith
  induction d generalizing g e with
  | zero =>
    change g = 0 at ht
    subst g
    exact ⟨0, fun n _ => (mul_pos he (pow_pos (by linarith) n)).le⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply] at ht
    have he' : 0 < e / 2 := by linarith
    obtain ⟨N, hN⟩ := ih ht he'
    let r : ℕ → ℚ := fun n => e * (B : ℚ) ^ n - g n
    have hr (n : ℕ) (hn : N ≤ n) : e / 2 ≤ r (n + 1) - r n := by
      have h₁ : g (n + 1) - g n ≤ e / 2 * (B : ℚ) ^ n := hN n hn
      have h₂ := one_le_pow₀ hb' (n := n)
      have h₃ := mul_le_mul_of_nonneg_left hb (mul_nonneg he.le (zero_le_one.trans h₂))
      have h₄ := mul_le_mul_of_nonneg_left h₂ he.le
      unfold r
      rw [pow_succ, Nat.cast_succ]
      linarith only [h₁, h₃, h₄]
    obtain ⟨M, hM⟩ := grow r he' N hr 0
    exact ⟨M, fun n hn => sub_nonneg.mp (hM n hn)⟩

private def shifts (p q : ℚ) (i j : ℕ) (g : ℚ → ℚ) (x : ℚ) :=
  p * g (x + i) - q * g (x + j)

private theorem iterate_shifts (p q : ℚ) (i j d : ℕ) (g : ℚ → ℚ) :
    delta^[d] (shifts p q i j g) = shifts p q i j (delta^[d] g) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext x
    simp only [delta, fwdDiff, shifts, add_right_comm x 1]
    ring

/-- Comparison of shifted samples is eventually dictated by the exponential
factors. No sign hypothesis on the polynomial drift is required. -/
theorem compare {B : ℕ} (hB : 2 ≤ B) (P Q : Polynomial ℚ) (hp : 0 < P.leadingCoeff)
    {f : ℕ → ℤ} (hf : ∀ n : ℕ, (f n : ℚ) = P.eval (n : ℚ) * (B : ℚ) ^ n + Q.eval (n : ℚ))
    (p q i j : ℕ) (h : q * B ^ j < p * B ^ i) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (q : ℤ) * f (n + j) < (p : ℤ) * f (n + i) := by
  let a := (p : ℚ) * (B : ℚ) ^ i
  let b := (q : ℚ) * (B : ℚ) ^ j
  have hab : b < a := by unfold a b; exact_mod_cast h
  have hfac : 0 < (P.natDegree.factorial : ℚ) := by exact_mod_cast P.natDegree.factorial_pos
  have htop : ∀ x, delta^[P.natDegree] (shifts a b i j P.eval) x =
      (a - b) * (P.leadingCoeff * P.natDegree.factorial) := by
    intro x
    rw [iterate_shifts, delta, P.fwdDiff_iter_degree_eq_factorial]
    simp [shifts, sub_mul]
  have hzero : delta^[Q.natDegree + 1] (shifts q p j i Q.eval) = 0 := by
    rw [iterate_shifts, delta, Q.fwdDiff_iter_degree_add_one_eq_zero]
    funext x
    simp [shifts]
  obtain ⟨e, he, N, hN⟩ := positive (mul_pos (sub_pos.mpr hab) (mul_pos hp hfac)) htop
  obtain ⟨M, hM⟩ := dominated hB hzero (by linarith : 0 < e / 2)
  refine ⟨max N M, fun n hn => ?_⟩
  have h₁ : e / 2 < shifts a b i j P.eval n := by linarith only [he, hN n (by omega)]
  have hb : (0 : ℚ) < B := by exact_mod_cast (show 0 < B by omega)
  have h₂ := mul_lt_mul_of_pos_right h₁ (pow_pos hb n)
  have h₃ := hM n (by omega)
  have hq : (q : ℚ) * (f (n + j) : ℚ) < (p : ℚ) * (f (n + i) : ℚ) := by
    rw [hf, hf, pow_add, pow_add]
    simp only [shifts, a, b, Nat.cast_add] at h₂ h₃ ⊢
    linarith only [h₂, h₃]
  exact_mod_cast hq

end Estimate

/-- Existence of all tail data with the single integer ratio `B + 1`. -/
theorem polynomial_tail {B : ℕ} (hB : 2 ≤ B) (P Q : Polynomial ℚ) (hp : 0 < P.leadingCoeff)
    {f : ℕ → ℤ} (hf : ∀ n : ℕ, (f n : ℚ) = P.eval (n : ℚ) * (B : ℚ) ^ n + Q.eval (n : ℚ)) :
    Nonempty (Tail f) := by
  obtain ⟨N, hr⟩ := Estimate.compare hB P Q hp hf 1 1 1 0 (by simp; omega)
  obtain ⟨M, hn⟩ := Estimate.compare hB P Q hp hf (B + 1) 1 0 1 (by simp)
  obtain ⟨K, hf'⟩ := Estimate.compare hB P Q hp hf 1 (B + 1) 2 0 (by
    simp
    nlinarith)
  apply Tail.of_eventual (N + M + K) (B + 1)
  · intro i hi
    simpa using hr i (by omega)
  · intro i hi
    simpa using hn i (by omega)
  · intro i hi
    simpa using (hf' i (by omega)).le

end FixedQuery.GeneralDrift
