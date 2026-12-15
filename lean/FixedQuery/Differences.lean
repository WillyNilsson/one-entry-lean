import FixedQuery.Windows
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Field.Rat

/-!
# Separating a polynomial drift by finite differences

For a summand g(n) a^n, applying E − b changes its coefficient function
to x ↦ a g(x+1) − b g(x). The top ordinary difference of g stays nonzero
for a ≠ b. For a = b we take one ordinary difference and multiply by a.
-/

namespace FixedQuery.GeneralDrift

open Polynomial

namespace Differences

private abbrev delta : (ℚ → ℚ) → ℚ → ℚ := fwdDiff 1

private def step (a b : ℚ) (g : ℚ → ℚ) : ℚ → ℚ := fun x => a * g (x + 1) - b * g x

private def TopDifference (d : ℕ) (g : ℚ → ℚ) : Prop :=
  ∃ c : ℚ, c ≠ 0 ∧ ∀ x, delta^[d] g x = c

private theorem top_eval (P : Polynomial ℚ) (hp : 0 < P.natDegree) :
    TopDifference P.natDegree P.eval := by
  have hn : P ≠ 0 := by
    intro he
    simp [he] at hp
  have hc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hf : (P.natDegree.factorial : ℚ) ≠ 0 := by exact_mod_cast P.natDegree.factorial_ne_zero
  refine ⟨_, mul_ne_zero hc hf, fun x => ?_⟩
  unfold delta
  rw [P.fwdDiff_iter_degree_eq_factorial]
  simp

private theorem commute (a b : ℚ) (g : ℚ → ℚ) :
    delta (step a b g) = step a b (delta g) := by
  funext x
  simp only [delta, fwdDiff, step]
  ring

private theorem iterate_step (a b : ℚ) (d : ℕ) (g : ℚ → ℚ) :
    delta^[d] (step a b g) = step a b (delta^[d] g) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, commute, Function.iterate_succ_apply']

/-- The matching step strips one difference. -/
private theorem match_step (a : ℚ) (d : ℕ) (g : ℚ → ℚ) (x : ℚ) :
    delta^[d] (step a a g) x = a * delta^[d+1] g x := by
  rw [iterate_step, Function.iterate_succ_apply']
  simp only [step, delta, fwdDiff, mul_sub]

variable {f : ℕ → ℚ} {g h : ℚ → ℚ} {a b : ℚ} {d : ℕ}

private theorem preserve (hab : a ≠ b) (hg : TopDifference d g) : TopDifference d (step a b g) := by
  obtain ⟨c, hc, he⟩ := hg
  refine ⟨(a - b) * c, mul_ne_zero (sub_ne_zero.mpr hab) hc, fun x => ?_⟩
  rw [iterate_step, step, he, he, sub_mul]

private theorem lower (ha : a ≠ 0) (hg : TopDifference (d + 1) g) : TopDifference d (step a a g) := by
  obtain ⟨c, hc, he⟩ := hg
  refine ⟨a * c, mul_ne_zero ha hc, fun x => ?_⟩
  rw [match_step, he]

/-- Annihilate the second summand while preserving the order of the first. -/
private theorem isolate (hab : a ≠ b) (hg : TopDifference d g) {e : ℕ} (hh : delta^[e] h = 0)
    (hs : Span f (fun n => g n * a ^ n + h n * b ^ n)) :
    ∃ u : ℚ → ℚ, TopDifference d u ∧ Span f (fun n => u n * a ^ n) := by
  induction e generalizing g h with
  | zero =>
    change h = 0 at hh
    exact ⟨g, hg, hs.congr fun n => by simp [hh]⟩
  | succ e ih =>
    have hz : delta^[e] (step b b h) = 0 := by
      funext x
      rw [match_step, hh]
      simp
    apply ih (preserve hab hg) hz
    refine (hs.shift.sub (hs.scale b)).congr fun n => ?_
    simp only [step, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

private theorem step_span (hs : Span f (fun n => g n * a ^ n)) :
    Span f (fun n => step a a g n * a ^ n) := by
  refine (hs.shift.sub (hs.scale a)).congr fun n => ?_
  simp only [step, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private theorem affine (ha : a ≠ 0) (hg : TopDifference 1 g) (hs : Span f (fun n => g n * a ^ n)) :
    Span f (fun n => (n : ℚ) * a ^ n) := by
  obtain ⟨c, hc, he⟩ := hg
  have diff (x : ℚ) : g (x + 1) - g x = c := he x
  have lin (n : ℕ) : g n = g 0 + c * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, sub_eq_iff_eq_add.mp (diff _), ih]
      ring
  have hp : Span f (fun n => a ^ n) := by
    refine ((step_span hs).scale (a * c)⁻¹).congr fun n => ?_
    rw [step, ← mul_sub, diff, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero ha hc), one_mul]
  refine ((hs.sub (hp.scale (g 0))).scale c⁻¹).congr fun n => ?_
  rw [lin, add_mul, add_sub_cancel_left, mul_assoc c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

private theorem single (ha : a ≠ 0) (hg : TopDifference (d + 1) g)
    (hs : Span f (fun n => g n * a ^ n)) : Span f (fun n => (n : ℚ) * a ^ n) := by
  induction d generalizing g with
  | zero => exact affine ha hg hs
  | succ d ih => exact ih (lower ha hg) (step_span hs)

private theorem extract (ha : a ≠ 0) (hab : a ≠ b) (P Q : Polynomial ℚ)
    (hp : 0 < P.natDegree)
    (hs : Span f (fun n => P.eval (n : ℚ) * a ^ n + Q.eval (n : ℚ) * b ^ n)) :
    Span f (fun n => (n : ℚ) * a ^ n) := by
  obtain ⟨u, hu, hs'⟩ := isolate hab (top_eval P hp) Q.fwdDiff_iter_degree_add_one_eq_zero hs
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hd] at hu
  exact single ha hu hs'

end Differences

/-- Rational affine combinations of shifts recover both coordinates of the
graph. Neither argument uses a leading sign assumption. -/
theorem span_recovery {B : ℕ} (hB : 2 ≤ B) (P Q : Polynomial ℚ)
    (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree) :
    Span (fun n => P.eval (n : ℚ) * (B : ℚ) ^ n + Q.eval (n : ℚ)) (fun n => (n : ℚ)) ∧
    Span (fun n => P.eval (n : ℚ) * (B : ℚ) ^ n + Q.eval (n : ℚ)) (fun n => (n : ℚ) * (B : ℚ) ^ n) := by
  have hb : (1 : ℚ) ≠ (B : ℚ) := by exact_mod_cast (show 1 ≠ B by omega)
  have h0 : (B : ℚ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  let f : ℕ → ℚ := fun n => P.eval (n : ℚ) * (B : ℚ) ^ n + Q.eval (n : ℚ)
  have hself : Span f f := .self
  have hI := Differences.extract one_ne_zero hb Q P hq
    (f := f) (hself.congr fun n => by simp [f, add_comm])
  have hE := Differences.extract h0 hb.symm P Q hp
    (f := f) (hself.congr fun n => by simp [f])
  exact ⟨hI.congr fun n => by simp, hE⟩

end FixedQuery.GeneralDrift
