import FixedQuery.GeneralDrift
import Mathlib.Data.Rat.Cast.Lemmas

/-!
# Clearing denominators of rational windows

The affine span of shifts of a rational sequence is closed under forward
difference operators. When both the source and the target are integral,
each derivation gives the signed integer window used by the range formulas.
-/

namespace FixedQuery.GeneralDrift

/-- Rational affine combinations of finitely many forward shifts. -/
inductive Span (f : ℕ → ℚ) : (ℕ → ℚ) → Prop where
  | self : Span f f
  | const (c : ℚ) : Span f (fun _ => c)
  | add {g h : ℕ → ℚ} : Span f g → Span f h → Span f (fun n => g n + h n)
  | scale {g : ℕ → ℚ} : Span f g → (c : ℚ) → Span f (fun n => c * g n)
  | shift {g : ℕ → ℚ} : Span f g → Span f (fun n => g (n + 1))

namespace Span

variable {f g h : ℕ → ℚ}

theorem congr (hg : Span f g) (e : ∀ n, g n = h n) : Span f h :=
  (funext e : g = h) ▸ hg

theorem sub (hg : Span f g) (hh : Span f h) : Span f (fun n => g n - h n) :=
  (hg.add (hh.scale (-1))).congr fun _ => by ring

private def plus : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: plus xs ys

private theorem window_plus (u : ℕ → ℤ) (xs ys : List ℤ) (n : ℕ) :
    window u (plus xs ys) n = window u xs n + window u ys n := by
  induction xs generalizing ys n with
  | nil => simp [plus, window]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus, window]
    | cons y ys =>
      simp only [plus, window, ih]
      ring

private theorem window_scale (u : ℕ → ℤ) (c : ℤ) (xs : List ℤ) (n : ℕ) :
    window u (xs.map (c * ·)) n = c * window u xs n := by
  induction xs generalizing n with
  | nil => simp [window]
  | cons x xs ih =>
    simp only [List.map_cons, window, ih]
    ring

private theorem den_mul (c : ℚ) : (c.den : ℚ) * c = c.num := by
  have hn : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_ne_zero
  rw [mul_comm]
  exact (div_eq_iff hn).mp c.num_div_den |>.symm

/-- Clear all denominators at once, keeping the offset on the left. -/
theorem clear_denominators (hg : Span f g) (u : ℕ → ℤ)
    (hu : ∀ n, (u n : ℚ) = f n) :
    ∃ (cs : List ℤ) (m : ℕ) (d : ℤ), 0 < m ∧
      ∀ n, (m : ℚ) * g n + d = (window u cs n : ℚ) := by
  induction hg with
  | self =>
    exact ⟨[1], 1, 0, Nat.one_pos, fun n => by simp [window, hu]⟩
  | const c =>
    exact ⟨[], c.den, -c.num, c.den_pos, fun n => by simp [window]⟩
  | shift _ ih =>
    obtain ⟨cs, m, d, hm, he⟩ := ih
    exact ⟨0 :: cs, m, d, hm, fun n => by simpa [window] using he (n + 1)⟩
  | @add g h _ _ ih₁ ih₂ =>
    obtain ⟨xs, m, d, hm, he⟩ := ih₁
    obtain ⟨ys, k, e, hk, hf⟩ := ih₂
    refine ⟨plus (xs.map ((k : ℤ) * ·)) (ys.map ((m : ℤ) * ·)), m * k,
      k * d + m * e, Nat.mul_pos hm hk, ?_⟩
    intro n
    rw [window_plus, window_scale, window_scale]
    push_cast
    rw [← he, ← hf]
    ring
  | @scale g _ c ih =>
    obtain ⟨xs, m, d, hm, he⟩ := ih
    refine ⟨xs.map (c.num * ·), c.den * m, c.num * d, Nat.mul_pos c.den_pos hm, ?_⟩
    intro n
    rw [window_scale]
    push_cast
    rw [← he, ← den_mul c]
    ring

theorem extraction {G : ℕ → ℕ} (hg : Span f (fun n => (G n : ℚ))) (u : ℕ → ℤ)
    (hu : ∀ n, (u n : ℚ) = f n) (N : ℕ) :
    Nonempty (Extraction u N G) := by
  obtain ⟨cs, m, d, hm, he⟩ := hg.clear_denominators u hu
  refine ⟨⟨cs, m, d, hm, fun n _ => ?_⟩⟩
  exact_mod_cast he n

end Span

end FixedQuery.GeneralDrift
