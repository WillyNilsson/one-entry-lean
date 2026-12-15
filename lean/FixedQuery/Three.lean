import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# Reduction of homogeneous comparisons on three named indices

Sort the indices as `m + d + e, m + d, m`. An explicit finite decision
tree reduces any homogeneous sign test to equality tests on the gaps and
inequalities of the form `0 ≤ u*m + v*B^d + w`. The branch with a vanishing
slope retains the variable power even for large gaps.
-/

namespace FixedQuery.Three

/-- Sequence values in a signed linear form. -/
def A (B n : ℕ) : ℤ := n * (B : ℤ) ^ n

def row (B : ℕ) (a b c : ℤ) (x y z : ℕ) : ℤ :=
  a * A B x + b * A B y + c * A B z

/-- The gap at the bottom or at the top of the sorted triple. -/
inductive Gap where
  | lower
  | upper

def Gap.get : Gap → ℕ → ℕ → ℕ
  | .lower, d, _ => d
  | .upper, _, e => e

/-- Leaves represent `u*m + v*B^d + w`. A branch compares one gap to a
fixed numeral. -/
inductive Code where
  | leaf (u v w : ℤ)
  | branch (gap : Gap) (k : ℕ) (yes no : Code)

def Code.eval (B m d e : ℕ) : Code → ℤ
  | .leaf u v w => u * m + v * (B : ℤ) ^ d + w
  | .branch g k yes no =>
    if g.get d e = k then yes.eval B m d e else no.eval B m d e

/-- Emit separate cases for every value strictly below a bound. -/
def splitGap (g : Gap) (f : ℕ → Code) (tail : Code) : ℕ → Code
  | 0 => tail
  | k + 1 => .branch g k (f k) (splitGap g f tail k)

private theorem split_eval (B m d e : ℕ) (g : Gap) (f : ℕ → Code) (tail : Code) (k : ℕ) :
    (splitGap g f tail k).eval B m d e =
      if g.get d e < k then (f (g.get d e)).eval B m d e else tail.eval B m d e := by
  induction k with
  | zero => simp [splitGap]
  | succ k ih =>
    rw [splitGap, Code.eval, ih]
    by_cases h : g.get d e = k
    · simp [h]
    · have hlt : g.get d e < k + 1 ↔ g.get d e < k := by omega
      simp only [if_neg h, hlt]

variable {B d e m : ℕ} {a b c h : ℤ}

private theorem natAbs_A (B n : ℕ) : (A B n).natAbs = n * B ^ n := by
  simp only [A, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]

private theorem absorb {u v : ℤ} (h : v.natAbs < u.natAbs) :
    0 ≤ u + v ↔ 0 ≤ u := by omega

private theorem scale_pos {x t : ℤ} (ht : 0 < t) : 0 ≤ x * t ↔ 0 ≤ x := by
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos (by omega) ht)
  · intro h
    exact mul_nonneg h ht.le

private theorem top_wins (hB : 2 ≤ B) (ha : a ≠ 0)
    (he : b.natAbs + c.natAbs + 1 ≤ e) :
    0 ≤ row B a b c (m + d + e) (m + d) m ↔ 0 ≤ a := by
  have hp : 0 < B := by omega
  have hmid : m * B ^ m ≤ (m + d) * B ^ (m + d) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp (by omega))
  have hl : (b * A B (m + d) + c * A B m).natAbs ≤
      (b.natAbs + c.natAbs) * ((m + d) * B ^ (m + d)) := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_A, natAbs_A, Nat.add_mul b.natAbs]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hmid) _
  have hx : b.natAbs + c.natAbs < B ^ e :=
    Nat.lt_trans (by omega) (Nat.lt_pow_self hB)
  have hy : 0 < (m + d + e) * B ^ (m + d) :=
    Nat.mul_pos (by omega) (Nat.pow_pos hp)
  have hstrict : (b * A B (m + d) + c * A B m).natAbs <
      (a * A B (m + d + e)).natAbs := by
    rw [Int.natAbs_mul, natAbs_A]
    calc
      _ ≤ _ := hl
      _ ≤ (b.natAbs + c.natAbs) * ((m + d + e) * B ^ (m + d)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ < B ^ e * ((m + d + e) * B ^ (m + d)) := Nat.mul_lt_mul_of_pos_right hx hy
      _ = (m + d + e) * B ^ (m + d + e) := by rw [Nat.pow_add B (m + d)]; ring
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hval : 0 < A B (m + d + e) := by
    exact mul_pos (by omega) (pow_pos (by omega) _)
  rw [row, add_assoc, absorb hstrict, scale_pos hval]

/-- After fixing the top gap and removing the positive factor `B^m`. -/
def lowerValue (B : ℕ) (a h c : ℤ) (m d : ℕ) : ℤ :=
  (a * (m + (d : ℤ)) + h) * (B : ℤ) ^ d + c * m

private theorem lower_wins (hB : 2 ≤ B) (ha : a ≠ 0)
    (hd : h.natAbs + c.natAbs + 1 ≤ d) :
    0 ≤ lowerValue B a h c m d ↔ 0 ≤ a := by
  have hstep : m + h.natAbs < (a * (m + (d : ℤ))).natAbs := by
    rw [Int.natAbs_mul, ← Int.natCast_add, Int.natAbs_natCast]
    exact Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (m + d) (by omega))
  have habs : m < (a * (m + (d : ℤ)) + h).natAbs := by omega
  have hpow : c.natAbs < B ^ d := Nat.lt_trans (by omega) (Nat.lt_pow_self hB)
  have hstrict : (c * (m : ℤ)).natAbs <
      ((a * (m + (d : ℤ)) + h) * (B : ℤ) ^ d).natAbs := by
    simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
    rw [Nat.mul_comm c.natAbs]
    exact Nat.mul_lt_mul_of_lt_of_lt habs hpow
  rw [lowerValue, absorb hstrict, scale_pos (pow_pos (by omega : (0 : ℤ) < B) d),
    absorb (show h.natAbs < (a * (m + (d : ℤ))).natAbs by omega), scale_pos (by omega)]

/-- The zero slope has an unbounded exponential term. Otherwise the
remaining gaps are either fixed individually or above a computed threshold. -/
def lower (B : ℕ) (a h c : ℤ) : Code :=
  if a = 0 then .leaf c h 0
  else splitGap .lower (fun d =>
    .leaf (a * (B : ℤ) ^ d + c) 0 ((a * d + h) * (B : ℤ) ^ d))
    (.leaf 0 0 a) (h.natAbs + c.natAbs + 1)

private theorem lower_correct (hB : 2 ≤ B) :
    0 ≤ (lower B a h c).eval B m d e ↔ 0 ≤ lowerValue B a h c m d := by
  unfold lower
  split
  · subst a
    simp [Code.eval, lowerValue, add_comm]
  · rename_i ha
    rw [split_eval, Gap.get]
    split
    · rw [Code.eval, lowerValue]
      apply iff_of_eq
      congr 1
      ring
    · rename_i hd
      rw [lower_wins hB ha (by omega)]
      simp [Code.eval]

def sorted (B : ℕ) (a b c : ℤ) : Code :=
  if a = 0 then lower B b 0 c
  else splitGap .upper (fun e =>
    lower B (a * (B : ℤ) ^ e + b) (a * e * (B : ℤ) ^ e) c)
    (.leaf 0 0 a) (b.natAbs + c.natAbs + 1)

private theorem factor (B m d e : ℕ) (a b c : ℤ) :
    row B a b c (m + d + e) (m + d) m =
      lowerValue B (a * (B : ℤ) ^ e + b) (a * e * (B : ℤ) ^ e) c m d * (B : ℤ) ^ m := by
  simp only [row, lowerValue, A, Int.natCast_add, pow_add]
  ring

/-- The finite code gives the nonnegativity test for all sorted indices.
Negating the coefficients gives the reverse inequality. -/
theorem sorted_correct (hB : 2 ≤ B) :
    0 ≤ (sorted B a b c).eval B m d e ↔ 0 ≤ row B a b c (m + d + e) (m + d) m := by
  unfold sorted
  split
  · subst a
    rw [lower_correct hB, factor, scale_pos (pow_pos (by omega : (0 : ℤ) < B) m)]
    simp
  · rename_i ha
    rw [split_eval, Gap.get]
    split
    · rw [lower_correct hB, factor, scale_pos (pow_pos (by omega : (0 : ℤ) < B) m)]
    · rename_i he
      rw [top_wins hB ha (by omega)]
      simp [Code.eval]

end FixedQuery.Three
