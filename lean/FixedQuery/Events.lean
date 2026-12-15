import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.ModEq

/-!
# Four named indices and divisibility

The index on `Tests` counts occurrences of the comparison. Arguments of atoms
are evaluated natural numbers. The definitions of `read`, `event` and
`divides` use only addition, order and coefficients fixed by the base.

Write `P = B ^ D - 1`. Instead of taking floors of rational numbers, we
locate `B ^ e * B ^ D` between two successive values of `h * P + D + 1`.
-/

namespace FixedQuery.Comparison

def A (B n : ℕ) : ℕ := n * B ^ n

/-- The extra relation on named indices. -/
def R (B x y z w : ℕ) : Prop :=
  B * A B y + A B z ≤ A B x + B * A B w

/-- A positive conjunction, indexed by its exact number of comparisons. -/
inductive Tests : ℕ → Type where
  | eq (x y : ℕ) : Tests 0
  | le (x y : ℕ) : Tests 0
  | lt (x y : ℕ) : Tests 0
  | cmp (x y z w : ℕ) : Tests 1
  | both {i j : ℕ} (p : Tests i) (q : Tests j) : Tests (i + j)

def Holds (B : ℕ) : {i : ℕ} → Tests i → Prop
  | _, .eq x y => x = y
  | _, .le x y => x ≤ y
  | _, .lt x y => x < y
  | _, .cmp x y z w => R B x y z w
  | _, .both p q => Holds B p ∧ Holds B q

/-- Evaluate the reading `m + D + 1`, using opposite comparisons at `m`
and `m + 1`. -/
def read (D e m : ℕ) : Tests 2 :=
  .both (.cmp (m + D + e + 1) (m + D + e) (m + D + 1) m)
    (.cmp (m + 1 + D + 1) (m + 1) (m + 1 + D + e + 1) (m + 1 + D + e))

/-- Detect an increase of exactly `B` relative to the scaled reading. -/
def event (B D e m n : ℕ) : Tests 4 :=
  .both (read D e m) (.both (read D (e + 1) n)
    (.eq (n + D + 1) (B * (m + D + 1) + B)))

variable {B D e m n d : ℕ}

private theorem normalize (B D e m : ℕ) :
    A B (m + D + e + 1) + B * A B m =
      B * A B (m + D + e) + (B ^ e * B ^ D + m) * B ^ (m + 1) ∧
    A B (m + D + 1) = ((m + D + 1) * B ^ D) * B ^ (m + 1) := by
  unfold A
  simp only [Nat.pow_add, pow_one]
  constructor <;> ring

private theorem read_interval (hB : 2 ≤ B) :
    Holds B (read D e m) ↔
      (m + D + 1) * (B ^ D - 1) + (D + 1) ≤ B ^ e * B ^ D ∧
      B ^ e * B ^ D ≤ (m + D + 1 + 1) * (B ^ D - 1) + (D + 1) := by
  simp only [read, Holds, R]
  obtain ⟨h₁, h₂⟩ := normalize B D e m
  obtain ⟨h₃, h₄⟩ := normalize B D e (m + 1)
  have hp : 0 < B := by omega
  have he (k : ℕ) :
      (k + D + 1) * B ^ D = (k + D + 1) * (B ^ D - 1) + (k + D + 1) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pow_pos hp)]
  rw [h₁, h₂, Nat.add_le_add_iff_left, Nat.mul_le_mul_right_iff (Nat.pow_pos hp)]
  rw [Nat.add_comm (B * A B (m + 1)), Nat.add_comm (A B (m + 1 + D + 1)),
    h₃, h₄, Nat.add_le_add_iff_left, Nat.mul_le_mul_right_iff (Nat.pow_pos hp)]
  rw [he m, he (m + 1), show m + 1 + D + 1 = m + D + 1 + 1 by omega]
  omega

private theorem locate {h q P c X : ℕ} (hc : 1 < c) (hcP : c ≤ P)
    (hpos : 0 < X) (hX : X ≤ P + 1) (hne : X ≠ c) :
    (h * P + c ≤ q * P + X ∧ q * P + X ≤ (h + 1) * P + c) ↔
      h + (if X < c then 1 else 0) = q := by
  have step (i : ℕ) : (i + 1) * P = i * P + P := by ring
  rw [step]
  split <;> constructor
  · intro hpair
    have low : h < q := by
      by_contra! hle
      have := Nat.mul_le_mul_right P hle
      omega
    by_contra hne'
    have hle := Nat.mul_le_mul_right P (show h + 1 + 1 ≤ q by omega)
    rw [step, step] at hle
    omega
  · intro heq
    rw [← heq, step]
    omega
  · intro hpair
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne (show h ≠ q by omega) with hlt | hgt
    · have hle := Nat.mul_le_mul_right P (show h + 1 ≤ q by omega)
      rw [step] at hle
      omega
    · have hle := Nat.mul_le_mul_right P (show q + 1 ≤ h by omega)
      rw [step] at hle
      omega
  · intro heq
    rw [← heq, Nat.add_zero]
    omega

private theorem period_growth (hB : 2 ≤ B) (hD : 4 ≤ D) : D + 1 < B ^ D := by
  induction D, hD using Nat.le_induction with
  | base =>
    have : 16 ≤ B ^ 4 := Nat.pow_le_pow_left hB 4
    omega
  | succ D hD ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul_left (B ^ D) hB
    omega

private theorem no_tie (hB : 2 ≤ B) (hD : 4 ≤ D) (hdiv : B ∣ D) (i : ℕ) :
    B ^ i ≠ D + 1 := by
  cases i with
  | zero => rw [Nat.pow_zero]; omega
  | succ j =>
    intro h
    have hd : B ∣ D + 1 := by rw [← h, Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    have := Nat.le_of_dvd (show 0 < 1 by decide) ((Nat.dvd_add_right hdiv).mp hd)
    omega

private theorem quotient (hB : 2 ≤ B) (hD : 4 ≤ D) (he : D ≤ e) :
    ∃ q, D + 1 < q ∧ B ^ e * B ^ D = q * (B ^ D - 1) + B ^ (e % D) := by
  have hp : 0 < B := by omega
  have hM : 1 ≤ B ^ D := Nat.pow_pos hp
  have hmod : B ^ e ≡ B ^ (e % D) [MOD B ^ D - 1] := by
    have h := ((Nat.modEq_sub hM).pow (e / D)).mul_right (B ^ (e % D))
    rwa [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod, one_pow, one_mul] at h
  have hle := Nat.pow_le_pow_right hp (Nat.mod_le e D)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
  have hq := (period_growth hB hD).trans_le (Nat.pow_le_pow_right hp he)
  refine ⟨B ^ e + k, by omega, ?_⟩
  have hid : B ^ e * (B ^ D - 1) + B ^ e = B ^ e * B ^ D := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hM]
  rw [Nat.add_mul, Nat.mul_comm k, ← hk]
  omega

/-- The same quotient step works at the wrap: the residual exponent may
equal `D` on the second reading. -/
private theorem read_digit {q i : ℕ} (hB : 2 ≤ B) (hD : 4 ≤ D) (hdiv : B ∣ D)
    (hi : i ≤ D) (hq : B ^ e * B ^ D = q * (B ^ D - 1) + B ^ i) :
    Holds B (read D e m) ↔
      m + D + 1 + (if B ^ i < D + 1 then 1 else 0) = q := by
  have hp : 0 < B := by omega
  have := period_growth hB hD
  rw [read_interval hB, hq]
  exact locate (by omega) (by omega) (Nat.pow_pos hp)
    (by have := Nat.pow_le_pow_right hp hi; omega) (no_tie hB hD hdiv i)

/-- Reading at the period gives exactly the corresponding power. -/
theorem power_read (hB : 2 ≤ B) (hD : 4 ≤ D) (hdiv : B ∣ D) :
    Holds B (read D D m) ↔ m + D + 1 = B ^ D := by
  have hq : B ^ D * B ^ D = (B ^ D + 1) * (B ^ D - 1) + B ^ 0 := by
    have h : B ^ D - 1 + 1 = B ^ D := Nat.sub_add_cancel (Nat.pow_pos (by omega))
    calc
      _ = B ^ D * (B ^ D - 1 + 1) := by rw [h]
      _ = _ := by rw [Nat.pow_zero]; nlinarith
  rw [read_digit hB hD hdiv (Nat.zero_le D) hq, Nat.pow_zero, if_pos (by omega)]
  omega

private def Cut (B D i : ℕ) : Prop := B ^ i < D + 1 ∧ D + 1 < B ^ (i + 1)

private theorem event_digit {q : ℕ} (hB : 2 ≤ B) (hD : 4 ≤ D) (hdiv : B ∣ D)
    (hq : B ^ e * B ^ D = q * (B ^ D - 1) + B ^ (e % D)) :
    Holds B (event B D e m n) ↔
      Cut B D (e % D) ∧ m + D + 1 + 1 = q ∧ n + D + 1 = B * q := by
  have hi : e % D < D := Nat.mod_lt _ (by omega)
  have hq' : B ^ (e + 1) * B ^ D =
      B * q * (B ^ D - 1) + B ^ (e % D + 1) := by
    calc
      _ = B * (B ^ e * B ^ D) := by rw [Nat.pow_succ]; ring
      _ = _ := by rw [hq, Nat.pow_succ]; ring
  change (Holds B (read D e m) ∧ Holds B (read D (e + 1) n) ∧
    n + D + 1 = B * (m + D + 1) + B) ↔ _
  rw [read_digit hB hD hdiv hi.le hq, read_digit (i := e % D + 1) hB hD hdiv hi hq']
  have hn := no_tie hB hD hdiv (e % D + 1)
  unfold Cut
  constructor
  · rintro ⟨hm, hn', heq⟩
    have hs := congrArg (B * ·) hm
    rw [Nat.mul_add] at hs
    by_cases h : B ^ (e % D) < D + 1
    · rw [if_pos h] at hm hs
      rw [Nat.mul_one] at hs
      split at hn' <;> omega
    · rw [if_neg h, Nat.mul_zero] at hs
      split at hn' <;> omega
  · rintro ⟨⟨hl, hh⟩, hm, hn'⟩
    rw [if_pos hl, if_neg (by omega), Nat.add_zero, hm, hn', ← hm, Nat.mul_succ]
    exact ⟨rfl, rfl, rfl⟩

private theorem cut_unique {i j : ℕ} (hB : 2 ≤ B) (hi : Cut B D i) (hj : Cut B D j) :
    i = j := by
  have hij := (Nat.pow_lt_pow_iff_right hB).mp (hi.1.trans hj.2)
  have hji := (Nat.pow_lt_pow_iff_right hB).mp (hj.1.trans hi.2)
  omega

private theorem cut_exists (hB : 2 ≤ B) (hD : 4 ≤ D) (hdiv : B ∣ D) :
    ∃ i, i < D ∧ Cut B D i := by
  suffices ∀ j : ℕ, D + 1 < B ^ j → ∃ i, i < j ∧ Cut B D i from
    this D (period_growth hB hD)
  intro j
  induction j with
  | zero => rw [Nat.pow_zero]; omega
  | succ j ih =>
    intro h
    rcases Nat.lt_or_gt_of_ne (no_tie hB hD hdiv j) with hl | hh
    · exact ⟨j, Nat.lt_succ_self j, hl, h⟩
    · obtain ⟨i, hi, hc⟩ := ih hh
      exact ⟨i, by omega, hc⟩

private theorem event_sound (hB : 2 ≤ B) (hD : 4 ≤ D) (hdiv : B ∣ D) (he : D ≤ e)
    (h : Holds B (event B D e m n)) : Cut B D (e % D) := by
  obtain ⟨q, _, hq⟩ := quotient hB hD he
  exact ((event_digit hB hD hdiv hq).mp h).1

private theorem event_complete (hB : 2 ≤ B) (hD : 4 ≤ D) (hdiv : B ∣ D) (he : D ≤ e)
    (h : Cut B D (e % D)) : ∃ m n, Holds B (event B D e m n) := by
  obtain ⟨q, hsize, hq⟩ := quotient hB hD he
  have := Nat.le_mul_of_pos_left q (show 0 < B by omega)
  exact ⟨q - (D + 2), B * q - (D + 1), (event_digit hB hD hdiv hq).mpr
    ⟨h, by omega, by omega⟩⟩

private theorem event_unique {m' n' : ℕ}
    (hB : 2 ≤ B) (hD : 4 ≤ D) (hdiv : B ∣ D) (he : D ≤ e)
    (h : Holds B (event B D e m n)) (h' : Holds B (event B D e m' n')) :
    m = m' ∧ n = n' := by
  obtain ⟨q, _, hq⟩ := quotient hB hD he
  obtain ⟨_, hm, hn⟩ := (event_digit hB hD hdiv hq).mp h
  obtain ⟨_, hm', hn'⟩ := (event_digit hB hD hdiv hq).mp h'
  omega

/-- The period is a linear term for fixed `B`. -/
def period (B d : ℕ) : ℕ := 2 * B * d

private theorem period_spec (hB : 2 ≤ B) (hd : 1 ≤ d) :
    4 ≤ period B d ∧ B ∣ period B d := by
  unfold period
  constructor
  · have := Nat.mul_le_mul_left (2 * B) hd
    omega
  · exact ⟨2 * d, by ring⟩

theorem read_period (hB : 2 ≤ B) (hd : 1 ≤ d) :
    Holds B (read (period B d) (period B d) m) ↔
      m + period B d + 1 = B ^ period B d := by
  obtain ⟨hD, hdiv⟩ := period_spec hB hd
  exact power_read hB hD hdiv

theorem read_exists (hB : 2 ≤ B) (hd : 1 ≤ d) :
    ∃ m, Holds B (read (period B d) (period B d) m) := by
  have := period_growth hB (period_spec hB hd).1
  exact ⟨B ^ period B d - (period B d + 1), (read_period hB hd).mpr (by omega)⟩

/-- All five natural-number witnesses for a divisibility test. The offset
`u` is the predecessor of the first exponent above the threshold. -/
structure DivAux where
  u : ℕ
  p : ℕ
  q : ℕ
  v : ℕ
  w : ℕ

/-- Two events, each using four comparisons. -/
def divides (B d n : ℕ) (a : DivAux) : Tests 8 :=
  let D := period B d
  .both (.le 1 d) (.both (.lt a.u D)
    (.both (event B D (D + a.u) a.p a.q)
      (event B D (D + (2 * B * n + a.u)) a.v a.w)))

private theorem shift_iff {u : ℕ} (hB : 2 ≤ B) (hu : u < period B d) :
    (2 * B * n + u) % period B d = u ↔ d ∣ n := by
  constructor
  · intro h
    have hm : 2 * B * n + u ≡ 0 + u [MOD period B d] := by
      rw [Nat.ModEq, h, Nat.zero_add, Nat.mod_eq_of_lt hu]
    have hd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' u hm)
    exact Nat.dvd_of_mul_dvd_mul_left (show 0 < 2 * B by omega) hd
  · intro h
    have hd : period B d ∣ 2 * B * n := Nat.mul_dvd_mul_left _ h
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add,
      Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hu]

theorem divides_sound {a : DivAux} (hB : 2 ≤ B)
    (h : Holds B (divides B d n a)) : 1 ≤ d ∧ d ∣ n := by
  obtain ⟨hd, hu, h₁, h₂⟩ := h
  obtain ⟨hD, hdiv⟩ := period_spec hB hd
  have h₃ := event_sound hB hD hdiv (Nat.le_add_right _ _) h₁
  have h₄ := event_sound hB hD hdiv (Nat.le_add_right _ _) h₂
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hu] at h₃
  rw [Nat.add_mod_left] at h₄
  exact ⟨hd, (shift_iff hB hu).mp (cut_unique hB h₄ h₃)⟩

theorem divides_complete (hB : 2 ≤ B) (hd : 1 ≤ d) (h : d ∣ n) :
    ∃ a, Holds B (divides B d n a) := by
  obtain ⟨hD, hdiv⟩ := period_spec hB hd
  obtain ⟨u, hu, hc⟩ := cut_exists hB hD hdiv
  have hc₁ : Cut B (period B d) ((period B d + u) % period B d) := by
    rwa [Nat.add_mod_left, Nat.mod_eq_of_lt hu]
  have hc₂ : Cut B (period B d) ((period B d + (2 * B * n + u)) % period B d) := by
    rwa [Nat.add_mod_left, (shift_iff hB hu).mpr h]
  obtain ⟨p, q, h₁⟩ := event_complete hB hD hdiv (Nat.le_add_right _ _) hc₁
  obtain ⟨v, w, h₂⟩ := event_complete hB hD hdiv (Nat.le_add_right _ _) hc₂
  exact ⟨⟨u, p, q, v, w⟩, hd, hu, h₁, h₂⟩

theorem divides_unique {a b : DivAux} (hB : 2 ≤ B)
    (h : Holds B (divides B d n a)) (h' : Holds B (divides B d n b)) : a = b := by
  rcases a with ⟨u, p, q, v, w⟩
  rcases b with ⟨u', p', q', v', w'⟩
  obtain ⟨hd, hu, h₁, h₂⟩ := h
  obtain ⟨_, hu', h₁', h₂'⟩ := h'
  obtain ⟨hD, hdiv⟩ := period_spec hB hd
  have h₃ := event_sound hB hD hdiv (Nat.le_add_right _ _) h₁
  have h₃' := event_sound hB hD hdiv (Nat.le_add_right _ _) h₁'
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hu] at h₃
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hu'] at h₃'
  have heq : u = u' := cut_unique hB h₃ h₃'
  subst u'
  have hpq : p = p' ∧ q = q' := event_unique hB hD hdiv (Nat.le_add_right _ _) h₁ h₁'
  have hvw : v = v' ∧ w = w' := event_unique hB hD hdiv (Nat.le_add_right _ _) h₂ h₂'
  rw [hpq.1, hpq.2, hvw.1, hvw.2]

end FixedQuery.Comparison
