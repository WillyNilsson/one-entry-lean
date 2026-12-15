import FixedQuery.Events

/-!
# Multiplication from a single four-index comparison

Theorem 9.1. The existential variables are the natural-number fields of
`Aux`, including all three `DivAux` records. The test itself uses only
positive conjunctions, addition, order, multiplication by fixed coefficients
and the primitive comparison. Its type records the 28 occurrences of `R`.
-/

namespace FixedQuery.Comparison

/-- Two powers, the common multiple and four differences. -/
structure Wires where
  M : ℕ
  Q : ℕ
  T : ℕ
  U : ℕ
  V : ℕ
  X : ℕ
  Z : ℕ

/-- The full existential tuple. -/
structure Aux where
  wires : Wires
  m : ℕ
  n : ℕ
  a : DivAux
  b : DivAux
  c : DivAux

/-- A power reading with a named output. -/
def power (B d m v : ℕ) : Tests 2 :=
  let D := period B d
  .both (read D D m) (.eq (m + D + 1) v)

/-- All differences are defined using addition on naturals. -/
def linear (x y z : ℕ) (w : Wires) : Tests 0 :=
  .both (.eq (w.U + 1) w.M)
    (.both (.eq (w.V + y) w.M)
      (.both (.eq (w.X + x) w.T)
        (.both (.eq (w.Z + z) w.T)
          (.both (.lt (w.T + w.M) w.Q) (.lt z w.V)))))

/-- The concrete conjunction. For fixed `B`, every index of every
comparison is an affine expression in the free and existential variables. -/
def multiplication (B x y z : ℕ) (a : Aux) : Tests 28 :=
  let d := x + y + 1
  let w := a.wires
  .both (power B d a.m w.M)
    (.both (power B (2 * d) a.n w.Q)
      (.both (linear x y z w)
        (.both (divides B w.M w.T a.a)
          (.both (divides B w.U w.X a.b) (divides B w.V w.Z a.c)))))

variable {B d m v x y z : ℕ} {a b : Aux}

private theorem power_iff (hB : 2 ≤ B) (hd : 1 ≤ d) :
    Holds B (power B d m v) ↔ v = B ^ period B d ∧ m + period B d + 1 = v := by
  change (Holds B (read (period B d) (period B d) m) ∧ m + period B d + 1 = v) ↔ _
  rw [read_period hB hd]
  omega

private theorem power_exists (hB : 2 ≤ B) (hd : 1 ≤ d)
    (hv : v = B ^ period B d) : ∃ m, Holds B (power B d m v) := by
  obtain ⟨m, hm⟩ := read_exists hB hd
  exact ⟨m, (power_iff hB hd).mpr ⟨hv, ((read_period hB hd).mp hm).trans hv.symm⟩⟩

private theorem second_power (B d : ℕ) :
    B ^ period B (2 * d) = B ^ period B d * B ^ period B d := by
  rw [← Nat.pow_add]
  unfold period
  congr 1
  ring

private theorem large (hB : 2 ≤ B) (x y : ℕ) :
    x + 1 < B ^ period B (x + y + 1) ∧ x * y + y < B ^ period B (x + y + 1) := by
  let d := x + y + 1
  have hbase : 16 ≤ B ^ (2 * B) := by
    have hl : 16 ≤ B ^ 4 := Nat.pow_le_pow_left hB 4
    exact hl.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hs : d ^ 2 < 16 ^ d := by
    have h : d < 4 ^ d := Nat.lt_pow_self (by decide)
    have hsq : d ^ 2 < (4 ^ d) ^ 2 := by nlinarith
    rwa [← Nat.pow_mul, Nat.mul_comm d, Nat.pow_mul, show 4 ^ 2 = 16 by decide] at hsq
  have hbig : d ^ 2 < B ^ period B d := by
    unfold period
    rw [Nat.pow_mul]
    exact hs.trans_le (Nat.pow_le_pow_left hbase d)
  unfold d at hbig
  constructor <;> nlinarith [Nat.zero_le (x * y), Nat.zero_le x, Nat.zero_le y]

/-- Both modular steps use this same reduction. If `T = k * M` and
`M = u + m`, then the remainder of `T` modulo `u` is `k * m` whenever
that product is less than `u`. -/
private theorem remainder {u M k T r s : ℕ}
    (hM : u + m = M) (hT : T = k * M) (hrT : s + r = T) (hs : u ∣ s)
    (hr : r < u) (hk : k * m < u) : r = k * m := by
  have h₁ : r ≡ T [MOD u] := by
    rw [← hrT, Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hs, Nat.zero_add,
      Nat.mod_mod]
  have h₂ : M ≡ m [MOD u] := by rw [← hM, Nat.ModEq, Nat.add_mod_left]
  rw [hT] at h₁
  exact (h₁.trans (h₂.mul_left k)).eq_of_lt_of_lt hr hk

/-- Arithmetic content after the comparison witnesses have been eliminated. -/
private structure Spec (B x y z : ℕ) (w : Wires) : Prop where
  first : w.M = B ^ period B (x + y + 1)
  second : w.Q = w.M * w.M
  equations : Holds B (linear x y z w)
  multiple : w.M ∣ w.T
  modOne : w.U ∣ w.X
  modY : w.V ∣ w.Z

private theorem spec_of_holds (hB : 2 ≤ B) (h : Holds B (multiplication B x y z a)) :
    Spec B x y z a.wires := by
  obtain ⟨hm, hn, hl, ha, hb, hc⟩ := h
  have hM := ((power_iff hB (by omega)).mp hm).1
  have hQ := ((power_iff hB (by omega)).mp hn).1
  rw [second_power, ← hM] at hQ
  exact ⟨hM, hQ, hl, (divides_sound hB ha).2, (divides_sound hB hb).2,
    (divides_sound hB hc).2⟩

private theorem scale {w : Wires} (hB : 2 ≤ B) (s : Spec B x y z w) :
    w.T = x * w.M ∧ z = x * y := by
  have hbig := large hB x y
  rw [← s.first] at hbig
  have hlin := s.equations
  simp only [linear, Holds] at hlin
  obtain ⟨hu, hv, hx, hz, ht, hbound⟩ := hlin
  obtain ⟨k, hk⟩ := s.multiple
  rw [Nat.mul_comm] at hk
  have hku : k < w.U := by
    rw [hk, s.second, ← Nat.succ_mul] at ht
    have hlt : k + 1 < w.M := Nat.lt_of_mul_lt_mul_right ht
    omega
  have hxk := remainder hu hk hx s.modOne (by omega) (by omega)
  rw [Nat.mul_one] at hxk
  subst k
  exact ⟨hk, remainder hv hk hz s.modY hbound (by omega)⟩

private theorem wires_unique {w w' : Wires} (hB : 2 ≤ B)
    (s : Spec B x y z w) (s' : Spec B x y z w') : w = w' := by
  have hM := s.first.trans s'.first.symm
  have hQ : w.Q = w'.Q := by rw [s.second, s'.second, hM]
  have hT : w.T = w'.T := by rw [(scale hB s).1, (scale hB s').1, hM]
  have hlin := s.equations
  have hlin' := s'.equations
  simp only [linear, Holds] at hlin hlin'
  obtain ⟨hu, hv, hx, hz, _⟩ := hlin
  obtain ⟨hu', hv', hx', hz', _⟩ := hlin'
  have hU := Nat.add_right_cancel ((hu.trans hM).trans hu'.symm)
  have hV := Nat.add_right_cancel ((hv.trans hM).trans hv'.symm)
  have hX := Nat.add_right_cancel ((hx.trans hT).trans hx'.symm)
  have hZ := Nat.add_right_cancel ((hz.trans hT).trans hz'.symm)
  cases w
  cases w'
  rw [Wires.mk.injEq]
  exact ⟨hM, hQ, hT, hU, hV, hX, hZ⟩

/-- Existence of all auxiliary variables at the product. -/
theorem multiplication_complete (hB : 2 ≤ B) (x y : ℕ) :
    ∃ a, Holds B (multiplication B x y (x * y) a) := by
  let d := x + y + 1
  let M := B ^ period B d
  let w : Wires := ⟨M, M * M, x * M, M - 1, M - y, x * (M - 1), x * (M - y)⟩
  have hbig : x + 1 < M ∧ x * y + y < M := large hB x y
  have hu : M - 1 + 1 = M := Nat.sub_add_cancel (by omega)
  have hv : M - y + y = M := Nat.sub_add_cancel (by omega)
  have hlin : Holds B (linear x y (x * y) w) := by
    simp only [linear, Holds, w]
    refine ⟨hu, hv, ?_, ?_, ?_, by omega⟩
    · rw [← Nat.mul_succ, Nat.succ_eq_add_one, hu]
    · rw [← Nat.mul_add, hv]
    · rw [← Nat.succ_mul]
      exact Nat.mul_lt_mul_of_pos_right hbig.1 (by omega)
  obtain ⟨m, hm⟩ := power_exists (d := d) hB (by omega) rfl
  obtain ⟨n, hn⟩ := power_exists (d := 2 * d) hB (by omega) (second_power B d).symm
  obtain ⟨a, ha⟩ := divides_complete hB (show 1 ≤ M by omega) (Nat.dvd_mul_left M x)
  obtain ⟨b, hb⟩ := divides_complete hB (show 1 ≤ M - 1 by omega) (Nat.dvd_mul_left (M - 1) x)
  obtain ⟨c, hc⟩ := divides_complete hB (show 1 ≤ M - y by omega) (Nat.dvd_mul_left (M - y) x)
  exact ⟨⟨w, m, n, a, b, c⟩, hm, hn, hlin, ha, hb, hc⟩

/-- Every solution of the conjunction computes the product. -/
theorem multiplication_sound (hB : 2 ≤ B) (h : Holds B (multiplication B x y z a)) :
    z = x * y :=
  (scale hB (spec_of_holds hB h)).2

/-- Any two full witnesses for a fixed triple coincide. -/
theorem multiplication_unique (hB : 2 ≤ B)
    (h : Holds B (multiplication B x y z a)) (h' : Holds B (multiplication B x y z b)) :
    a = b := by
  rcases a with ⟨w, m, n, a₁, a₂, a₃⟩
  rcases b with ⟨w', m', n', b₁, b₂, b₃⟩
  have hw : w = w' := wires_unique hB (spec_of_holds hB h) (spec_of_holds hB h')
  subst w'
  obtain ⟨hm, hn, _, h₁, h₂, h₃⟩ := h
  obtain ⟨hm', hn', _, h₁', h₂', h₃'⟩ := h'
  have em : m = m' := Nat.add_right_cancel (Nat.add_right_cancel
    (((power_iff hB (by omega)).mp hm).2.trans ((power_iff hB (by omega)).mp hm').2.symm))
  have en : n = n' := Nat.add_right_cancel (Nat.add_right_cancel
    (((power_iff hB (by omega)).mp hn).2.trans ((power_iff hB (by omega)).mp hn').2.symm))
  have e₁ : a₁ = b₁ := divides_unique hB h₁ h₁'
  have e₂ : a₂ = b₂ := divides_unique hB h₂ h₂'
  have e₃ : a₃ = b₃ := divides_unique hB h₃ h₃'
  rw [em, en, e₁, e₂, e₃]

/-- The projection of the 28-comparison conjunction is multiplication. -/
theorem multiplication_iff (hB : 2 ≤ B) :
    (∃ a, Holds B (multiplication B x y z a)) ↔ z = x * y := by
  constructor
  · rintro ⟨a, ha⟩
    exact multiplication_sound hB ha
  · rintro rfl
    exact multiplication_complete hB x y

/-- The product and the entire tuple of auxiliaries are jointly unique. -/
theorem multiplication_existsUnique (hB : 2 ≤ B) (x y : ℕ) :
    ∃! p : ℕ × Aux, Holds B (multiplication B x y p.1 p.2) := by
  obtain ⟨a, ha⟩ := multiplication_complete hB x y
  refine ⟨(x * y, a), ha, ?_⟩
  rintro ⟨z, b⟩ hb
  have hz : z = x * y := multiplication_sound hB hb
  subst z
  exact Prod.ext rfl (multiplication_unique hB hb ha)

end FixedQuery.Comparison
