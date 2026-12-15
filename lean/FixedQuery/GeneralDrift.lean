import FixedQuery.Drift

/-!
# Recovering a graph from a tail of an integer sequence

Only nonnegative values are available through the unary predicate. The
hypotheses isolate a strictly increasing positive tail and separate one
shift from two by a fixed rational ratio. A list of signed coefficients
acts on a window starting anywhere on that tail.
-/

namespace FixedQuery.GeneralDrift

open Drift

/-- Only the nonnegative range of the sequence is named. -/
def Range (f : ℕ → ℤ) (x : ℕ) : Prop := ∃ i, (x : ℤ) = f i

/-- Tail data. The separating ratio is `p / q`, with denominators cleared. -/
structure Tail (f : ℕ → ℤ) where
  N : ℕ
  C : ℕ
  p : ℕ
  q : ℕ
  hq : 0 < q
  cut : ∀ i, N ≤ i ↔ (C : ℤ) < f i
  rise : ∀ i, N ≤ i → f i < f (i + 1)
  near : ∀ i, N ≤ i → (q : ℤ) * f (i + 1) < (p : ℤ) * f i
  far : ∀ i, N ≤ i → (p : ℤ) * f i ≤ (q : ℤ) * f (i + 2)

/-- A signed integral combination of consecutive samples. -/
def window (f : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: cs, i => c * f i + window f cs (i + 1)

/-- The target graph is a fixed affine combination on the tail. -/
structure Extraction (f : ℕ → ℤ) (N : ℕ) (g : ℕ → ℕ) where
  coeffs : List ℤ
  factor : ℕ
  offset : ℤ
  pos : 0 < factor
  eqn : ∀ i, N ≤ i → (factor : ℤ) * (g i : ℤ) + offset = window f coeffs i

variable {f : ℕ → ℤ} {g : ℕ → ℕ} {i j x y u v : ℕ}
variable {Γ : Type} {s t a b : Γ → ℕ}

namespace Tail

variable (D : Tail f)

theorem mono (hi : D.N ≤ i) (hij : i ≤ j) : f i ≤ f j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact ih.trans (D.rise j (hi.trans hij)).le

theorem sample (hi : D.N ≤ i) : ∃ x : ℕ, (x : ℤ) = f i := by
  have := (D.cut i).mp hi
  exact ⟨(f i).toNat, Int.toNat_of_nonneg (by omega)⟩

/-- The first value in a step is already known to be on the tail. -/
def Step (x y : ℕ) : Prop := Range f y ∧ x < y ∧ D.q * y < D.p * x

theorem step_iff (hi : D.N ≤ i) (hx : (x : ℤ) = f i) :
    D.Step x y ↔ (y : ℤ) = f (i + 1) := by
  constructor
  · rintro ⟨⟨j, hy⟩, hxy, hgap⟩
    have hij : f i < f j := by omega
    have hj := (D.cut j).mpr (((D.cut i).mp hi).trans hij)
    have h₁ : i < j := lt_of_not_ge fun h => hij.not_ge (D.mono hj h)
    have h₂ : j < i + 2 := by
      by_contra! h
      have hfar := (D.far i hi).trans
        (mul_le_mul_of_nonneg_left (D.mono (by omega : D.N ≤ i + 2) h)
          (by omega : 0 ≤ (D.q : ℤ)))
      rw [← hx, ← hy] at hfar
      exact hgap.not_ge (by exact_mod_cast hfar)
    rwa [show j = i + 1 by omega] at hy
  · intro hy
    refine ⟨⟨i + 1, hy⟩, ?_, ?_⟩
    · have := D.rise i hi
      omega
    · have h := D.near i hi
      rw [← hx, ← hy] at h
      exact_mod_cast h

theorem step_pe (hs : Linear s) (ht : Linear t) :
    PE (Range f) (fun d => D.Step (s d) (t d)) :=
  .and (.mem ht) (.and (.lt hs ht) (.lt (ht.scale D.q) (hs.scale D.p)))

/-- Move a negative coefficient to the other side of a natural equality.
The recursion on the fixed coefficient list creates finitely many binders. -/
def Follow : List ℤ → ℕ → ℕ → ℕ → Prop
  | [], _, u, v => u = v
  | c :: cs, x, u, v =>
    ∃ y, D.Step x y ∧ Follow cs y (u + c.toNat * x) (v + (-c).toNat * x)

theorem follow_pe (cs : List ℤ) (hs : Linear s) (ha : Linear a) (hb : Linear b) :
    PE (Range f) (fun d => D.Follow cs (s d) (a d) (b d)) := by
  induction cs generalizing Γ with
  | nil => exact .eq ha hb
  | cons c cs ih =>
    simp only [Follow]
    apply PE.ex
    exact .and (D.step_pe hs.shift .last)
      (ih .last (ha.add (hs.scale c.toNat)).shift (hb.add (hs.scale (-c).toNat)).shift)

theorem follow_iff (cs : List ℤ) (hi : D.N ≤ i) (hx : (x : ℤ) = f i) :
    D.Follow cs x u v ↔ (u : ℤ) + window f cs i = (v : ℤ) := by
  induction cs generalizing i x u v with
  | nil => simp [Follow, window]
  | cons c cs ih =>
    obtain ⟨y, hy⟩ := D.sample (by omega : D.N ≤ i + 1)
    have hstep : ∀ z, D.Step x z ↔ z = y := by
      intro z
      rw [D.step_iff hi hx, ← hy]
      omega
    simp only [Follow, hstep, exists_eq_left, ih (by omega : D.N ≤ i + 1) hy, window,
      Nat.cast_add, Nat.cast_mul, hx]
    have hc : (c.toNat : ℤ) - ((-c).toNat : ℤ) = c := by omega
    have h := congrArg (fun z => z * f i) hc
    constructor <;> intro he <;> linarith only [he, h]

/-- A fixed linear combination evaluated with natural witnesses only. -/
def Eval (E : Extraction f D.N g) (x y : ℕ) : Prop :=
  D.Follow E.coeffs x (-E.offset).toNat (E.factor * y + E.offset.toNat)

theorem eval_pe (E : Extraction f D.N g) (hs : Linear s) (ht : Linear t) :
    PE (Range f) (fun d => D.Eval E (s d) (t d)) :=
  D.follow_pe E.coeffs hs (.const _) ((ht.scale E.factor).add (.const _))

theorem eval_iff (E : Extraction f D.N g) (hi : D.N ≤ i) (hx : (x : ℤ) = f i) :
    D.Eval E x y ↔ y = g i := by
  unfold Eval
  rw [D.follow_iff E.coeffs hi hx, ← E.eqn i hi, Nat.cast_add, Nat.cast_mul]
  have hoff : (E.offset.toNat : ℤ) - ((-E.offset).toNat : ℤ) = E.offset := by omega
  constructor
  · intro h
    have he : (E.factor : ℤ) * y = E.factor * (g i : ℤ) := by linarith only [h, hoff]
    exact Nat.eq_of_mul_eq_mul_left E.pos (by exact_mod_cast he)
  · rintro rfl
    omega

/-- Both combinations start at the very same range value. -/
def OnTail (I : Extraction f D.N id) (E : Extraction f D.N g) (x y : ℕ) : Prop :=
  ∃ z, Range f z ∧ D.C < z ∧ D.Eval I z x ∧ D.Eval E z y

theorem onTail_pe (I : Extraction f D.N id) (E : Extraction f D.N g)
    (hs : Linear s) (ht : Linear t) :
    PE (Range f) (fun d => D.OnTail I E (s d) (t d)) := by
  unfold OnTail
  apply PE.ex
  exact .and (.mem .last) <| .and (.lt (.const D.C) .last) <|
    .and (D.eval_pe I .last hs.shift) (D.eval_pe E .last ht.shift)

theorem onTail_iff (I : Extraction f D.N id) (E : Extraction f D.N g) :
    D.OnTail I E x y ↔ D.N ≤ x ∧ y = g x := by
  constructor
  · rintro ⟨z, ⟨i, hz⟩, hc, hx, hy⟩
    have hi := (D.cut i).mpr (by omega)
    have hxi : x = i := (D.eval_iff I hi hz).mp hx
    rw [hxi]
    exact ⟨hi, (D.eval_iff E hi hz).mp hy⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨z, hz⟩ := D.sample hx
    have := (D.cut x).mp hx
    exact ⟨z, ⟨x, hz⟩, by omega, (D.eval_iff I hx hz).mpr rfl, (D.eval_iff E hx hz).mpr rfl⟩

end Tail

/-- Any finite initial graph uses only comparisons and a finite disjunction. -/
theorem prefix_pe {R : ℕ → Prop} (g : ℕ → ℕ) (N : ℕ) (hs : Linear s) (ht : Linear t) :
    PE R (fun d => s d < N ∧ t d = g (s d)) := by
  induction N with
  | zero =>
    exact (PE.lt (R := R) hs .zero).congr fun d => by simp
  | succ N ih =>
    apply (ih.or (.and (.eq hs (.const N)) (.eq ht (.const (g N))))).congr
    intro d
    rcases Nat.lt_trichotomy (s d) N with h | h | h
    · simp [h, h.ne, Nat.lt_succ_of_lt h]
    · simp [h]
    · simp [h.ne', Nat.not_lt_of_ge h.le, Nat.not_lt_of_ge h]

namespace Tail

variable (D : Tail f)

/-- A finite initial table and the linear tests on the tail give the entire graph. -/
theorem graph_pe (I : Extraction f D.N id) (E : Extraction f D.N g)
    (hs : Linear s) (ht : Linear t) :
    PE (Range f) (fun d => t d = g (s d)) := by
  apply ((prefix_pe g D.N hs ht).or (D.onTail_pe I E hs ht)).congr
  intro d
  rw [D.onTail_iff, ← or_and_right]
  simp [lt_or_ge]

/-- Recover both powers and weighted powers at an arbitrary input. -/
theorem readings_pe (B : ℕ) (I : Extraction f D.N id)
    (T : Extraction f D.N (fun i => B ^ i))
    (A : Extraction f D.N (fun i => i * B ^ i))
    (hs : Linear s) (ht : Linear t) (ha : Linear a) :
    PE (Range f) (fun d => t d = B ^ s d ∧ a d = s d * B ^ s d) :=
  .and (D.graph_pe I T hs ht) (D.graph_pe I A hs ha)

/-- For multiplication it already suffices to extract the index and the
weighted power. The perturbed range is then itself positively definable. -/
theorem multiplication_pe {B : ℕ} (hB : 2 ≤ B) (I : Extraction f D.N id)
    (A : Extraction f D.N (fun i => i * B ^ i))
    (hs : Linear s) (ht : Linear t) (ha : Linear a) :
    PE (Range f) (fun d => a d = s d * t d) :=
  multiplication_of_weighted hB (fun hi hj => D.graph_pe I A hi hj) hs ht ha

end Tail

/-- The arithmetic data needed to invoke the general reduction. -/
structure Recovery (B : ℕ) (f : ℕ → ℤ) where
  tail : Tail f
  index : Extraction f tail.N id
  weighted : Extraction f tail.N (fun i => i * B ^ i)

/-- A single tail-recovery hypothesis suffices for arbitrary integer sequences. -/
theorem multiplication_definable {B : ℕ} (hB : 2 ≤ B) (H : Recovery B f) :
    PE (Range f) (fun d : ((Unit × ℕ) × ℕ) × ℕ => d.2 = d.1.1.2 * d.1.2) :=
  H.tail.multiplication_pe hB H.index H.weighted
    Linear.last.shift.shift Linear.last.shift Linear.last

end FixedQuery.GeneralDrift
