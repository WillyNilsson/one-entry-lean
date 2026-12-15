import FixedQuery.Numerical

/-!
# Coordinates of actual tagged tuples

A raw event contains exactly one active vector. The numerical interface
identifies its anchor unconditionally. The presentation also carries a
separate list of raw values. The explicit hypothesis `Covers` relates
this list to the active vector on valid events only. No relation between
the two representations is assumed for invalid events.
-/

namespace FixedQuery.Slots

open Nat.Partrec (Code)
open Interface (Specialization coefficient)
open Interface.Representation (key standard specialize)
open Raw (Vec Event)
open Numerical (rangeB)

variable {B n m : ℕ}

/-- Enumerate exactly the active coordinates, retaining order and repeats. -/
def values : Event n m → List ℕ
  | .inl x => List.ofFn x
  | .inr y => List.ofFn y

theorem mem_left (x : Vec n) (v : ℕ) :
    v ∈ values (m := m) (.inl x) ↔ ∃ i : Fin n, x i = v := by
  simp [values, List.mem_ofFn]

theorem mem_right (y : Vec m) (v : ℕ) :
    v ∈ values (n := n) (.inr y) ↔ ∃ i : Fin m, y i = v := by
  simp [values, List.mem_ofFn]

theorem all_left (x : Vec n) (P : ℕ → Prop) :
    (∀ v ∈ values (m := m) (.inl x), P v) ↔ ∀ i : Fin n, P (x i) := by
  constructor
  · exact fun h i => h _ ((mem_left x _).mpr ⟨i,rfl⟩)
  · intro h v hv
    obtain ⟨i,rfl⟩ := (mem_left x v).mp hv
    exact h i

theorem all_right (y : Vec m) (P : ℕ → Prop) :
    (∀ v ∈ values (n := n) (.inr y), P v) ↔ ∀ i : Fin m, P (y i) := by
  constructor
  · exact fun h i => h _ ((mem_right y _).mpr ⟨i,rfl⟩)
  · intro h v hv
    obtain ⟨i,rfl⟩ := (mem_right y v).mp hv
    exact h i

variable (M : Numerical.Realization B n m)

/-- The anchor is an actual active coordinate, even without `Covers`. -/
theorem anchor_mem (z : ℕ) (x : Event n m) : (M.F z).anchor x ∈ values x := by
  rw [M.link z]
  cases x with
  | inl x => exact (mem_left x _).mpr ⟨(M.data z).a,rfl⟩
  | inr y => exact (mem_right y _).mpr ⟨(M.data z).d,rfl⟩

/-- Only membership is needed for lower bounds on every coordinate. -/
def Covers : Prop :=
  ∀ z x, (M.F z).valid x → ∀ v, v ∈ M.raw x ↔ v ∈ values x

theorem covers_of_eq (h : M.raw = values) : Covers M := by
  intro z x _ v
  rw [h]

theorem left_valid (z : ℕ) (x : Vec n) :
    (M.F z).valid (.inl x) ↔ (M.data z).left.holds (rangeB B) x := by
  rw [M.link z]
  rfl

theorem right_valid (z : ℕ) (y : Vec m) :
    (M.F z).valid (.inr y) ↔ (M.data z).right.holds (rangeB B) y := by
  rw [M.link z]
  rfl

/-- Only the true tag can occur after positive specialization. -/
theorem no_left_key (S : Specialization) (c : Code) (x : Vec n) :
    ¬ (M.data (key B S c)).left.holds (rangeB B) x := by
  intro hx
  have ht := M.positive S c (.inl x) ((left_valid M _ _).mpr hx)
  rw [M.link] at ht
  exact Bool.noConfusion (show false = true from ht)

theorem no_left (c : Code) (x : Vec n) :
    ¬ (M.data (specialize B c)).left.holds (rangeB B) x :=
  no_left_key M standard c x

variable {M}

/-- The list and the active values have the same universal tests. -/
theorem Covers.all_iff (h : Covers M) {z : ℕ} {x : Event n m}
    (hx : (M.F z).valid x) (P : ℕ → Prop) :
    (∀ v ∈ M.raw x, P v) ↔ ∀ v ∈ values x, P v :=
  ⟨fun a v hv => a v ((h z x hx v).mpr hv),
   fun a v hv => a v ((h z x hx v).mp hv)⟩

theorem Covers.restricted (h : Covers M) {z : ℕ} {x : Event n m}
    (hx : (M.F z).valid x) : ∀ v ∈ values x, rangeB B v := by
  refine (h.all_iff hx (rangeB B)).mp ?_
  obtain ⟨p,rfl⟩ := M.supported z x hx
  rw [← M.at_power] at hx
  exact M.restricted p x hx

theorem Covers.left_restricted (h : Covers M) {z : ℕ} {x : Vec n}
    (hx : (M.data z).left.holds (rangeB B) x) :
    ∀ i : Fin n, ∃ t : ℕ, x i = t * B ^ t :=
  (all_left (m := m) x (rangeB B)).mp (h.restricted ((left_valid M _ _).mpr hx))

theorem Covers.right_restricted (h : Covers M) {z : ℕ} {y : Vec m}
    (hy : (M.data z).right.holds (rangeB B) y) :
    ∀ i : Fin m, ∃ t : ℕ, y i = t * B ^ t :=
  (all_right (n := n) y (rangeB B)).mp (h.restricted ((right_valid M _ _).mpr hy))

/-- The same label cutoff works for every coordinate and either active side. -/
theorem Covers.growth (h : Covers M) (p : Code) (k : ℕ) :
    ∃ t, ∀ x, (M.system p).valid x → t ≤ M.label p x →
      ∀ v ∈ values x, ∃ j ≥ k, v = j * B ^ j := by
  obtain ⟨t, ht⟩ := M.growth p k
  refine ⟨t, fun x hx hl => ?_⟩
  have hv : (M.F (coefficient B p)).valid x := M.at_power p ▸ hx
  exact (h.all_iff hv _).mp (ht x hx hl)

theorem Covers.coordinate_growth (h : Covers M) (p : Code) (k : ℕ) :
    let D := M.data (coefficient B p)
    ∃ t, (∀ x, D.left.holds (rangeB B) x → t ≤ M.label p (.inl x) →
      ∀ i : Fin n, ∃ j ≥ k, x i = j * B ^ j) ∧
      (∀ y, D.right.holds (rangeB B) y → t ≤ M.label p (.inr y) →
      ∀ i : Fin m, ∃ j ≥ k, y i = j * B ^ j) := by
  obtain ⟨t, ht⟩ := h.growth p k
  rw [M.at_power] at ht
  exact ⟨t, fun x hx hl =>
    (all_left x _).mp (ht (.inl x) ((left_valid M _ _).mpr hx) hl),
    fun y hy hl => (all_right y _).mp (ht (.inr y) ((right_valid M _ _).mpr hy) hl)⟩

variable (M)

/-- At each positive specialization, the test on the presentation list
is equivalent at every cutoff to a test on the actual right-hand system. -/
theorem right_cut_iff (h : Covers M) (S : Specialization) (c : Code) (k : ℕ) :
    (∃ x, (M.F (key B S c)).valid x ∧ ∀ v ∈ M.raw x, ∃ t ≥ k, v = t * B ^ t) ↔
    ∃ y : Vec m, (M.data (key B S c)).right.holds (rangeB B) y ∧
      ∀ i : Fin m, ∃ t ≥ k, y i = t * B ^ t := by
  constructor
  · rintro ⟨x, hx, hg⟩
    cases x with
    | inl x => exact (no_left_key M S c x ((left_valid M _ _).mp hx)).elim
    | inr y => exact ⟨y, (right_valid M _ _).mp hx,
        (all_right y _).mp ((h.all_iff hx _).mp hg)⟩
  · rintro ⟨y, hy, hg⟩
    have hv := (right_valid M _ _).mpr hy
    exact ⟨.inr y, hv, (h.all_iff hv _).mpr ((all_right y _).mpr hg)⟩

theorem high_key_iff (h : Covers M) (S : Specialization) (c : Code) :
    (∀ k, ∃ y : Vec m, (M.data (key B S c)).right.holds (rangeB B) y ∧
      ∀ i : Fin m, ∃ t ≥ k, y i = t * B ^ t) ↔ Runs.InfDomain c :=
  (forall_congr' (fun k => (right_cut_iff M h S c k).symm)).trans (M.high_iff S c)

/-- Infinitude requires only the actual true-tag formula. Every active
coordinate in one and the same tuple must clear the requested index. -/
theorem high_iff (h : Covers M) (c : Code) :
    (∀ k, ∃ y : Vec m, (M.data (specialize B c)).right.holds (rangeB B) y ∧
      ∀ i : Fin m, ∃ t ≥ k, y i = t * B ^ t) ↔ Runs.InfDomain c :=
  high_key_iff M h standard c

/-! ## All coefficients, including empty and finite families -/

/-- A finite initial segment of the labels gives a bounded set of anchors.
The bound may depend on the program, and no effectivity is asserted. -/
private theorem short_bound (p : Code) (t : ℕ) :
    ∃ b, ∀ x, (M.system p).valid x → M.label p x < t → (M.system p).anchor x ≤ b := by
  induction t with
  | zero => exact ⟨0, fun _ _ ht => (Nat.not_lt_zero _ ht).elim⟩
  | succ t ih =>
    have one (j : Bool) : ∃ b, ∀ x, (M.system p).valid x →
        (M.system p).tag x = j → M.label p x = t → (M.system p).anchor x ≤ b := by
      by_cases existsRow : ∃ y, (M.system p).valid y ∧
          (M.system p).tag y = j ∧ M.label p y = t
      · obtain ⟨y,hy,hj,ht⟩ := existsRow
        refine ⟨(M.system p).anchor y, fun x hx hxj hxt => ?_⟩
        rw [M.label_unique p x y hx hy (hxj.trans hj.symm) (hxt.trans ht.symm)]
      · exact ⟨0, fun x hx hj ht => (existsRow ⟨x,hx,hj,ht⟩).elim⟩
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := one false
    obtain ⟨d, hd⟩ := one true
    refine ⟨max a (max b d), fun x hx ht => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with he|hl
    · cases hj : (M.system p).tag x with
      | false => exact (hb x hx hj he).trans ((le_max_left _ _).trans (le_max_right _ _))
      | true => exact (hd x hx hj he).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (ha x hx hl).trans (le_max_left _ _)

/-- Within each fixed family, sufficiently large anchors force every active
coordinate to have large index. This holds for either tag and any coefficient. -/
theorem growth_from_anchor (h : Covers M) (z k : ℕ) :
    ∃ b, ∀ x, (M.F z).valid x → b ≤ (M.F z).anchor x →
      ∀ v ∈ values x, ∃ t ≥ k, v = t * B ^ t := by
  by_cases hs : ∃ p, z = coefficient B p
  · obtain ⟨p,rfl⟩ := hs
    rw [← M.at_power]
    obtain ⟨t, ht⟩ := h.growth p k
    obtain ⟨b, hb⟩ := short_bound M p t
    refine ⟨b+1, fun x hx hi => ht x hx ?_⟩
    exact Nat.le_of_not_gt (fun hl => (Nat.not_le_of_lt hi) (hb x hx hl))
  · exact ⟨0, fun x hx => (hs (M.supported z x hx)).elim⟩

/-- The forward implication needs only the actual anchor coordinate. -/
theorem anchor_of_high (z k : ℕ) (x : Event n m)
    (hg : ∀ v ∈ values x, ∃ t ≥ k, v = t * B ^ t) :
    k ≤ (M.F z).anchor x := by
  obtain ⟨t, ht, he⟩ := hg _ (anchor_mem M z x)
  rw [he]
  have hb : 0 < B := Nat.lt_of_lt_of_le (by decide) M.base
  exact ht.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb))

/-- The minimum over all active indices is unbounded exactly when
the line accepts every threshold. Neither side quantifies over `M.raw`. -/
theorem all_coordinates_iff (h : Covers M) (z : ℕ) :
    (∀ k, ∃ x : Event n m, (M.F z).valid x ∧
      ∀ v ∈ values x, ∃ t ≥ k, v = t * B ^ t) ↔
    ∀ b, Compiler.Line (M.F z) b := by
  constructor
  · intro rows b
    obtain ⟨x,hx,hg⟩ := rows b
    exact ⟨x, hx, anchor_of_high M z b x hg⟩
  · intro line k
    obtain ⟨b,hb⟩ := growth_from_anchor M h z k
    obtain ⟨x,hx,hi⟩ := line b
    exact ⟨x, hx, hb x hx hi⟩


/-- For the specialized true tag, unboundedness of the anchor itself
does not require any coverage hypothesis. -/
theorem right_anchor_iff (c : Code) :
    (∀ b, ∃ y : Vec m, (M.data (specialize B c)).right.holds (rangeB B) y ∧
      b ≤ y (M.data (specialize B c)).d) ↔ Runs.InfDomain c := by
  refine Iff.trans ?_ (Compiler.all_iff (M.marked standard c))
  apply forall_congr'
  intro b
  constructor
  · rintro ⟨y,hy,hb⟩
    refine ⟨.inr y, (right_valid M _ _).mpr hy, ?_⟩
    rw [M.link]
    exact hb
  · rintro ⟨x,hx,hb⟩
    cases x with
    | inl x => exact (no_left M c x ((left_valid M _ _).mp hx)).elim
    | inr y =>
      rw [M.link] at hb
      exact ⟨y,(right_valid M _ _).mp hx,hb⟩

end FixedQuery.Slots
