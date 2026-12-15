import FixedQuery.DirectRaw

/-!
# An integer matrix with exactly one variable entry

Rows tagged false are equalities to zero. Rows tagged true are strict
inequalities against zero. All columns are recurrence variables. The only
coefficient depending on the input is in the first equality, where it is
exactly the given input.
-/

namespace FixedQuery.Direct
open Wiring Raw Numerical

variable {B n h l : ℕ} {I : Type}

/-- An integer linear form acting on a vector of natural numbers. -/
def dot (a : Fin n → ℤ) (x : Raw.Vec n) : ℤ := ∑ i, a i * (x i : ℤ)

private def weights (f : I → Fin n) : Raw.Term I → Fin n → ℤ
  | .var i => fun j => if f i = j then 1 else 0
  | .lit _ => fun _ => 0
  | .add t u => fun j => weights f t j + weights f u j

private theorem dot_add (a b : Fin n → ℤ) (x : Raw.Vec n) :
    dot (fun j => a j + b j) x = dot a x + dot b x := by
  simp only [dot, add_mul, Finset.sum_add_distrib]

private theorem dot_sub (a b : Fin n → ℤ) (x : Raw.Vec n) :
    dot (fun j => a j - b j) x = dot a x - dot b x := by
  simp only [dot, sub_mul, Finset.sum_sub_distrib]

private theorem dot_weights (f : I → Fin n) {t : Raw.Term I} (ht : Hom t) (x : Raw.Vec n) :
    dot (weights f t) x = (t.val (x ∘ f) : ℤ) := by
  induction ht with
  | var i => simp [weights, dot, ite_mul, Raw.Term.val]
  | zero => simp [weights, dot, Raw.Term.val]
  | add _ _ p q => rw [weights, dot_add, p, q, Raw.Term.val, Int.natCast_add]

private theorem weights_zero (f : I → Fin n) (i : Fin n) (hf : ∀ j, f j ≠ i)
    (t : Raw.Term I) : weights f t i = 0 := by
  induction t with
  | var j => exact if_neg (hf j)
  | lit _ => rfl
  | add _ _ p q => simp only [weights, p, q, add_zero]

private def Fixed (U : ℕ → Prop) (P : Raw.Vec n → Prop) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Fin n → ℤ) (strict : Fin m → Bool),
    ∀ x, (∀ j, U (x j)) → (P x ↔ ∀ i, if strict i then dot (A i) x < 0 else dot (A i) x = 0)

variable {U : ℕ → Prop} {P Q : Raw.Vec n → Prop}

private theorem Fixed.empty (e : ∀ x, (∀ j, U (x j)) → P x) : Fixed U P :=
  ⟨0, Fin.elim0, Fin.elim0, fun x hx => ⟨fun _ i => i.elim0, fun _ => e x hx⟩⟩

private theorem Fixed.single (a : Fin n → ℤ) (s : Bool)
    (he : ∀ x, P x ↔ if s then dot a x < 0 else dot a x = 0) : Fixed U P := by
  refine ⟨1,fun _ => a,fun _ => s,fun x _ => ?_⟩
  exact (he x).trans ⟨fun h _ => h, fun h => h 0⟩

private theorem Fixed.both (p : Fixed U P) (q : Fixed U Q) : Fixed U (fun x => P x ∧ Q x) := by
  obtain ⟨m,A,s,ha⟩ := p
  obtain ⟨k,C,t,hc⟩ := q
  refine ⟨m+k,Fin.append A C,Fin.append s t,fun x hx => ?_⟩
  simp only [ha x hx, hc x hx]
  constructor
  · rintro ⟨h₁,h₂⟩ i
    induction i using Fin.addCases with
    | left j => rw [Fin.append_left, Fin.append_left]; exact h₁ j
    | right j => rw [Fin.append_right, Fin.append_right]; exact h₂ j
  · intro rows
    constructor
    · exact fun i => by simpa only [Fin.append_left] using rows (i.castAdd k)
    · exact fun i => by simpa only [Fin.append_right] using rows (i.natAdd m)

private theorem Fixed.all {k : ℕ} {T : Fin k → Raw.Vec n → Prop} (ht : ∀ i, Fixed U (T i)) :
    Fixed U (fun x => ∀ i, T i x) := by
  induction k with
  | zero => exact Fixed.empty (fun _ _ i => i.elim0)
  | succ k ih =>
    have tail := ih (T := fun i => T i.succ) (fun i => ht i.succ)
    have eq : (fun x => ∀ i, T i x) = (fun x => T 0 x ∧ ∀ i : Fin k, T i.succ x) :=
      funext fun _ => propext Fin.forall_fin_succ
    rw [eq]
    exact (ht 0).both tail

private theorem fixed_positive {F : Raw.Form (Fin n)} (hf : Positive F) :
    Fixed U (fun x => F.holds U x) := by
  induction hf with
  | @eq a b ha hb =>
    apply Fixed.single (fun j => weights id a j - weights id b j) false
    intro x
    simp only [Raw.Form.holds, Bool.false_eq_true, if_false, dot_sub, dot_weights id ha,
      dot_weights id hb, Function.comp_id, sub_eq_zero, Int.natCast_inj]
  | @lt a b ha hb =>
    apply Fixed.single (fun j => weights id a j - weights id b j) true
    intro x
    simp only [Raw.Form.holds, if_true, dot_sub, dot_weights id ha, dot_weights id hb,
      Function.comp_id, sub_neg, Int.ofNat_lt, Nat.not_le]
  | mem i => exact Fixed.empty (fun _ hx => hx i)
  | both _ _ a b => exact a.both b
  | block _ ih => exact Fixed.all ih

private def vary (z : ℕ) (a : Fin n) (u v : Fin n → ℤ) : Fin n → ℤ :=
  fun j => (if a = j then (z : ℤ) else 0) + (u j - v j)

private theorem vary_eval (z : ℕ) (a : Fin n) {f : I → Fin n} {u v : Raw.Term I}
    (hu : Hom u) (hv : Hom v) (x : Raw.Vec n) :
    dot (vary z a (weights f u) (weights f v)) x = 0 ↔
      z * x a + u.val (x ∘ f) = v.val (x ∘ f) := by
  have d : dot (fun j => if a = j then (z : ℤ) else 0) x = ((z * x a : ℕ) : ℤ) := by
    simp [dot, ite_mul]
  unfold vary
  rw [dot_add, d, dot_sub, dot_weights f hu, dot_weights f hv]
  omega

/-- An explicit homogeneous integer matrix presentation. Its first row is
an equality, its pivot entry is z and every other entry is independent of z. -/
theorem Bare.matrix {form : ℕ → Raw.Form (Fin (width h l))} (p : Bare B form)
    (all : ∀ z x, (form z).holds (rangeB B) x → ∀ i, rangeB B (x i)) :
    ∃ (m : ℕ) (A : ℕ → Fin (m+1) → Fin (width h l) → ℤ) (strict : Fin (m+1) → Bool),
      strict 0 = false ∧ (∀ z, A z 0 pivotD = z) ∧
      (∀ z w i j, i ≠ 0 ∨ j ≠ pivotD → A z i j = A w i j) ∧
      ∀ z x, (form z).holds (rangeB B) x ↔ (∀ j, rangeB B (x j)) ∧
        ∀ i, if strict i then dot (A z i) x < 0 else dot (A z i) x = 0 := by
  obtain ⟨F,u,v,hf,hu,hv,_,he⟩ := p
  obtain ⟨m,C,s,hc⟩ := fixed_positive (U := rangeB B) hf
  let row := fun z => vary z pivotD (weights namedPin u) (weights namedPin v)
  refine ⟨m,fun z => Fin.cons (row z) C,Fin.cons false s,?_,?_,?_,?_⟩
  · exact Fin.cons_zero _ _
  · intro z
    simp [row, vary, weights_zero namedPin pivotD named_ne]
  · intro z w i j h
    cases i using Fin.cases with
    | zero =>
      have hj := h.resolve_left (not_not.mpr rfl)
      simp [row, vary, Ne.symm hj]
    | succ i => simp only [Fin.cons_succ]
  · intro z x
    simp only [Fin.forall_fin_succ (n := m), Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, if_false]
    rw [show dot (row z) x = 0 ↔ _ from vary_eval z pivotD (f := namedPin) hu hv x]
    constructor
    · intro h
      exact ⟨all z x h, ((he z x).mp h).2, (hc x (all z x h)).mp ((he z x).mp h).1⟩
    · rintro ⟨hx,hr,hs⟩
      exact (he z x).mpr ⟨(hc x hx).mpr hs,hr⟩

end FixedQuery.Direct
