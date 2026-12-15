import FixedQuery.PolynomialDrift

/-!
# Positive existential syntax and the polynomial range theorem

A context `Γ` stores the values of the free variables. Its empty case is
`Unit`, and `Γ × ℕ` extends the context by one variable. Variables are
positions in that context. The syntax stores neither the interpretation of
the unary predicate nor any functions on inputs.

The two representation theorems identify the inductive judgments
`Drift.Linear` and `Drift.PE` with the denotations of finite syntax trees.
The final theorem quantifies over the formula before the input triple.
-/

namespace FixedQuery.DriftSyntax

open Drift GeneralDrift

/-- A variable names the most recent coordinate or an older coordinate. -/
inductive Var : Type → Type 1 where
  | last {Γ : Type} : Var (Γ × ℕ)
  | old {Γ : Type} : Var Γ → Var (Γ × ℕ)

def Var.get : {Γ : Type} → Var Γ → Γ → ℕ
  | _, .last, d => d.2
  | _, .old i, d => i.get d.1

/-- Additive terms have no variable products and no exponentials. -/
inductive Term (Γ : Type) : Type 1 where
  | var : Var Γ → Term Γ
  | zero : Term Γ
  | one : Term Γ
  | add : Term Γ → Term Γ → Term Γ

variable {Γ : Type} {R : ℕ → Prop}

def Term.eval : Term Γ → Γ → ℕ
  | .var i, d => i.get d
  | .zero, _ => 0
  | .one, _ => 1
  | .add s t, d => s.eval d + t.eval d

def Term.weaken : Term Γ → Term (Γ × ℕ)
  | .var i => .var (.old i)
  | .zero => .zero
  | .one => .one
  | .add s t => .add s.weaken t.weaken

theorem Term.eval_weaken (s : Term Γ) (d : Γ × ℕ) :
    s.weaken.eval d = s.eval d.1 := by
  induction s with
  | var | zero | one => rfl
  | add s t hs ht => exact congrArg₂ (· + ·) hs ht

/-- Finite formulas with one unary predicate symbol. The body of an
existential formula has one extra variable in scope. -/
inductive Formula : Type → Type 1 where
  | eq {Γ : Type} : Term Γ → Term Γ → Formula Γ
  | lt {Γ : Type} : Term Γ → Term Γ → Formula Γ
  | mem {Γ : Type} : Term Γ → Formula Γ
  | and {Γ : Type} : Formula Γ → Formula Γ → Formula Γ
  | or {Γ : Type} : Formula Γ → Formula Γ → Formula Γ
  | ex {Γ : Type} : Formula (Γ × ℕ) → Formula Γ

/-- A model supplies just the interpretation of the extra predicate. -/
def Formula.holds : {Γ : Type} → Formula Γ → (ℕ → Prop) → Γ → Prop
  | _, .eq s t, _, d => s.eval d = t.eval d
  | _, .lt s t, _, d => s.eval d < t.eval d
  | _, .mem s, R, d => R (s.eval d)
  | _, .and φ ψ, R, d => φ.holds R d ∧ ψ.holds R d
  | _, .or φ ψ, R, d => φ.holds R d ∨ ψ.holds R d
  | _, .ex φ, R, d => ∃ n, φ.holds R (d, n)

theorem Var.linear (i : Var Γ) : Linear i.get := by
  induction i with
  | last => exact .last
  | old _ ih => exact ih.shift

theorem Term.linear (s : Term Γ) : Linear s.eval := by
  induction s with
  | var i => exact i.linear
  | zero => exact .zero
  | one => exact .one
  | add _ _ hs ht => exact hs.add ht

/-- Every derivation of an additive term has a finite syntactic representative. -/
theorem linear_iff {t : Γ → ℕ} : Linear t ↔ ∃ s : Term Γ, s.eval = t := by
  constructor
  · intro ht
    induction ht with
    | zero => exact ⟨.zero, rfl⟩
    | one => exact ⟨.one, rfl⟩
    | last => exact ⟨.var .last, rfl⟩
    | add _ _ ih₁ ih₂ =>
      obtain ⟨s, rfl⟩ := ih₁
      obtain ⟨t, rfl⟩ := ih₂
      exact ⟨.add s t, rfl⟩
    | shift _ ih =>
      obtain ⟨s, rfl⟩ := ih
      exact ⟨s.weaken, funext s.eval_weaken⟩
  · rintro ⟨s, rfl⟩
    exact s.linear

theorem Formula.pe (φ : Formula Γ) (R : ℕ → Prop) : PE R (φ.holds R) := by
  induction φ with
  | eq s t => exact .eq s.linear t.linear
  | lt s t => exact .lt s.linear t.linear
  | mem s => exact .mem s.linear
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | ex φ ih => exact PE.ex (P := fun d n => φ.holds R (d, n)) ih

/-- The semantic formation rules characterize exactly the finite formulas. -/
theorem pe_iff {P : Γ → Prop} : PE R P ↔ ∃ φ : Formula Γ, φ.holds R = P := by
  constructor
  · intro hp
    induction hp with
    | eq hs ht =>
      obtain ⟨s, rfl⟩ := linear_iff.mp hs
      obtain ⟨t, rfl⟩ := linear_iff.mp ht
      exact ⟨.eq s t, rfl⟩
    | lt hs ht =>
      obtain ⟨s, rfl⟩ := linear_iff.mp hs
      obtain ⟨t, rfl⟩ := linear_iff.mp ht
      exact ⟨.lt s t, rfl⟩
    | mem hs =>
      obtain ⟨s, rfl⟩ := linear_iff.mp hs
      exact ⟨.mem s, rfl⟩
    | and _ _ ih₁ ih₂ =>
      obtain ⟨φ, rfl⟩ := ih₁
      obtain ⟨ψ, rfl⟩ := ih₂
      exact ⟨.and φ ψ, rfl⟩
    | or _ _ ih₁ ih₂ =>
      obtain ⟨φ, rfl⟩ := ih₁
      obtain ⟨ψ, rfl⟩ := ih₂
      exact ⟨.or φ ψ, rfl⟩
    | ex _ ih =>
      obtain ⟨φ, hφ⟩ := ih
      refine ⟨.ex φ, ?_⟩
      funext d
      apply propext
      exact exists_congr fun n => Iff.of_eq (congrFun hφ (d, n))
  · rintro ⟨φ, rfl⟩
    exact φ.pe R

/-- An empty context extended by three independent natural variables. -/
abbrev Three := ((Unit × ℕ) × ℕ) × ℕ

/-- The explicit construction for the range of `n * B^n + n`. -/
theorem concrete_multiplication {B : ℕ} (hB : 2 ≤ B) :
    ∃ φ : Formula Three, ∀ x y z : ℕ,
      φ.holds (InRange B) ((((), x), y), z) ↔ z = x * y := by
  obtain ⟨φ, hφ⟩ := pe_iff.mp (Drift.multiplication_definable hB)
  exact ⟨φ, fun x y z => Iff.of_eq (congrFun hφ ((((), x), y), z))⟩

/-- Theorem 1.3. A single positive existential formula defines multiplication
on all natural inputs using the nonnegative range of the given sequence. -/
theorem polynomial_multiplication {B : ℕ} (hB : 2 ≤ B) (P Q : Polynomial ℚ)
    (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree) (hl : 0 < P.leadingCoeff)
    (hInt : ∀ n : ℕ, ∃ z : ℤ, (z : ℚ) = P.eval (n : ℚ) * (B : ℚ) ^ n + Q.eval (n : ℚ)) :
    ∃ φ : Formula Three, ∀ x y z : ℕ,
      φ.holds (PolynomialRange B P Q) ((((), x), y), z) ↔ z = x * y := by
  obtain ⟨φ, hφ⟩ := pe_iff.mp (polynomial_multiplication_definable hB P Q hp hq hl hInt)
  exact ⟨φ, fun x y z => Iff.of_eq (congrFun hφ ((((), x), y), z))⟩

end FixedQuery.DriftSyntax
