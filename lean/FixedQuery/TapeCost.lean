import FixedQuery.Classification
import FixedQuery.Tape

/-!
# An unconditional time lower bound for the classified family

Choose the arities first and then, for each base, a single pair of
templates. Only the coefficient depends on the computable bound. The
machine quantifier ranges over finite multitape descriptions in Tape.
-/

namespace FixedQuery.Tape

open First Numerical Raw Nat.Partrec

/-- Each answer has a unique leading tuple precisely when that answer
is correct. The uniqueness premise covers the entire tuple and the tag. -/
theorem answer_iff {B n m : ℕ} {R : Realization B n m} (h : Classified R)
    (z b : ℕ) (j : Bool) :
    (∃! w, R.win z j b w) ↔ (R.yes z b ↔ j = true) := by
  obtain ⟨q, hq, hu⟩ := (h.both z b).1
  have yes : R.yes z b ↔ q.1 = true := by
    constructor
    · rintro ⟨w, hw⟩
      exact (congrArg Prod.fst (hu (true,w) hw)).symm
    · intro hj
      exact ⟨q.2, hj ▸ hq⟩
  rw [yes]
  constructor
  · rintro ⟨w, hw, _⟩
    have hj : j = q.1 := congrArg Prod.fst (hu (j,w) hw)
    rw [hj]
  · intro hj
    have e : j = q.1 := by cases j <;> cases hq' : q.1 <;> simp_all
    subst j
    exact ⟨q.2, hq, fun w hw => congrArg Prod.snd (hu (q.1,w) hw)⟩

/-- The selected query has a decision program and a witness printer. Both
answers have unique leading tuples on their own inputs, necessarily large
at every input. For every finite multitape machine and time multiplier,
failure occurs at arbitrarily large input lengths. -/
theorem arbitrary_cost :
    ∃ n m, ∀ B : ℕ, 1 < B → ∃ R : Realization B n m, Classified R ∧
      ∀ f : ℕ → ℕ, Computable f → ∃ z, (∃ p : Code, z = Interface.coefficient B p) ∧
        ((∃ c, Compiler.Decides c (R.yes z)) ∧ ∃ d, Tuple.Prints R z d) ∧
        (∀ b, ∃! q : Bool × (Bool → Fields n m), R.win z q.1 b q.2) ∧
        (∀ b j, (∃! w, R.win z j b w) ↔ (R.yes z b ↔ j = true)) ∧
        (∀ j b w, R.win z j b w →
          f (bits b) < ((w true).l (R.data z).a).size ∨
          f (bits b) < ((w true).r (R.data z).d).size) ∧
        (∀ M c N, ∃ b ≥ N, N ≤ bits b ∧
          ¬CorrectWithin M b (c * (1 + f (bits b))) (R.yes z)) ∧
        ∀ M, ¬EventuallyDecides M (R.yes z) f := by
  obtain ⟨n,m,h⟩ := classification
  refine ⟨n,m,fun B hB => ?_⟩
  obtain ⟨R,hR⟩ := h B hB
  refine ⟨R,hR,fun _ hf => ?_⟩
  obtain ⟨z,p,unique,size,late,cost⟩ := hard_coefficient R hf
  exact ⟨z,p,hR.solvers z,unique,answer_iff hR z,size,late,cost⟩

end FixedQuery.Tape
