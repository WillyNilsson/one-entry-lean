import FixedQuery.Synthesis
import FixedQuery.Tag
import OAI.NumberTheory.SingleFold.Main

/-!
# From computable enumeration to a fixed finite network

The single-fold polynomial representation is supplied by the Lean proof
of OpenAI family 242. All assignments here include the polynomial witness
and every intermediate value of the guarded-square construction.
-/

namespace FixedQuery.Synthesis

open FixedQuery.Wiring

/-- All positive input arities are allowed, and the designated input wires are distinct. -/
theorem networks {n : ℕ} (hn : 1 ≤ n) (S : Set (Fin n → ℕ)) (hS : REPred (fun a => a ∈ S)) :
    ∃ (h l : ℕ) (ports : Fin n → Fin h) (g : Fin l → Atom (Fin h)),
      Function.Injective ports ∧ ∀ a, ∃ u, ∀ v : Fin h → ℕ,
        (v ∘ ports = a ∧ ∀ i, (g i).Holds v) ↔ a ∈ S ∧ v = u := by
  obtain ⟨_, _, p, hp⟩ := OAI.SingleFold.main n hn S hS
  exact (single_fold (S := S) p hp).fin

/-- Two-input form, with separate program and label ports. -/
theorem network (S : Set (Fin 2 → ℕ)) (hS : REPred (fun a => a ∈ S)) :
    ∃ (h l : ℕ) (e t : Fin h) (g : Fin l → Atom (Fin h)), ∀ (a : Fin 2 → ℕ),
      (a ∈ S ↔ ∃ v : Fin h → ℕ, v e = a 0 ∧ v t = a 1 ∧ ∀ i, (g i).Holds v) ∧
      ∀ v v' : Fin h → ℕ,
        (v e = a 0 ∧ v t = a 1 ∧ ∀ i, (g i).Holds v) →
        (v' e = a 0 ∧ v' t = a 1 ∧ ∀ i, (g i).Holds v') → v = v' := by
  obtain ⟨_, _, p, hp⟩ := OAI.SingleFold.main 2 (by decide) S hS
  exact synthesize p hp

/-- The same network handles every program and every label of the fixed tag. -/
theorem emitted (j : Bool) :
    ∃ (h l : ℕ) (e t : Fin h) (g : Fin l → Atom (Fin h)), ∀ (a : Fin 2 → ℕ),
      (a ∈ Tag.emittedSet j ↔ ∃ v : Fin h → ℕ, v e = a 0 ∧ v t = a 1 ∧ ∀ i, (g i).Holds v) ∧
      ∀ v v' : Fin h → ℕ,
        (v e = a 0 ∧ v t = a 1 ∧ ∀ i, (g i).Holds v) →
        (v' e = a 0 ∧ v' t = a 1 ∧ ∀ i, (g i).Holds v') → v = v' :=
  network (Tag.emittedSet j) (Tag.emittedSet_re j)

end FixedQuery.Synthesis
