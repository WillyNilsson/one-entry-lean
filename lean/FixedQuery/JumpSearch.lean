import FixedQuery.Jump

/-!
# From a line decider to the first eligible key

The ordinary program evaluates the line decider once. A rejection makes
the search stop at zero. Otherwise the search stops at the least key at
or above twice the threshold. In either case it returns the parity bit.
-/

namespace FixedQuery.Jump

open Nat.Partrec (Code)
open Computable

/-- The state consists of the coefficient, the threshold and the output
of the line decider. -/
private def keyTest (hit : ℕ → ℕ → Bool) (p : ℕ × ℕ × ℕ) (k : ℕ) : Bool :=
  decide (p.2.2 = 0) || (decide (2 * p.2.1 ≤ k) && hit p.1 k)

private theorem keyTest_computable {hit : ℕ → ℕ → Bool} (hc : Computable₂ hit) :
    Computable₂ (keyTest hit) := by
  apply Computable₂.mk
  exact Primrec.or.to_comp.comp
    (Primrec.eq.decide.to_comp.comp (snd.comp (snd.comp fst)) (const 0))
    (Primrec.and.to_comp.comp
      (Primrec.nat_le.decide.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (const 2) (fst.comp (snd.comp fst))) snd)
      (hc.comp (fst.comp fst) snd))

private def keySearch (hit : ℕ → ℕ → Bool) (p : ℕ × ℕ × ℕ) : Part ℕ :=
  (Nat.rfind (fun k => Part.some (keyTest hit p k))).map fun k => k % 2

private theorem keySearch_partrec {hit : ℕ → ℕ → Bool} (hc : Computable₂ hit) :
    Partrec (keySearch hit) := by
  have ht : Partrec₂ (fun p k => Part.some (keyTest hit p k)) :=
    (keyTest_computable hc).partrec
  exact (Partrec.rfind ht).map (Primrec.nat_mod.to_comp.comp snd (const 2))

private theorem keySearch_eq {hit : ℕ → ℕ → Bool} {p : ℕ × ℕ × ℕ} {k : ℕ}
    (here : keyTest hit p k = true) (prior : ∀ t < k, keyTest hit p t = false) :
    keySearch hit p = Part.some (k % 2) := by
  apply Part.eq_some_iff.mpr
  apply (Part.mem_map_iff _).mpr
  refine ⟨k, Nat.mem_rfind.mpr ⟨?_, ?_⟩, rfl⟩
  · simp [here]
  · intro t ht
    simp [prior t ht]

/-- A single computable specialization produces ordinary programs for all
coefficient and line-code pairs. Its correctness needs only the indicated
outcome on the current input. -/
theorem key_factory (hit : ℕ → ℕ → Bool) (hc : Computable₂ hit) :
    ∃ make : ℕ × Code → Code, Computable make ∧ ∀ (x : ℕ) (d : Code) (b k : ℕ),
      (0 ∈ d.eval b ∧ k = 0 ∨
        (∃ i, i ∈ d.eval b ∧ i ≠ 0) ∧ 2 * b ≤ k ∧ hit x k = true ∧
          (∀ t, 2 * b ≤ t → hit x t = true → k ≤ t)) →
      (make (x, d)).eval b = Part.some (k % 2) := by
  let solve (p : ℕ × Code) (b : ℕ) :=
    (p.2.eval b).bind fun i => keySearch hit (p.1, b, i)
  have he : Partrec fun v : (ℕ × Code) × ℕ => v.1.2.eval v.2 :=
    Code.eval_part.comp (snd.comp fst) snd
  have hs : Partrec₂ solve :=
    he.bind ((keySearch_partrec hc).comp
      ((fst.comp (fst.comp fst)).pair ((snd.comp fst).pair snd)))
  obtain ⟨make, hm, run⟩ := Runs.specialize_program hs
  refine ⟨make, hm, fun x d b k h => ?_⟩
  rw [run]
  change ((d.eval b).bind fun i => keySearch hit (x, b, i)) = _
  rcases h with ⟨h₀, rfl⟩ | ⟨⟨i, hi, hne⟩, hb, hk, hmin⟩
  · rw [Part.eq_some_iff.mpr h₀, Part.bind_some]
    exact keySearch_eq (by simp [keyTest]) (fun t ht => (Nat.not_lt_zero t ht).elim)
  · rw [Part.eq_some_iff.mpr hi, Part.bind_some]
    refine keySearch_eq (by simp [keyTest, hb, hk]) (fun t ht => ?_)
    by_cases hbt : 2 * b ≤ t
    · have hmiss : hit x t ≠ true := fun hhit => ht.not_ge (hmin t hbt hhit)
      simp [keyTest, hne, hmiss]
    · simp [keyTest, hne, hbt]

end FixedQuery.Jump
