import FixedQuery.Compiler
import FixedQuery.JumpCanonical

/-!
The response of the compiler may be any correct program. Its code
is a natural number. Each program up to an enumerated input contributes
at most one input, even if some of the programs are partial.
-/

namespace FixedQuery.One
open Nat.Partrec (Code)
open Encodable (encode)

/-- A rejection search which terminates returns a genuine rejected input. -/
theorem rejected {d : Code} {P : ℕ → Prop} (ok : Compiler.Decides d P) {b : ℕ}
    (h : b ∈ (Compiler.reject d).eval 0) : ¬ P b := by
  let p : ℕ →. Bool := fun n => (fun m => decide (m = 0)) <$> d.eval n
  have he : (Compiler.reject d).eval 0 = Nat.rfind p := by
    rw [Compiler.reject, Code.eval, Code.eval]
    simp [Code.eval, Nat.unpaired, p, pure, PFun.pure]
    have hb (n : ℕ) : (Part.some n >>= d.eval) = d.eval n :=
      Part.bind_some n (fun k => d.eval k)
    simp only [hb]
    exact Part.map_id' (fun _ => rfl) _
  rw [he] at h
  have ht := Nat.rfind_spec h
  rw [← ok.spec]
  simpa [p] using ht

/-- An existential bound. Computing this bound would defeat the argument. -/
theorem finite_outputs (n : ℕ) :
    ∃ a : ℕ, ∀ d : Code, encode d < n →
      ∀ b, b ∈ (Compiler.reject d).eval 0 → b ≤ a := by
  induction n with
  | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    let r := (Compiler.reject (Jump.decodeCode n)).eval 0
    by_cases hr : r.Dom
    · obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hr
      refine ⟨max a y, fun d hd b hb => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hd) with he|hl
      · have hd' : Jump.decodeCode n = d := by rw [← he, Jump.decodeCode_encode]
        change y ∈ (Compiler.reject (Jump.decodeCode n)).eval 0 at hy
        rw [hd'] at hy
        rw [Part.mem_unique hb hy]
        exact le_max_right _ _
      · exact (ha d hl b hb).trans (le_max_left _ _)
    · refine ⟨a, fun d hd b hb => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hd) with he|hl
      · have hd' : Jump.decodeCode n = d := by rw [← he, Jump.decodeCode_encode]
        apply False.elim
        apply hr
        unfold r
        rw [hd']
        exact hb.fst
      · exact ha d hl b hb

end FixedQuery.One
