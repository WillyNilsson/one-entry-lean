import FixedQuery.Compiler

/-!
# Racing a halting input against a rejection

After receiving an ordinary program d, the search uses its code as the
lower bound on halting inputs of e. At stage u we test one input-budget
pair for e and run the rejection search for d with budget u. Each test
is total. The postprocessor is partial on arbitrary pairs of codes.
-/

namespace FixedQuery.One

open Nat.Partrec (Code)
open Encodable (encode)
open Computable

private def above (p : Code × Code) (u : ℕ) : Bool :=
  Runs.haltTest (p.1, encode p.2) u

private def rejected (p : Code × Code) (u : ℕ) : Bool :=
  (Code.evaln u (Compiler.reject p.2) 0).isSome

private theorem above_iff (e d : Code) :
    (∃ u, above (e, d) u = true) ↔ ∃ i : ℕ, encode d ≤ i ∧ (e.eval i).Dom := by
  constructor
  · rintro ⟨u, hu⟩
    simp only [above, Runs.haltTest, Bool.and_eq_true, decide_eq_true_iff] at hu
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hu.2
    exact ⟨_, hu.1, Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound hx⟩⟩
  · rintro ⟨i, hi, hd⟩
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
    have hs : (Code.evaln k e i).isSome := Option.isSome_iff_exists.mpr ⟨x, hk⟩
    exact ⟨Nat.pair i k, by simp [above, Runs.haltTest, hi, hs]⟩

private theorem rejected_iff (e d : Code) :
    (∃ u, rejected (e, d) u = true) ↔ ((Compiler.reject d).eval 0).Dom := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hu
    exact Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound hx⟩
  · intro hd
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨u, hu⟩ := Code.evaln_complete.mp hx
    exact ⟨u, Option.isSome_iff_exists.mpr ⟨x, hu⟩⟩

private def trial (p : Code × Code) (u : ℕ) : Option ℕ :=
  cond (above p u) (some 0) (cond (rejected p u) (some 1) none)

private theorem trial_computable : Computable₂ trial := by
  have ha : Computable₂ above :=
    Runs.haltTest_computable.comp ((fst.comp fst).pair (Computable.encode.comp (snd.comp fst))) snd
  have hr : Computable₂ rejected :=
    Primrec.option_isSome.to_comp.comp
      (Code.primrec_evaln.to_comp.comp
        ((snd.pair (Compiler.primitive_reject.to_comp.comp (snd.comp fst))).pair (const 0)))
  exact Computable.cond ha (const (some 0)) (Computable.cond hr (const (some 1)) (const none))

/-- The same ordinary partial recursive function works for all pairs
whose two halting conditions are complementary. It returns zero exactly
when the original program halts at or above the code of the second. -/
theorem race_exists :
    ∃ f : Code × Code →. ℕ, Partrec f ∧ ∀ e d : Code,
      ((∃ i : ℕ, encode d ≤ i ∧ (e.eval i).Dom) ↔ ¬ ((Compiler.reject d).eval 0).Dom) →
      (f (e, d)).Dom ∧ (0 ∈ f (e, d) ↔ ∃ i : ℕ, encode d ≤ i ∧ (e.eval i).Dom) := by
  refine ⟨fun p => Nat.rfindOpt (trial p), Partrec.rfindOpt trial_computable, ?_⟩
  intro e d h
  rw [← above_iff e d, ← rejected_iff e d] at h
  rw [← above_iff e d]
  by_cases ha : ∃ u, above (e, d) u = true
  · have noRej (u : ℕ) : rejected (e, d) u = false :=
      Bool.eq_false_iff.mpr fun hu => h.mp ha ⟨u, hu⟩
    obtain ⟨u, hu⟩ := ha
    have hd : (Nat.rfindOpt (trial (e, d))).Dom :=
      Nat.rfindOpt_dom.mpr ⟨u, 0, by simp [trial, hu]⟩
    refine ⟨hd, fun _ => ⟨u, hu⟩, fun _ => ?_⟩
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨v, hv⟩ := Nat.rfindOpt_spec hx
    cases hv' : above (e, d) v <;> simp [trial, hv', noRej] at hv
    subst x
    exact hx
  · have noHit (u : ℕ) : above (e, d) u = false :=
      Bool.eq_false_iff.mpr fun hu => ha ⟨u, hu⟩
    obtain ⟨u, hu⟩ := not_not.mp (mt h.mpr ha)
    refine ⟨Nat.rfindOpt_dom.mpr ⟨u, 1, by simp [trial, noHit, hu]⟩, ?_⟩
    constructor
    · intro hz
      obtain ⟨v, hv⟩ := Nat.rfindOpt_spec hz
      cases hv' : rejected (e, d) v <;> simp [trial, noHit, hv'] at hv
    · exact fun h' => (ha h').elim

end FixedQuery.One
