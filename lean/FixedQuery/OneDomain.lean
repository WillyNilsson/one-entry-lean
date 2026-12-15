import FixedQuery.Compiler

/-!
# A uniform program for the extra domain

One witness gives a halting input i for e and the code of a program d
whose number is at most i. The two evaluation budgets are independent.
A successful test requires the rejection search to return the prescribed
value b. Nothing is assumed about totality of d.
-/

namespace FixedQuery.One

open Nat.Partrec (Code)
open Computable

def Extra (e : Code) (b : ℕ) : Prop :=
  ∃ i : ℕ, (e.eval i).Dom ∧
    ∃ d : Code, Encodable.encode d ≤ i ∧ b ∈ (Compiler.reject d).eval 0

private abbrev Certificate := ℕ × Code × ℕ × ℕ

private def test (p : Code × ℕ) (n : ℕ) : Bool :=
  let w := Denumerable.ofNat Certificate n
  decide (Encodable.encode w.2.1 ≤ w.1) &&
    (Code.evaln w.2.2.1 p.1 w.1).isSome &&
    decide (Code.evaln w.2.2.2 (Compiler.reject w.2.1) 0 = some p.2)

private theorem test_computable : Computable₂ test := by
  apply Computable₂.mk
  have w : Computable fun t : (Code × ℕ) × ℕ => Denumerable.ofNat Certificate t.2 :=
    (Primrec.ofNat Certificate).to_comp.comp snd
  have i := fst.comp w
  have d := fst.comp (snd.comp w)
  have k := fst.comp (snd.comp (snd.comp w))
  have j := snd.comp (snd.comp (snd.comp w))
  have bound := Primrec.nat_le.decide.to_comp.comp (Computable.encode.comp d) i
  have first := Code.primrec_evaln.to_comp.comp ((k.pair (fst.comp fst)).pair i)
  have second := Code.primrec_evaln.to_comp.comp
    ((j.pair (Compiler.primitive_reject.to_comp.comp d)).pair (const 0))
  exact (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp bound (Primrec.option_isSome.to_comp.comp first))
    (Primrec.eq.decide.to_comp.comp second (option_some.comp (snd.comp fst)))).of_eq
      fun _ => rfl

private theorem test_iff (e : Code) (b : ℕ) :
    (∃ n, test (e, b) n = true) ↔ Extra e b := by
  constructor
  · rintro ⟨n, hn⟩
    simp only [test, Bool.and_eq_true, decide_eq_true_iff] at hn
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hn.1.2
    exact ⟨_, Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound hx⟩,
      _, hn.1.1, Code.evaln_sound hn.2⟩
  · rintro ⟨i, hi, d, hd, hb⟩
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hi
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
    obtain ⟨j, hj⟩ := Code.evaln_complete.mp hb
    refine ⟨Encodable.encode (i, d, k, j), ?_⟩
    simp only [test, Denumerable.ofNat_encode, Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨⟨hd, Option.isSome_iff_exists.mpr ⟨x, hk⟩⟩, hj⟩

/-- Produce a program with exactly the specified halting domain,
uniformly from the original code. -/
theorem build : ∃ g : Code → Code, Computable g ∧
    ∀ e b, ((g e).eval b).Dom ↔ Extra e b := by
  have h : Partrec₂ fun e b => Runs.witness test (e, b) :=
    Runs.witness_partrec test_computable
  obtain ⟨g, hg, he⟩ := Runs.specialize_program h
  refine ⟨g, hg, fun e b => ?_⟩
  rw [he e b, Runs.witness_dom, test_iff]

end FixedQuery.One
