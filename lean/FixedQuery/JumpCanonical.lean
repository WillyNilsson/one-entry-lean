import FixedQuery.Jump
import Mathlib.Computability.TuringDegree

/-! A concrete family with the exact compiler degree before any arithmetic
encoding. There is one section for every program. In each section the answer
at b says that the program halts on some input at least b. -/

namespace FixedQuery.Jump
open Nat.Partrec (Code)
open Computable
open Encodable (encode)
open scoped Classical

variable {O : Set (ℕ →. ℕ)}

def tailQuery (x b : ℕ) : Prop :=
  ∃ i, b ≤ i ∧ ((decodeCode x).eval i).Dom

private def domSystem (e : Code) : First.System ℕ where
  valid i := (e.eval i).Dom
  tag _ := true
  anchor i := i

private def domMark (e : Code) : Compiler.Marked e (domSystem e) where
  label i := i
  hit i := ⟨fun h => ⟨i, h, rfl⟩, by rintro ⟨j,h,rfl⟩; exact h⟩
  single _ _ _ _ h := h
  floor _ _ := Nat.le_refl _

theorem tail_ce (x b : ℕ) :
    tailQuery x b ↔ ∃ t, Runs.haltTest (decodeCode x,b) t = true := by
  constructor
  · rintro ⟨i, hi, hd⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hy
    refine ⟨Nat.pair i k, ?_⟩
    have hs : (Code.evaln k (decodeCode x) i).isSome :=
      Option.isSome_iff_exists.mpr ⟨y, hk⟩
    simp [Runs.haltTest, hi, hs]
  · rintro ⟨u, hu⟩
    simp only [Runs.haltTest, Bool.and_eq_true, decide_eq_true_iff] at hu
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hu.2
    exact ⟨_, hu.1, Part.dom_iff_mem.mpr ⟨y, Code.evaln_sound hy⟩⟩

/-- An unconditional sharpness example for the initial segment compiler.
No theorem about recurrences or single-fold representations is used. -/
theorem tail_degree : Compiles O tailQuery ↔ Nat.RecursiveIn O infOracle := by
  constructor
  · rintro ⟨compiler, hc, ok⟩
    have spec (e : Code) : Compiler.Decides (compiler (encode e)) (Compiler.Line (domSystem e)) := by
      refine ⟨(ok _).total, fun b => ?_⟩
      rw [(ok _).spec]
      apply not_congr
      simp only [tailQuery, decodeCode_encode, Compiler.Line, First.System.Eligible, domSystem]
      exact exists_congr fun _ => and_comm
    obtain ⟨_, hd, he⟩ := marked_of_inf encode Computable.encode domSystem domMark
      compiler spec hc decodeCode decodeCode_computable (fun x => Iff.rfl)
    exact normalize_inf hd he
  · intro ho
    have down : ∀ x i j, i ≤ j → tailQuery x j → tailQuery x i := by
      rintro x i j h ⟨t, h₁, h₂⟩
      exact ⟨t, h.trans h₁, h₂⟩
    have hc : Computable₂ (fun p : ℕ × ℕ => Runs.haltTest (decodeCode p.1, p.2)) :=
      Runs.haltTest_computable.comp
        ((decodeCode_computable.comp (fst.comp fst)).pair (snd.comp fst)) snd
    exact initial_segments down hc tail_ce ho

theorem tail_halting_impossible : ¬ Compiles {haltOracle} tailQuery :=
  fun h => beyond_halting (tail_degree.mp h)

/-- The halting oracle is reducible to the infinitude oracle. -/
theorem halting_below : Nat.RecursiveIn {infOracle} haltOracle := by
  let R (p : ℕ × ℕ) (s : ℕ) := decide (guessHalt p.1 s = 1)
  have hc : Computable₂ R :=
    Primrec.eq.decide.to_comp.comp
      (computable_guessHalt.comp (fst.comp fst) snd) (const 1)
  have he (x : ℕ) : (∀ i, ∃ t, R (x,i) t = true) ↔ halts x := by
    constructor
    · intro h
      obtain ⟨s, hs⟩ := h 0
      cases ht : Code.evaln s (machine x) x.unpair.2 with
      | none => simp [R, guessHalt, ht] at hs
      | some v => exact Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound ht⟩
    · intro h i
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp h
      obtain ⟨s, hs⟩ := Code.evaln_complete.mp hv
      rw [Option.mem_def] at hs
      exact ⟨s, by simp [R, guessHalt, hs]⟩
  exact recursiveIn_of_piTwo (P := halts) ⟨R, hc, he⟩

theorem strict_oracles :
    TuringReducible haltOracle infOracle ∧ ¬ TuringReducible infOracle haltOracle :=
  ⟨RecursiveIn.iff_nat.mpr halting_below, fun h => beyond_halting (RecursiveIn.iff_nat.mp h)⟩

end FixedQuery.Jump
