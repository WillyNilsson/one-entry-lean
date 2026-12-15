import FixedQuery.Marker
import FixedQuery.Second
import FixedQuery.Tuple
import FixedQuery.OneMenu
import FixedQuery.Clock

/-!
# Consequences on the same pair of numerical formulas

The assertions below are simultaneous. The arities are chosen first, then
the base and the templates, then the numerical coefficient. In particular
the time bound never enters the construction of the two templates.
-/
namespace FixedQuery

open Numerical Raw Nat.Partrec
open scoped Classical

/-- An oracle collection decides every domain relative to ordinary halting. -/
def ComputesSecond (O : Set (ℕ →. ℕ)) :=
  ∀ g : ℕ →. ℕ, Nat.RecursiveIn {Jump.haltOracle} g →
    Nat.RecursiveIn O (fun x => Part.some (if (g x).Dom then 0 else 1))

/-- The properties of the family used for the compiler and size results. -/
structure Classified {B n m : ℕ} (M : Realization B n m) : Prop where
  left : Wiring.OneRow B (M.data 0).a (fun z => (M.data z).left)
  right : Wiring.OneRow B (M.data 0).d (fun z => (M.data z).right)
  fixed : ∀ z, (M.data z).a = (M.data 0).a ∧ (M.data z).d = (M.data 0).d
  covers : Slots.Covers M
  window : Jump.IndexWindow M
  both : ∀ z b, (∃! q : Bool × (Bool → Fields n m), M.win z q.1 b q.2) ∧
    (M.yes z b ↔ ∀ w, ∃ x y, ¬ (matrix (M.data z) false).holds (rangeB B) (env b w x y))
  solvers : ∀ z, (∃ c, Compiler.Decides c (M.yes z)) ∧ (∃ d, Tuple.Prints M z d)
  cutoff : ∀ O, Jump.Compiles O (fun z => Compiler.Line (M.F z)) ↔ ComputesSecond O
  decision : ∀ O, Jump.Compiles O M.yes ↔ ComputesSecond O
  printing : ∀ O, Tuple.Compiles O M ↔ ComputesSecond O
  asymmetry : One.OneCall M.yes ∧ ¬ One.FiniteMenu M.yes ∧ ¬ One.BoundedAnswers M.yes
  strict : ¬ Jump.Compiles {Jump.haltOracle} M.yes
  high : ∀ c : Code, (∀ k, ∃ y : Vec m,
    (M.data (Interface.Representation.specialize B c)).right.holds (rangeB B) y ∧
      ∀ i, ∃ t ≥ k, y i = t * B ^ t) ↔ Runs.InfDomain c

theorem classification :
    ∃ n m, ∀ B : ℕ, 1 < B → ∃ M : Realization B n m, Classified M := by
  obtain ⟨n,hn⟩ := Wiring.tags false
  obtain ⟨m,hm⟩ := Wiring.tags true
  refine ⟨n,m,fun B hB => ?_⟩
  obtain ⟨L,hl⟩ := hn B hB
  obtain ⟨R,hr⟩ := hm B hB
  let M := Tag.realize hB L R
  have hw := Tag.window hB L R
  have hc := Tag.covers hB L R
  have inf : Nat.RecursiveIn {Jump.infOracle} Jump.infOracle :=
    .oracle _ (Set.mem_singleton _)
  obtain ⟨d,_,hd⟩ := (Jump.geometric_degree M hw _).mpr inf
  obtain ⟨t,_,ht⟩ := (Tuple.degree M hw _).mpr inf
  exact ⟨M,hl,hr,fun _ => ⟨rfl,rfl⟩,hc,hw,M.every_coefficient,
    fun z => ⟨⟨d z,hd z⟩,⟨t z,ht z⟩⟩,
    fun _ => (Jump.line_degree M).trans Jump.second_jump,
    fun O => (Jump.geometric_degree M hw O).trans Jump.second_jump,
    fun O => (Tuple.degree M hw O).trans Jump.second_jump,
    One.asymmetric_witness M,(Jump.halting_insufficient M).2,Slots.high_iff M hc⟩

open First

/-- Each selected query has an ordinary decision program and a program for
printing the witnesses. The diagonal statement uses the supplied transition
numbering and counts its transitions on canonical inputs. -/
theorem arbitrary_cost {σ : Type} [Primcodable σ] (D : Clock.Numbering σ) :
    ∃ n m, ∀ B : ℕ, 1 < B → ∃ M : Realization B n m, Classified M ∧
      ∀ f : ℕ → ℕ, Computable f → ∃ z, (∃ p : Code, z = Interface.coefficient B p) ∧
        (∀ j b w, M.win z j b w →
          f (bits b) < ((w true).l (M.data z).a).size ∨
          f (bits b) < ((w true).r (M.data z).d).size) ∧
        (∀ k c N, ∃ b ≥ N, N ≤ bits b ∧
          ¬D.CorrectWithin k b (c * (1 + f (bits b))) (M.yes z)) ∧
        ∀ k, ¬D.EventuallyDecides k (M.yes z) f := by
  obtain ⟨n,m,h⟩ := classification
  refine ⟨n,m,fun B hB => ?_⟩
  obtain ⟨M,hM⟩ := h B hB
  refine ⟨M,hM,fun _ hf => ?_⟩
  obtain ⟨z,p,_,size,late,cost⟩ := D.hard_coefficient M hf
  exact ⟨z,p,size,late,cost⟩

end FixedQuery
