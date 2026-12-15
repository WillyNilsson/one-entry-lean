import FixedQuery.Second
import FixedQuery.One

/-!
# One compiler request for a halting problem relative to ordinary halting

The request map and the postprocessor use no oracle. The postprocessor
works on every correct reply, with zero signalling convergence.
-/

namespace FixedQuery.One
open Nat.Partrec (Code)
open Computable Jump

theorem OneCall.relative {P : ℕ → ℕ → Prop} (h : OneCall P) {g : ℕ →. ℕ}
    (hg : Nat.RecursiveIn {haltOracle} g) :
    ∃ q : ℕ → ℕ, Computable q ∧ ∃ f : ℕ × Code →. ℕ, Partrec f ∧
      ∀ x d, Compiler.Decides d (P (q x)) →
        (f (x,d)).Dom ∧ (0 ∈ f (x,d) ↔ (g x).Dom) := by
  obtain ⟨R,hr,he⟩ := relative_domain_piTwo hg
  obtain ⟨q,hq,f,hf,ok⟩ := h.transfer hr
  let flip := fun y : ℕ => (decide (y = 0)).toNat
  have hc : Computable flip :=
    (Primrec.dom_finite Bool.toNat).to_comp.comp
      (Primrec.eq.decide.to_comp.comp Computable.id (const 0))
  refine ⟨q,hq,fun p => (f p).map flip, hf.map (hc.comp snd), fun x d hd => ?_⟩
  obtain ⟨ht,hs⟩ := ok x d hd
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp ht
  rw [he x, Part.eq_some_iff.mpr hv, Part.mem_some_iff] at hs
  dsimp only
  rw [Part.eq_some_iff.mpr hv, Part.map_some]
  refine ⟨trivial, ?_⟩
  by_cases hv' : v = 0
  · have no := hs.mp hv'.symm
    simp [flip,hv',no]
  · have yes : (g x).Dom := by
      by_contra div
      exact hv' (hs.mpr div).symm
    simp [flip,hv',yes]

end FixedQuery.One
