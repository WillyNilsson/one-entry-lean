import FixedQuery.DirectMarker

/-! The precise simultaneous conclusion of Theorem 2 of the one-entry article. -/
namespace FixedQuery.Direct
open Raw Wiring

theorem article_fibers :
    ∃ (n : ℕ) (a : Fin n), ∀ S : Set (Fin 2 → ℕ), REPred (fun x => x ∈ S) →
      ∀ B : ℕ, 1 < B →
      ∃ (m : ℕ) (A : ℕ → Fin (m+1) → Fin n → ℤ) (s : Fin (m+1) → Bool)
        (d : Vec n → ℕ) (f : ℕ → ℕ →. Vec n), SingleEntry a A s ∧
        Computable d ∧ Partrec₂ f ∧ (∀ z t, (f z t).Dom ↔ pair z t ∈ S) ∧
        (∀ z t x, x ∈ f z t ↔ Solves B A s z x ∧ d x = t) ∧
        ∀ z x, Solves B A s z x → ∀ i, ∃ k ≥ d x, x i = k * B ^ k := by
  obtain ⟨h,l,all⟩ := uniform
  refine ⟨width h l,pivotD,fun S hS B hB => ?_⟩
  obtain ⟨M⟩ := all S hS B hB
  obtain ⟨m,A,s,entry,eq⟩ := M.matrix
  obtain ⟨f,p,g,d⟩ := M.inverse
  refine ⟨m,A,s,M.label,f,entry,M.decode,p,d,fun z t x =>
    (g z t x).trans (and_congr_left' (eq z x)),?_⟩
  intro z x hx i
  obtain ⟨_,_,bounds⟩ := M.bounds z x ((eq z x).mpr hx)
  obtain ⟨k,lo,_,e⟩ := bounds i
  exact ⟨k,lo,e⟩

#print axioms article_fibers

end FixedQuery.Direct
