import FixedQuery.DirectSparse
import FixedQuery.DirectConverse

/-!
# Exact coefficient spectra

An arbitrary computably enumerable set of natural numbers is exactly the
set of values of one integer matrix entry for which there is a solution.
The whole vector of recurrence values is unique whenever it exists.
-/

namespace FixedQuery.Direct
open Wiring Raw Computable

variable {B : ℕ}

private theorem singleton_label {P : ℕ → Prop} (hp : REPred P) :
    REPred (fun a : Fin 2 → ℕ => P (a 0) ∧ a 1 = 0) := by
  have hc : Computable (fun a : Fin 2 → ℕ => decide (a 1 = 0)) :=
    Primrec.eq.decide.to_comp.comp (fin_app.comp Computable.id (const 1)) (const 0)
  have he : REPred (fun a : Fin 2 → ℕ => P (a 0)) :=
    Partrec.comp hp (fin_app.comp Computable.id (const 0))
  apply (Partrec.cond hc he Partrec.none).dom_re.of_eq
  intro a
  by_cases h : a 1 = 0 <;> simp [h,Part.assert]

/-- A fixed number of columns and the same pivot work at every base.
Rows and coefficients may depend on the base. Both uniqueness and the
ordinary existence equivalence are included, ruling out spurious solutions
at parameters outside the target set. -/
theorem uniform_spectrum :
    ∃ (n : ℕ) (a : Fin n), ∀ P : ℕ → Prop, REPred P → ∀ B : ℕ, 1 < B →
      ∃ (m : ℕ) (A : ℕ → Fin (m+1) → Fin n → ℤ) (s : Fin (m+1) → Bool),
        SingleEntry a A s ∧ (∀ z, P z ↔ ∃ x, Solves B A s z x) ∧
        ∀ z x y, Solves B A s z x → Solves B A s z y → x = y := by
  obtain ⟨h,l,hf⟩ := uniform
  refine ⟨width h l,pivotD,fun P hp B hB => ?_⟩
  let S : Set (Fin 2 → ℕ) := {a | P (a 0) ∧ a 1 = 0}
  obtain ⟨M⟩ := hf S (singleton_label hp) B hB
  obtain ⟨m,A,s,entry,eq⟩ := M.matrix
  have hit (z t : ℕ) : (P z ∧ t = 0) ↔
      ∃ x, (M.form z).holds (Numerical.rangeB B) x ∧ M.label x = t := M.hit z t
  have forced (z x) (hx : Solves B A s z x) : P z ∧ M.label x = 0 :=
    (hit z _).mpr ⟨x,(eq z x).mpr hx,rfl⟩
  refine ⟨m,A,s,entry,fun z => ⟨fun hz => ?_,fun ⟨x,hx⟩ => (forced z x hx).1⟩,
    fun z x y hx hy => M.single z x y ((eq z x).mpr hx) ((eq z y).mpr hy)
      ((forced z x hx).2.trans (forced z y hy).2.symm)⟩
  obtain ⟨x,hx,_⟩ := (hit z 0).mp ⟨hz,rfl⟩
  exact ⟨x,(eq z x).mp hx⟩

/-- The converse holds without a uniqueness assumption. -/
theorem spectrum (hB : 1 < B) (P : ℕ → Prop) :
    REPred P ↔ ∃ (n m : ℕ) (a : Fin n) (A : ℕ → Fin (m+1) → Fin n → ℤ)
      (s : Fin (m+1) → Bool), SingleEntry a A s ∧
      (∀ z, P z ↔ ∃ x, Solves B A s z x) ∧
      ∀ z x y, Solves B A s z x → Solves B A s z y → x = y := by
  constructor
  · intro hp
    obtain ⟨n,a,h⟩ := uniform_spectrum
    obtain ⟨m,A,s,ok⟩ := h P hp B hB
    exact ⟨n,m,a,A,s,ok⟩
  · rintro ⟨_,_,a,A,s,entry,he,_⟩
    exact (matrix_re hB a A s entry.2.1 entry.2.2).of_eq (fun z => (he z).symm)

/-- Binary relations have the same exact classification when all solutions
are read through one computable numerical label. -/
theorem labeled_spectrum (hB : 1 < B) (S : Set (Fin 2 → ℕ)) :
    REPred (fun p => p ∈ S) ↔
      ∃ (n m : ℕ) (a : Fin n) (A : ℕ → Fin (m+1) → Fin n → ℤ)
        (s : Fin (m+1) → Bool) (d : Vec n → ℕ), SingleEntry a A s ∧ Computable d ∧
        (∀ p : Fin 2 → ℕ, p ∈ S ↔ ∃ x, Solves B A s (p 0) x ∧ d x = p 1) ∧
        ∀ z x y, Solves B A s z x → Solves B A s z y → d x = d y → x = y := by
  constructor
  · intro hs
    obtain ⟨h,l,hf⟩ := universal S hs
    obtain ⟨M⟩ := hf B hB
    obtain ⟨m,A,s,entry,eq⟩ := M.matrix
    refine ⟨_,m,pivotD,A,s,M.label,entry,M.decode,fun p => ?_,fun z x y hx hy =>
      M.single z x y ((eq z x).mpr hx) ((eq z y).mpr hy)⟩
    have ep : pair (p 0) (p 1) = p := by
      funext i
      rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> rfl
    exact (show p ∈ S ↔ pair (p 0) (p 1) ∈ S by rw [ep]).trans
      ((M.hit _ _).trans (exists_congr (fun x => and_congr_left' (eq _ x))))
  · rintro ⟨_,_,a,A,s,d,entry,hd,he,_⟩
    exact (labeled_re hB a A s entry.2.1 entry.2.2 d hd).of_eq (fun p => (he p).symm)


/-- In a separate normalization each column occurs in at most three rows,
and every fixed coefficient is a signed unit or zero. This can increase
the number of coordinates, which is now allowed to depend on P and B. -/
theorem sparse_spectrum (hB : 1 < B) (P : ℕ → Prop) :
    REPred P ↔ ∃ (n m : ℕ) (a : Fin n) (A : ℕ → Fin (m+1) → Fin n → ℤ)
      (s : Fin (m+1) → Bool), SingleEntry a A s ∧ Sparse a A ∧
      (∀ z, P z ↔ ∃ x, Solves B A s z x) ∧
      ∀ z x y, Solves B A s z x → Solves B A s z y → x = y := by
  constructor
  · intro hp
    obtain ⟨_,_,_,_,_,entry,hit,one⟩ := (spectrum hB P).mp hp
    obtain ⟨n,m,a,A,s,π,_,single,small,_,_,lift⟩ := entry.sparsify
    refine ⟨n,m,a,A,s,single,small,fun z => (hit z).trans ?_,?_⟩
    · exact ⟨fun ⟨x,hx⟩ => ⟨_,(lift B z _).mpr ⟨x,rfl,hx⟩⟩,fun ⟨y,hy⟩ =>
        let ⟨x,_,hx⟩ := (lift B z y).mp hy
        ⟨x,hx⟩⟩
    · intro z u v hu hv
      obtain ⟨x,rfl,hx⟩ := (lift B z u).mp hu
      obtain ⟨y,rfl,hy⟩ := (lift B z v).mp hv
      exact congrArg (fun w => w ∘ π) (one z x y hx hy)
  · rintro ⟨n,m,a,A,s,entry,_,he,hu⟩
    exact (spectrum hB P).mpr ⟨n,m,a,A,s,entry,he,hu⟩

end FixedQuery.Direct
