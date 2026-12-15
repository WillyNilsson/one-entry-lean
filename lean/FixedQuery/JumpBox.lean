import FixedQuery.Numerical

/-!
# Uniform computable bounds on finite boxes

All coordinates of a tuple share the same upper bound. The parameter is
kept throughout the recursion, so the resulting bound is uniform in both
the parameter and the side length.
-/

namespace FixedQuery.Jump

open Computable

/-- A computable running sum majorizes all preceding values, including the
value at the endpoint. -/
theorem nat_bound {X : Type} [Primcodable X] (f : X → ℕ → ℕ) (hf : Computable₂ f) :
    ∃ g : X → ℕ → ℕ, Computable₂ g ∧ ∀ x b v, v ≤ b → f x v ≤ g x b := by
  let g (x : X) (b : ℕ) := Nat.rec (motive := fun _ => ℕ)
    (f x 0) (fun i a => a + f x (i + 1)) b
  have hc : Computable₂ g := by
    let step (p : X × ℕ) (q : ℕ × ℕ) := q.2 + f p.1 (q.1 + 1)
    have hs : Computable₂ step := by
      apply Computable₂.mk
      exact Primrec.nat_add.to_comp.comp (snd.comp snd)
        (hf.comp (fst.comp fst) (succ.comp (fst.comp snd)))
    exact Computable₂.mk (Computable.nat_rec snd (hf.comp fst (const 0)) hs)
  refine ⟨g, hc, fun x b => ?_⟩
  induction b with
  | zero =>
    intro v hv
    rw [Nat.eq_zero_of_le_zero hv]
    exact le_rfl
  | succ b ih =>
    intro v hv
    change f x v ≤ g x b + f x (b + 1)
    rcases Nat.eq_or_lt_of_le hv with rfl | h
    · exact Nat.le_add_left _ _
    · exact (ih v (Nat.le_of_lt_succ h)).trans (Nat.le_add_right _ _)

private theorem cons_primrec (n : ℕ) :
    Primrec (fun p : ℕ × (Fin n → ℕ) => Fin.cons (α := fun _ => ℕ) p.1 p.2) := by
  let f (p : ℕ × (Fin n → ℕ)) := Fin.cons (α := fun _ => ℕ) p.1 p.2
  have hs : Primrec₂ (Function.swap f) := by
    apply Primrec.fin_curry₁.mpr
    intro i
    cases i using Fin.cases with
    | zero =>
      exact Primrec.fst.of_eq fun p => (Fin.cons_zero (α := fun _ => ℕ) p.1 p.2).symm
    | succ i =>
      have hc : Primrec (fun p : ℕ × (Fin n → ℕ) => p.2 i) :=
        Primrec.fin_app.comp Primrec.snd (Primrec.const i)
      exact hc.of_eq fun p => (Fin.cons_succ (α := fun _ => ℕ) p.1 p.2 i).symm
  exact Primrec.fin_curry.mpr hs.swap

/-- For any fixed finite arity, a computable function admits a computable
uniform majorant over all tuples with coordinates in the closed interval
from zero through b. -/
theorem box_bound (n : ℕ) {X : Type} [Primcodable X] (f : X → (Fin n → ℕ) → ℕ)
    (hf : Computable₂ f) :
    ∃ g : X → ℕ → ℕ, Computable₂ g ∧
      ∀ x b (v : Fin n → ℕ), (∀ i, v i ≤ b) → f x v ≤ g x b := by
  induction n generalizing X with
  | zero =>
    let empty : Fin 0 → ℕ := Fin.elim0
    refine ⟨fun x _ => f x empty, Computable₂.mk (hf.comp fst (const empty)), ?_⟩
    intro x b v _
    rw [Subsingleton.elim v empty]
  | succ n ih =>
    let withHead (p : X × ℕ) (u : Fin n → ℕ) :=
      f p.1 (Fin.cons (α := fun _ => ℕ) p.2 u)
    have hh : Computable₂ withHead := by
      apply Computable₂.mk
      have pairArgs : Computable (fun p : (X × ℕ) × (Fin n → ℕ) => (p.1.2, p.2)) :=
        (snd.comp fst).pair snd
      have combined := (cons_primrec n).to_comp.comp pairArgs
      exact hf.comp (fst.comp fst) combined
    obtain ⟨tailBound, ht, htail⟩ := ih withHead hh
    let overHead (p : X × ℕ) (a : ℕ) := tailBound (p.1, a) p.2
    have hc : Computable₂ overHead := by
      apply Computable₂.mk
      exact ht.comp ((fst.comp fst).pair snd) (snd.comp fst)
    obtain ⟨g, hg, hhead⟩ := nat_bound overHead hc
    refine ⟨fun x b => g (x, b) b, Computable₂.mk (hg.comp Computable.id snd), ?_⟩
    intro x b v hv
    have h := htail (x, v 0) b (Fin.tail v) (fun i => hv i.succ)
    simp only [withHead, Fin.cons_self_tail] at h
    exact h.trans (hhead (x, b) b (v 0) (hv 0))

end FixedQuery.Jump
