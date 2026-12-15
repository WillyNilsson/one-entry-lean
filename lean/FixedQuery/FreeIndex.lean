import FixedQuery.FixedDecider
import FixedQuery.EvalRows

/-!
# Free index parameters

A free index is observed through sequence values or unary predicates.
Make those observations additional ordinary inputs. Every newly bound
index remains an index, even beneath arbitrarily many quantifiers.
-/

namespace FixedQuery.Front

open Eliminate

variable {X A U I J K : Type} {B : ℕ} {g : U → ℕ → Prop}
  {u : X → A → ℕ} {v : X → I → ℕ}

private abbrev Inputs (A U I : Type) := A ⊕ I ⊕ (U × I)

private noncomputable def supply (B : ℕ) (g : U → ℕ → Prop) (u : X → A → ℕ)
    (v : X → I → ℕ) (x : X) : Inputs A U I → ℕ := by
  classical
  exact Sum.elim (u x) (Sum.elim (fun i => (v x i) * B ^ (v x i))
    (fun p => (decide (g p.1 (v x p.2))).toNat))

private theorem supplied [Primcodable X] (hg : ∀ a, ComputablePred (g a))
    (hu : ∀ a, Computable (fun x => u x a))
    (hv : ∀ i, Computable (fun x => v x i)) (j : Inputs A U I) :
    Computable (fun x => supply B g u v x j) := by
  classical
  rcases j with a | i | ⟨a,i⟩
  · exact hu a
  · exact (Wiring.term_primrec B).to_comp.comp (hv i)
  · exact (Primrec.dom_finite Bool.toNat).to_comp.comp ((hg a).decide.comp (hv i))

private def extend (r : J → I ⊕ K) : Option J → I ⊕ Option K
  | none => .inr none
  | some j => Sum.map id some (r j)

private def moveTerm (U : Type) (r : J → I ⊕ K) :
    Term Unit A J → Term Unit (Inputs A U I) K
  | .lit z => .lit z
  | .var a => .var (.inl a)
  | .seq s i => Sum.elim (fun t => .var (.inr (.inl t))) (Term.seq s) (r i)
  | .add t w => .add (moveTerm U r t) (moveTerm U r w)
  | .scale z t => .scale z (moveTerm U r t)

private def moveForm {J K : Type} (r : J → I ⊕ K) :
    Form Unit U A J → Query Unit U (Inputs A U I) K
  | .pos t => .pos (moveTerm U r t)
  | .dvd d hd t => .dvd d hd (moveTerm U r t)
  | .test s i =>
    Sum.elim (fun t => .pos (.add (.var (.inr (.inr (s,t)))) (.lit (-1))))
      (Query.test s) (r i)
  | .neg p => .neg (moveForm r p)
  | .conj p q => .conj (moveForm r p) (moveForm r q)
  | .ex p => .ex (moveForm (extend r) p)

variable (B : ℕ) (g : U → ℕ → Prop) (u : X → A → ℕ) (v : X → I → ℕ) (x : X)

private theorem move_eval (ν : K → ℕ) (r : J → I ⊕ K) (t : Term Unit A J) :
    (moveTerm U r t).eval (seq B) (fun a => (supply B g u v x a : ℤ)) ν =
    t.eval (seq B) (fun a => (u x a : ℤ)) (Sum.elim (v x) ν ∘ r) := by
  induction t with
  | lit | var => rfl
  | seq s i =>
    simp only [moveTerm,Term.eval,Function.comp_apply]
    cases r i <;> rfl
  | add t w ih ih' => simp only [moveTerm,Term.eval,ih,ih']
  | scale z t ih => simp only [moveTerm,Term.eval,ih]

private theorem move_sat (ν : K → ℕ) (r : J → I ⊕ K) (p : Form Unit U A J) :
    (moveForm r p).sat (seq B) g (fun a => (supply B g u v x a : ℤ)) ν ↔
    p.sat (seq B) g (fun a => (u x a : ℤ)) (Sum.elim (v x) ν ∘ r) := by
  induction p generalizing K with
  | pos | dvd => simp only [moveForm,Query.sat,Form.sat,move_eval]
  | test s j =>
    simp only [moveForm,Form.sat,Function.comp_apply]
    cases r j with
    | inl i =>
      by_cases h : g s (v x i) <;> simp [Query.sat,Term.eval,supply,h]
    | inr i => rfl
  | neg p ih => exact not_congr (ih _ _)
  | conj p q ih ih' => exact and_congr (ih _ _) (ih' _ _)
  | ex p ih =>
    rw [moveForm,Query.sat,Form.sat]
    apply exists_congr
    intro k
    rw [ih]
    have eq : Sum.elim (v x) (push k ν) ∘ extend r =
        push k (Sum.elim (v x) ν ∘ r) := by
      funext i
      cases i with
      | none => rfl
      | some j =>
        simp only [Function.comp_apply,extend,push]
        cases r j <;> rfl
    rw [eq]

end FixedQuery.Front

namespace FixedQuery.Front

open Eliminate

variable {X A U I : Type} [Primcodable X] {B : ℕ} {g : U → ℕ → Prop}
  {u : X → A → ℕ} {v : X → I → ℕ}

/-- The fixed-query theorem with arbitrary computable assignments to
both sorts. The sequence graph and unary predicates can be observed
on externally supplied indices as well as on bound indices. -/
theorem fixed_open (b : X) (hB : 2 ≤ B) (hg : ∀ a, ComputablePred (g a))
    (hu : ∀ a, Computable (fun x => u x a))
    (hv : ∀ i, Computable (fun x => v x i)) (p : Query Unit U A I) :
    ComputablePred (fun x => p.sat (seq B) g (fun a => (u x a : ℤ)) (v x)) := by
  apply (fixed_query b hB hg (supplied (B := B) hg hu hv)
    (moveForm (K := Empty) Sum.inl p.compile)).of_eq
  intro x
  exact (move_sat B g u v x Empty.elim Sum.inl p.compile).trans
    (p.sat_compile (seq B) g (fun a => (u x a : ℤ)) (v x))

end FixedQuery.Front
