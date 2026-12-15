import FixedQuery.Single

/-!
# One network size for all enumerable binary relations

A universal relation takes a program number and two arguments. Build a
single-fold network once for this ternary relation. To select a binary
relation, fix just the program port with one constant gate. Every other
gate, the two argument ports and the number of wires remain unchanged.
-/

namespace FixedQuery.Synthesis

open FixedQuery.Wiring
open Nat.Partrec (Code)

private def serial {α : Type} [Primcodable α] (x : α) : ℕ := Encodable.encode x

private theorem program {α : Type} [Primcodable α] (S : Set α)
    (hS : REPred (fun x => x ∈ S)) :
    ∃ p : Code, ∀ x, (p.eval (serial x)).Dom ↔ x ∈ S := by
  unfold REPred Partrec at hS
  obtain ⟨p,hp⟩ := Code.exists_code.mp hS
  refine ⟨p,fun x => ?_⟩
  rw [hp]
  simp [serial,Part.assert]

private def args (u : Fin 3 → ℕ) (i : Fin 2) := u i.succ

private def triples : Set (Fin 3 → ℕ) :=
  {u | ((Denumerable.ofNat Code (u 0)).eval (serial (args u))).Dom}

private theorem triples_re : REPred (fun u => u ∈ triples) := by
  have ha : Primrec args := Primrec.fin_curry.mpr
    (Primrec.fin_app.comp Primrec.fst
      ((Primrec.dom_finite (fun i : Fin 2 => i.succ)).comp Primrec.snd))
  have hp : Computable (fun u : Fin 3 → ℕ => Denumerable.ofNat Code (u 0)) :=
    (Primrec.ofNat Code).to_comp.comp (Computable.fin_app.comp Computable.id (Computable.const 0))
  exact (Code.eval_part.comp hp (Computable.encode.comp ha.to_comp)).dom_re

private def prependCode (k : ℕ) (a : Fin 2 → ℕ) : Fin 3 → ℕ :=
  Fin.cons (α := fun _ => ℕ) k a

private theorem section_iff (S : Set (Fin 2 → ℕ)) (hS : REPred (fun a => a ∈ S)) :
    ∃ k, ∀ a : Fin 2 → ℕ, prependCode k a ∈ triples ↔ a ∈ S := by
  obtain ⟨p,hp⟩ := program S hS
  refine ⟨Encodable.encode p,fun a => ?_⟩
  have h : args (prependCode (Encodable.encode p) a) = a := by
    funext i
    simp [args,prependCode]
  change ((Denumerable.ofNat Code (Encodable.encode p)).eval
    (serial (args (prependCode (Encodable.encode p) a)))).Dom ↔ _
  rw [h,Denumerable.ofNat_encode,hp]

variable {h l : ℕ}

/-- Only the constant on the program port depends on the relation. -/
def stamp (p : Fin h) (g : Fin l → Atom (Fin h)) (k : ℕ) : Fin (l+1) → Atom (Fin h) :=
  Fin.cons (α := fun _ => Atom (Fin h)) (.const p k) g

def Represents (e t : Fin h) (g : Fin l → Atom (Fin h)) (S : Set (Fin 2 → ℕ)) : Prop :=
  ∀ (a : Fin 2 → ℕ),
      (a ∈ S ↔ ∃ v : Fin h → ℕ, v e = a 0 ∧ v t = a 1 ∧ ∀ i, (g i).Holds v) ∧
      ∀ v v' : Fin h → ℕ,
        (v e = a 0 ∧ v t = a 1 ∧ ∀ i, (g i).Holds v) →
        (v' e = a 0 ∧ v' t = a 1 ∧ ∀ i, (g i).Holds v') → v = v'

private theorem stamp_iff (r : Fin 3 → Fin h) (g : Fin l → Atom (Fin h))
    (k : ℕ) (a : Fin 2 → ℕ) (v : Fin h → ℕ) :
    (v (r 1) = a 0 ∧ v (r 2) = a 1 ∧ ∀ i, (stamp (r 0) g k i).Holds v) ↔
      v ∘ r = prependCode k a ∧ ∀ i, (g i).Holds v := by
  simp only [stamp,Fin.forall_fin_succ (n := l),Fin.cons_zero,Fin.cons_succ,Atom.Holds]
  constructor
  · rintro ⟨he,ht,hp,hg⟩
    refine ⟨funext (fun i => ?_),hg⟩
    induction i using Fin.cases with
    | zero => exact hp
    | succ i =>
      rw [prependCode,Fin.cons_succ]
      induction i using Fin.cases with
      | zero => exact he
      | succ i =>
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact ht
  · rintro ⟨eq,hg⟩
    exact ⟨congrFun eq 1,congrFun eq 2,congrFun eq 0,hg⟩

theorem uniform_core :
    ∃ (h l : ℕ) (r : Fin 3 → Fin h) (g : Fin l → Atom (Fin h)), Function.Injective r ∧
      ∀ S : Set (Fin 2 → ℕ), REPred (fun a => a ∈ S) →
        ∃ k, Represents (r 1) (r 2) (stamp (r 0) g k) S := by
  obtain ⟨h,l,r,g,hr,hg⟩ := networks (by decide : 1 ≤ 3) triples triples_re
  refine ⟨h,l,r,g,hr,fun S hS => ?_⟩
  obtain ⟨k,hk⟩ := section_iff S hS
  refine ⟨k,fun a => ?_⟩
  obtain ⟨u,hu⟩ := hg (prependCode k a)
  have he (v : Fin h → ℕ) := (stamp_iff r g k a v).trans
    ((hu v).trans (and_congr_left' (hk a)))
  exact ⟨⟨fun ha => ⟨u,(he u).mpr ⟨ha,rfl⟩⟩,fun ⟨v,hv⟩ => ((he v).mp hv).1⟩,
    fun v w hv hw => ((he v).mp hv).2.trans ((he w).mp hw).2.symm⟩

theorem uniform :
    ∃ (h l : ℕ) (e t : Fin h), ∀ S : Set (Fin 2 → ℕ), REPred (fun a => a ∈ S) →
      ∃ g : Fin l → Atom (Fin h), ∀ (a : Fin 2 → ℕ),
        (a ∈ S ↔ ∃ v : Fin h → ℕ, v e = a 0 ∧ v t = a 1 ∧ ∀ i, (g i).Holds v) ∧
        ∀ v v' : Fin h → ℕ,
          (v e = a 0 ∧ v t = a 1 ∧ ∀ i, (g i).Holds v) →
          (v' e = a 0 ∧ v' t = a 1 ∧ ∀ i, (g i).Holds v') → v = v' := by
  obtain ⟨h,l,r,g,_,hs⟩ := uniform_core
  refine ⟨h,l+1,r 1,r 2,fun S hS => ?_⟩
  obtain ⟨k,hk⟩ := hs S hS
  exact ⟨stamp (r 0) g k,hk⟩

end FixedQuery.Synthesis
