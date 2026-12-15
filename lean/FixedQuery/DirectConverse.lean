import FixedQuery.DirectMatrix
import FixedQuery.EvalRows

/-!
# Converse for the coefficient spectrum

For a fixed matrix, only the marked entry needs to be read from the
parameter. Each integer expression is evaluated as a difference of two
primitive recursive natural numbers. The proof permits a strict test even
on the marked row and does not use any uniqueness or growth hypothesis.
-/

namespace FixedQuery.Direct

open Raw (Vec)
open Numerical (rangeB)
open Wiring (coord_primrec range_primrec block_primrec)

variable {X : Type} [Primcodable X] {n m B : ℕ}

private def Signed (f : X → ℤ) : Prop :=
  ∃ p q : X → ℕ, Primrec p ∧ Primrec q ∧ ∀ x, f x = (p x : ℤ) - (q x : ℤ)

private theorem Signed.const (z : ℤ) : Signed (fun _ : X => z) :=
  ⟨_,_, Primrec.const z.toNat, Primrec.const (-z).toNat, fun _ => by dsimp only; omega⟩

private theorem Signed.add {f g : X → ℤ} (hf : Signed f) (hg : Signed g) :
    Signed (fun x => f x + g x) := by
  obtain ⟨p,q,hp,hq,he⟩ := hf
  obtain ⟨r,s,hr,hs,hh⟩ := hg
  refine ⟨_,_,Primrec.nat_add.comp hp hr,Primrec.nat_add.comp hq hs,fun x => ?_⟩
  dsimp only
  rw [he x,hh x]
  omega

private theorem Signed.mul_nat {f : X → ℤ} {g : X → ℕ} (hf : Signed f) (hg : Primrec g) :
    Signed (fun x => f x * (g x : ℤ)) := by
  obtain ⟨p,q,hp,hq,he⟩ := hf
  refine ⟨_,_,Primrec.nat_mul.comp hp hg,Primrec.nat_mul.comp hq hg,fun x => ?_⟩
  dsimp only
  rw [he x,sub_mul,Int.natCast_mul,Int.natCast_mul]

private theorem Signed.sum {g : Fin n → X → ℤ} (hg : ∀ i, Signed (g i)) :
    Signed (fun x => ∑ i, g i x) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    exact .const 0
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    exact (hg 0).add (ih (g := fun i => g i.succ) (fun i => hg _))

private theorem Signed.compare {f : X → ℤ} (hf : Signed f) (s : Bool) :
    PrimrecPred (fun x => if s then f x < 0 else f x = 0) := by
  obtain ⟨p,q,hp,hq,he⟩ := hf
  cases s
  · exact (Primrec.eq.comp hp hq).of_eq (fun x => by simp [he x,sub_eq_zero])
  · exact (Primrec.nat_lt.comp hp hq).of_eq (fun x => by simp [he x,sub_neg])

/-- The arithmetic tests are primitive recursive jointly in the designated
coefficient and the candidate vector. The dimensions are fixed. -/
theorem matrix_primrec (hB : 1 < B) (a : Fin n)
    (A : ℕ → Fin (m+1) → Fin n → ℤ) (strict : Fin (m+1) → Bool)
    (pivot : ∀ z, A z 0 a = z)
    (fixed : ∀ z w i j, i ≠ 0 ∨ j ≠ a → A z i j = A w i j) :
    PrimrecRel (fun z (x : Vec n) => (∀ j, rangeB B (x j)) ∧
      ∀ i, if strict i then dot (A z i) x < 0 else dot (A z i) x = 0) := by
  have coeff (i : Fin (m+1)) (j : Fin n) : Signed (fun p : ℕ × Vec n => A p.1 i j) := by
    by_cases h : i ≠ 0 ∨ j ≠ a
    · have eq : (fun p : ℕ × Vec n => A p.1 i j) = (fun _ => A 0 i j) :=
        funext (fun p => fixed p.1 0 i j h)
      rw [eq]
      exact .const _
    · push Not at h
      rw [h.1,h.2]
      exact ⟨_,_,Primrec.fst,Primrec.const 0,fun p => by simp [pivot]⟩
  have hd (i : Fin (m+1)) : Signed (fun p : ℕ × Vec n => dot (A p.1 i) p.2) :=
    Signed.sum (g := fun (j : Fin n) (p : ℕ × Vec n) => A p.1 i j * (p.2 j : ℤ))
      (fun j => (coeff i j).mul_nat ((coord_primrec j).comp .snd))
  exact PrimrecPred.and
    (block_primrec (P := fun j (p : ℕ × Vec n) => rangeB B (p.2 j))
      (fun j => (range_primrec hB).comp ((coord_primrec j).comp .snd)))
    (block_primrec (P := fun i (p : ℕ × Vec n) =>
      if strict i then dot (A p.1 i) p.2 < 0 else dot (A p.1 i) p.2 = 0)
      (fun i => (hd i).compare _))

private theorem projection_re {Y : Type} [Primcodable Y] {f : X → Y → Bool}
    (h : Computable₂ f) : REPred (fun x => ∃ y, f x y = true) := by
  let test (x : X) (y : Y) := cond (f x y) (some 0) none
  have ht : Computable₂ test :=
    h.cond (Computable.const (some 0)) (Computable.const none)
  apply (Partrec.rfindOpt ((Computable.bind_decode_iff (f := test)).mpr ht)).dom_re.of_eq
  intro x
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨i,u,hi⟩
    rw [Option.mem_def, Option.bind_eq_some_iff] at hi
    obtain ⟨y,_,hy⟩ := hi
    refine ⟨y,?_⟩
    cases hf : f x y
    · simp [test,hf] at hy
    · rfl
  · rintro ⟨y,hy⟩
    exact ⟨Encodable.encode y,0,by simp [test,hy]⟩

/-- Every such coefficient spectrum is computably enumerable. -/
theorem matrix_re (hB : 1 < B) (a : Fin n)
    (A : ℕ → Fin (m+1) → Fin n → ℤ) (strict : Fin (m+1) → Bool)
    (pivot : ∀ z, A z 0 a = z)
    (fixed : ∀ z w i j, i ≠ 0 ∨ j ≠ a → A z i j = A w i j) :
    REPred (fun z => ∃ x : Vec n, (∀ j, rangeB B (x j)) ∧
      ∀ i, if strict i then dot (A z i) x < 0 else dot (A z i) x = 0) := by
  classical
  apply (projection_re (matrix_primrec hB a A strict pivot fixed).decide.to_comp).of_eq
  exact fun _ => exists_congr fun _ => decide_eq_true_iff

/-- Recording a computable label gives a computably enumerable binary
relation even when many solutions have the same label. -/
theorem labeled_re (hB : 1 < B) (a : Fin n)
    (A : ℕ → Fin (m+1) → Fin n → ℤ) (strict : Fin (m+1) → Bool)
    (pivot : ∀ z, A z 0 a = z)
    (fixed : ∀ z w i j, i ≠ 0 ∨ j ≠ a → A z i j = A w i j)
    (d : Vec n → ℕ) (hd : Computable d) :
    REPred (fun p : Fin 2 → ℕ => ∃ x : Vec n, ((∀ j, rangeB B (x j)) ∧
      ∀ i, if strict i then dot (A (p 0) i) x < 0 else dot (A (p 0) i) x = 0) ∧
        d x = p 1) := by
  classical
  have hc := (matrix_primrec hB a A strict pivot fixed).decide.to_comp
  have h0 := (coord_primrec (0 : Fin 2)).to_comp
  have h1 := (coord_primrec (1 : Fin 2)).to_comp
  have ht := Primrec.and.to_comp.comp
    (hc.comp (h0.comp Computable.fst) Computable.snd)
    (Primrec.eq.decide.to_comp.comp (hd.comp Computable.snd) (h1.comp Computable.fst))
  apply (projection_re ht.to₂).of_eq
  intro p
  apply exists_congr
  intro x
  simp only [Bool.and_eq_true,decide_eq_true_iff]

end FixedQuery.Direct
