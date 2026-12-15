import FixedQuery.Wiring
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-!
# Single-fold polynomial equations as finite guarded-square networks

A relation is realized when the satisfying assignments on all remaining
wires are empty or singletons according to its truth value. Conjunction
uses disjoint auxiliary wires. Projection requires uniqueness on the
*entire* hidden tuple. These two rules allow us to handle polynomial
evaluation by graphs while retaining uniqueness at each operation.
-/

namespace FixedQuery.Synthesis

open FixedQuery.Wiring

variable {I J A K : Type} {P Q : (I → ℕ) → Prop}

/-- Satisfaction of a finite collection of atoms on visible and auxiliary wires. -/
def Run (g : K → Atom (I ⊕ A)) (v : I → ℕ) (u : A → ℕ) :=
  ∀ k, (g k).Holds (Sum.elim v u)

/-- There is a fixed finite network. Its assignment on auxiliary wires
is determined by the visible tuple on every successful instance. -/
def Realizes (P : (I → ℕ) → Prop) : Prop :=
  ∃ (A K : Type) (_ : Fintype A) (_ : Fintype K) (g : K → Atom (I ⊕ A)),
    ∀ v, ∃ u, ∀ w, Run g v w ↔ P v ∧ w = u

theorem Realizes.iff (hp : Realizes P) (h : ∀ v, P v ↔ Q v) : Realizes Q :=
  (show P = Q by funext v; exact propext (h v)) ▸ hp

theorem Realizes.atom (c : Atom I) : Realizes (fun v => c.Holds v) := by
  refine ⟨Empty, Unit, inferInstance, inferInstance, fun _ => c.reindex Sum.inl,
    fun v => ⟨fun _ => 0, ?_⟩⟩
  intro w
  constructor
  · intro h
    exact ⟨(Atom.holds_reindex Sum.inl (Sum.elim v w) c).mp (h ()), Subsingleton.elim _ _⟩
  · intro h _
    exact (Atom.holds_reindex _ _ _).mpr h.1

private theorem split_eq {B : Type} {w : A ⊕ B → ℕ} {u : A → ℕ} {v : B → ℕ} :
    w = Sum.elim u v ↔ w ∘ Sum.inl = u ∧ w ∘ Sum.inr = v := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    cases i <;> rfl

theorem Realizes.and (hp : Realizes P) (hq : Realizes Q) :
    Realizes (fun v => P v ∧ Q v) := by
  obtain ⟨A, K, iA, iK, g, hg⟩ := hp
  obtain ⟨B, L, iB, iL, f, hf⟩ := hq
  let l : I ⊕ A → I ⊕ (A ⊕ B) := Sum.map id Sum.inl
  let r : I ⊕ B → I ⊕ (A ⊕ B) := Sum.map id Sum.inr
  let z : K ⊕ L → Atom (I ⊕ (A ⊕ B)) :=
    Sum.elim (fun k => (g k).reindex l) (fun j => (f j).reindex r)
  refine ⟨A ⊕ B, K ⊕ L, inferInstance, inferInstance, z, ?_⟩
  intro v
  obtain ⟨u, hu⟩ := hg v
  obtain ⟨t, ht⟩ := hf v
  refine ⟨Sum.elim u t, ?_⟩
  intro w
  have hl : Sum.elim v w ∘ l = Sum.elim v (w ∘ Sum.inl) := by
    funext i
    cases i <;> rfl
  have hr : Sum.elim v w ∘ r = Sum.elim v (w ∘ Sum.inr) := by
    funext i
    cases i <;> rfl
  have hs : Run z v w ↔ Run g v (w ∘ Sum.inl) ∧ Run f v (w ∘ Sum.inr) := by
    simp only [Run, Sum.forall, z, Sum.elim_inl, Sum.elim_inr, Atom.holds_reindex, hl, hr]
  rw [hs, hu, ht, split_eq, and_and_and_comm]

/-- Hiding more coordinates is safe exactly when their values are forced. -/
theorem Realizes.hide [Fintype A] {R : (I ⊕ A → ℕ) → Prop} (hp : Realizes R)
    (hu : ∀ v u u', R (Sum.elim v u) → R (Sum.elim v u') → u = u') :
    Realizes (fun v => ∃ u, R (Sum.elim v u)) := by
  obtain ⟨B, K, iB, iK, g, hg⟩ := hp
  let e := Equiv.sumAssoc I A B
  let z : K → Atom (I ⊕ (A ⊕ B)) := fun k => (g k).reindex e
  refine ⟨A ⊕ B, K, inferInstance, iK, z, ?_⟩
  intro v
  have hs (w : A ⊕ B → ℕ) :
      Run z v w ↔ Run g (Sum.elim v (w ∘ Sum.inl)) (w ∘ Sum.inr) := by
    have he : Sum.elim v w ∘ e = Sum.elim (Sum.elim v (w ∘ Sum.inl)) (w ∘ Sum.inr) := by
      funext i
      rcases i with ((i|i)|i) <;> rfl
    simp only [Run, z, Atom.holds_reindex, he]
  by_cases h : ∃ u, R (Sum.elim v u)
  · obtain ⟨u, h⟩ := h
    obtain ⟨t, ht⟩ := hg (Sum.elim v u)
    refine ⟨Sum.elim u t, ?_⟩
    intro w
    rw [hs]
    constructor
    · intro hw
      obtain ⟨t', ht'⟩ := hg (Sum.elim v (w ∘ Sum.inl))
      have he := hu v _ u ((ht' _).mp hw).1 h
      rw [he] at hw
      exact ⟨⟨u, h⟩, split_eq.mpr ⟨he, ((ht _).mp hw).2⟩⟩
    · rintro ⟨_, rfl⟩
      exact (ht t).mpr ⟨h, rfl⟩
  · refine ⟨fun _ => 0, ?_⟩
    intro w
    obtain ⟨t, ht⟩ := hg (Sum.elim v (w ∘ Sum.inl))
    rw [hs, ht]
    exact ⟨fun b => (h ⟨_, b.1⟩).elim, fun b => (h b.1).elim⟩

/-- The output can be wired to any chosen position, allowing repeated
inputs, aliased ports and extra visible wires. -/
def Computes (f : (I → ℕ) → ℕ) : Prop :=
  ∀ (J : Type) (ρ : I → J) (y : J), Realizes (fun v => f (v ∘ ρ) = v y)

variable {f g : (I → ℕ) → ℕ}

theorem Computes.reindex (hf : Computes f) (ρ : I → J) :
    Computes (fun v => f (v ∘ ρ)) :=
  fun K ξ y => hf K (ξ ∘ ρ) y

/-- Feed the two graph outputs into a relation, and hide both wires. -/
theorem Computes.pair (hf : Computes f) (hg : Computes g)
    {R : (I → ℕ) → ℕ → ℕ → Prop}
    (h : Realizes (fun v : I ⊕ Bool → ℕ =>
      R (v ∘ Sum.inl) (v (Sum.inr false)) (v (Sum.inr true)))) :
    Realizes (fun v => R v (f v) (g v)) := by
  have ht := ((hf (I ⊕ Bool) Sum.inl (Sum.inr false)).and
    ((hg (I ⊕ Bool) Sum.inl (Sum.inr true)).and h))
  refine (ht.hide ?_).iff ?_
  · intro v u u' b b'
    change f v = u false ∧ g v = u true ∧ R v (u false) (u true) at b
    change f v = u' false ∧ g v = u' true ∧ R v (u' false) (u' true) at b'
    funext j
    cases j
    · exact b.1.symm.trans b'.1
    · exact b.2.1.symm.trans b'.2.1
  · intro v
    change (∃ u : Bool → ℕ, f v = u false ∧ g v = u true ∧ R v (u false) (u true)) ↔ _
    exact ⟨fun ⟨u, b, d, p⟩ => b.symm ▸ d.symm ▸ p,
      fun p => ⟨fun j => if j then g v else f v, rfl, rfl, p⟩⟩

theorem Computes.const (k : ℕ) : Computes (fun _ : I → ℕ => k) :=
  fun _ _ y => (Realizes.atom (.const y k)).iff fun _ => eq_comm

theorem Computes.var (i : I) : Computes (fun v => v i) :=
  fun _ ρ y => Realizes.atom (.eq (ρ i) y)

theorem Computes.eq (hf : Computes f) (hg : Computes g) :
    Realizes (fun v => f v = g v) :=
  hf.pair hg (R := fun _ x y => x = y) (Realizes.atom (.eq (Sum.inr false) (Sum.inr true)))

theorem Computes.add (hf : Computes f) (hg : Computes g) :
    Computes (fun v => f v + g v) :=
  fun _ ρ y => (hf.reindex ρ).pair (hg.reindex ρ) (R := fun v a b => a + b = v y)
    (Realizes.atom (.add (Sum.inr false) (Sum.inr true) (Sum.inl y)))

theorem Computes.scale (k : ℕ) (hf : Computes f) : Computes (fun v => k * f v) := by
  induction k with
  | zero => simpa only [zero_mul] using (Computes.const (I := I) 0)
  | succ k ih => simpa only [Nat.succ_mul] using ih.add hf

theorem Computes.sq (hf : Computes f) (h : ∀ v, 3 ≤ f v) :
    Computes (fun v => 2 * f v ^ 2) := by
  intro J ρ y
  have hs := (hf.reindex ρ).pair (Computes.var y)
    (R := fun _ a b => 3 ≤ a ∧ b = 2 * a ^ 2)
    (Realizes.atom (.sq (Sum.inr false) (Sum.inr true)))
  exact hs.iff fun v => (and_iff_right (h (v ∘ ρ))).trans eq_comm

/-- Polarization with both inputs shifted by 3. The product appears only
linearly on the right, so the test is a graph in the chosen output wire. -/
theorem Computes.mul (hf : Computes f) (hg : Computes g) :
    Computes (fun v => f v * g v) := by
  intro J ρ z
  have fx := hf.reindex ρ
  have gy := hg.reindex ρ
  have u := fx.add (Computes.const 3)
  have w := gy.add (Computes.const 3)
  have dx := u.sq (by intro; omega)
  have dy := w.sq (by intro; omega)
  have ds := (u.add w).sq (by intro; omega)
  have lhs := ds.add (Computes.const 48)
  have rhs := (((dx.add dy).add (Computes.scale 4 ((Computes.var z).add
    (Computes.const 3)))).add (Computes.scale 12 u)).add (Computes.scale 12 w)
  exact (lhs.eq rhs).iff fun v => Anchor.shifted_product _ _ _

/-- Evaluate an integer polynomial as a difference of two natural outputs.
This avoids introducing a noncanonical pair of coordinates for a signed
intermediate result. -/
theorem signed (p : MvPolynomial I ℤ) :
    ∃ f g : (I → ℕ) → ℕ, Computes f ∧ Computes g ∧
      ∀ v, MvPolynomial.eval (fun i => (v i : ℤ)) p = (f v : ℤ) - (g v : ℤ) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨_, _, Computes.const a.toNat, Computes.const (-a).toNat, ?_⟩
    intro v
    rw [MvPolynomial.eval_C]
    omega
  | add p q hp hq =>
    obtain ⟨f, g, hf, hg, h⟩ := hp
    obtain ⟨u, t, hu, ht, b⟩ := hq
    refine ⟨_, _, hf.add hu, hg.add ht, ?_⟩
    intro v
    rw [map_add, h, b, Nat.cast_add, Nat.cast_add]
    omega
  | mul_X p i hp =>
    obtain ⟨f, g, hf, hg, h⟩ := hp
    refine ⟨_, _, hf.mul (Computes.var i), hg.mul (Computes.var i), ?_⟩
    intro v
    rw [map_mul, h, MvPolynomial.eval_X, sub_mul, Nat.cast_mul, Nat.cast_mul]

theorem polynomial (p : MvPolynomial I ℤ) :
    Realizes (fun v => MvPolynomial.eval (fun i => (v i : ℤ)) p = 0) := by
  obtain ⟨f, g, hf, hg, h⟩ := signed p
  apply (hf.eq hg).iff
  intro v
  rw [h]
  omega

/-- Evaluation convention of the single-fold representation theorem. -/
noncomputable def evalNat {n m : ℕ} (p : MvPolynomial (Fin n ⊕ Fin m) ℤ)
    (a : Fin n → ℕ) (w : Fin m → ℕ) : ℤ :=
  MvPolynomial.eval (Sum.elim (fun i => (a i : ℤ)) (fun j => (w j : ℤ))) p

theorem single_fold {n m : ℕ} {S : Set (Fin n → ℕ)} (p : MvPolynomial (Fin n ⊕ Fin m) ℤ)
    (hp : ∀ a, (a ∈ S ↔ ∃ w, evalNat p a w = 0) ∧
      ∀ w v, evalNat p a w = 0 → evalNat p a v = 0 → w = v) :
    Realizes (fun v => v ∈ S) := by
  have he (v : Fin n ⊕ Fin m → ℕ) :
      MvPolynomial.eval (fun i => (v i : ℤ)) p =
        evalNat p (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    unfold evalNat
    congr 2
    funext i
    cases i <;> rfl
  have h := (polynomial p).iff (Q := fun v => evalNat p (v ∘ Sum.inl) (v ∘ Sum.inr) = 0)
    (fun v => by rw [he])
  exact (h.hide (fun v => (hp v).2)).iff fun v => (hp v).1.symm

/-- Flatten the finite wire and gate types. Every visible port is preserved. -/
theorem Realizes.fin [Fintype I] (hp : Realizes P) :
    ∃ (h l : ℕ) (ports : I → Fin h) (g : Fin l → Atom (Fin h)),
      Function.Injective ports ∧ ∀ a, ∃ u, ∀ v : Fin h → ℕ,
        (v ∘ ports = a ∧ ∀ i, (g i).Holds v) ↔ P a ∧ v = u := by
  obtain ⟨A, K, iA, iK, f, hf⟩ := hp
  let s := Fintype.equivFin (I ⊕ A)
  let t := Fintype.equivFin K
  let g := fun i => (f (t.symm i)).reindex s
  refine ⟨_, _, s ∘ Sum.inl, g, s.injective.comp Sum.inl_injective, ?_⟩
  intro a
  obtain ⟨w, hw⟩ := hf a
  refine ⟨Sum.elim a w ∘ s.symm, ?_⟩
  intro v
  constructor
  · rintro ⟨hv, h⟩
    have e : v ∘ s = Sum.elim a (v ∘ s ∘ Sum.inr) := split_eq.mpr ⟨hv, rfl⟩
    have r : Run f a (v ∘ s ∘ Sum.inr) := by
      intro k
      rw [← e]
      have h' := (Atom.holds_reindex _ _ _).mp (h (t k))
      rwa [t.symm_apply_apply] at h'
    obtain ⟨b, d⟩ := (hw _).mp r
    rw [d] at e
    refine ⟨b, ?_⟩
    funext j
    rw [← e]
    simp
  · rintro ⟨b, rfl⟩
    have e : (Sum.elim a w ∘ s.symm) ∘ s = Sum.elim a w := by
      funext i
      simp
    refine ⟨(split_eq.mp e).1, ?_⟩
    intro i
    unfold g
    rw [Atom.holds_reindex, e]
    exact (hw w).mpr ⟨b, rfl⟩ (t.symm i)

/-- A binary single-fold polynomial representation yields a fixed network.
The uniqueness conclusion concerns every wire, including the original
polynomial witnesses as well as each arithmetic intermediate result. -/
theorem synthesize {m : ℕ} {S : Set (Fin 2 → ℕ)} (p : MvPolynomial (Fin 2 ⊕ Fin m) ℤ)
    (hp : ∀ a, (a ∈ S ↔ ∃ w, evalNat p a w = 0) ∧
      ∀ w v, evalNat p a w = 0 → evalNat p a v = 0 → w = v) :
    ∃ (h l : ℕ) (e t : Fin h) (g : Fin l → Atom (Fin h)), ∀ (a : Fin 2 → ℕ),
      (a ∈ S ↔ ∃ v : Fin h → ℕ, v e = a 0 ∧ v t = a 1 ∧ ∀ i, (g i).Holds v) ∧
      ∀ v v' : Fin h → ℕ,
        (v e = a 0 ∧ v t = a 1 ∧ ∀ i, (g i).Holds v) →
        (v' e = a 0 ∧ v' t = a 1 ∧ ∀ i, (g i).Holds v') → v = v' := by
  obtain ⟨h, l, ports, g, _, hg⟩ := (single_fold p hp).fin
  refine ⟨h, l, ports 0, ports 1, g, ?_⟩
  intro a
  obtain ⟨u, hu⟩ := hg a
  have he (v : Fin h → ℕ) :
      (v (ports 0) = a 0 ∧ v (ports 1) = a 1 ∧ ∀ i, (g i).Holds v) ↔
      a ∈ S ∧ v = u := by
    rw [← hu]
    constructor
    · rintro ⟨h₀, h₁, hv⟩
      refine ⟨?_, hv⟩
      funext i
      rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
      · exact h₀
      · exact h₁
    · rintro ⟨hx, hv⟩
      exact ⟨congrFun hx 0, congrFun hx 1, hv⟩
  exact ⟨⟨fun b => ⟨u, (he u).mpr ⟨b, rfl⟩⟩, fun ⟨v, h⟩ => ((he v).mp h).1⟩,
    fun v v' b d => ((he v).mp b).2.trans ((he v').mp d).2.symm⟩

end FixedQuery.Synthesis
