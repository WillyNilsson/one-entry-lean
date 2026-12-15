import FixedQuery.DirectMarker

/-!
# Single-entry systems with three occurrences per column

Each column has an original coordinate and a chain of copies. Every fixed
coefficient is split into signed units on distinct copies. The original
coordinate is reserved for the single varying entry. A copy belongs to at
most one original row and to at most two equality links. Copying is forced
and preserves the entire solution set, including multiplicities.
-/

namespace FixedQuery.Direct
open Raw Numerical

variable {m n d : ℕ}

/-- The fixed alphabet is {−1, 0, 1}. For each column one set of at most
three rows contains its support simultaneously over every parameter. -/
def Sparse (a : Fin n) (A : ℕ → Fin (m+1) → Fin n → ℤ) : Prop :=
  (∀ z i j, i ≠ 0 ∨ j ≠ a → A z i j = 1 ∨ A z i j = 0 ∨ A z i j = -1) ∧
  ∀ j, ∃ r s t, ∀ z i, A z i j ≠ 0 → i = r ∨ i = s ∨ i = t

namespace Copies

private abbrev Col (m n d : ℕ) := Fin n × Fin ((m+1)*d+1)
private abbrev Link (m n d : ℕ) := Fin n × Fin ((m+1)*d)
private abbrev Row (m n d : ℕ) := Fin (m+1) ⊕ Link m n d

variable {a : Fin n} {A : ℕ → Fin (m+1) → Fin n → ℤ} {s : Fin (m+1) → Bool}

private theorem initial_sum (k : ℕ) (p : ℤ) (d : ℕ) :
    (∑ i : Fin d, if i.val < k then p else 0) = (min d k : ℕ) * p := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    by_cases h : d < k
    · rw [if_pos h, min_eq_left h.le, min_eq_left h, Nat.cast_succ, add_mul, one_mul]
    · rw [if_neg h, min_eq_right (not_lt.mp h), min_eq_right (by omega : k ≤ d+1), add_zero]

private def unitPart (w : ℤ) (k : Fin d) : ℤ :=
  if k.val < w.natAbs then w.sign else 0

private theorem units (w : ℤ) (hw : w.natAbs ≤ d) :
    (∑ k : Fin d, unitPart w k) = w := by
  unfold unitPart
  rw [initial_sum, min_eq_right hw, mul_comm, Int.sign_mul_natAbs]

private def target (k : Fin ((m+1)*d+1)) : Fin (m+1) :=
  Fin.cases 0 (fun i => (finProdFinEquiv.symm i).1) k

private def mainEntry (a : Fin n) (A : ℕ → Fin (m+1) → Fin n → ℤ) (d z : ℕ)
    (i : Fin (m+1)) (c : Col m n d) : ℤ :=
  Fin.cases (if i = 0 ∧ c.1 = a then (z : ℤ) else 0)
    (fun k => let p := (finProdFinEquiv (m := m+1) (n := d)).symm k
              if i = p.1 then unitPart (A 0 i c.1) p.2 else 0) c.2

private def lo (r : Link m n d) : Col m n d := (r.1,r.2.castSucc)
private def hi (r : Link m n d) : Col m n d := (r.1,r.2.succ)

private def link (r : Link m n d) (c : Col m n d) : ℤ :=
  (if lo r = c then 1 else 0) - (if hi r = c then 1 else 0)

private def expand (a : Fin n) (A : ℕ → Fin (m+1) → Fin n → ℤ) (d z : ℕ) :
    Row m n d → Col m n d → ℤ := Sum.elim (mainEntry a A d z) link

private def signs (s : Fin (m+1) → Bool) : Row m n d → Bool :=
  Sum.elim s (fun _ => false)

private theorem main_sum (e : SingleEntry a A s) (hd : ∀ i j, (A 0 i j).natAbs ≤ d)
    (z : ℕ) (i : Fin (m+1)) (j : Fin n) :
    (∑ k, mainEntry a A d z i (j,k)) = A z i j := by
  rw [Fin.sum_univ_succ, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [mainEntry, Fin.cases_zero, Fin.cases_succ, Equiv.symm_apply_apply]
  have hsum : (∑ r : Fin (m+1), ∑ k : Fin d, if i = r then unitPart (A 0 i j) k else 0) =
      A 0 i j := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact units _ (hd i j)
  rw [hsum]
  by_cases h : i = 0 ∧ j = a
  · rcases h with ⟨rfl,rfl⟩
    simp [e.2.1]
  · have h' : i ≠ 0 ∨ j ≠ a := by tauto
    rw [if_neg h, zero_add, e.2.2 z 0 i j h']

private theorem projected (e : SingleEntry a A s) (hd : ∀ i j, (A 0 i j).natAbs ≤ d)
    (z : ℕ) (i : Fin (m+1)) (x : Vec n) :
    (∑ c, mainEntry a A d z i c * (x c.1 : ℤ)) = dot (A z i) x := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [← Finset.sum_mul, main_sum e hd]

private theorem link_iff (r : Link m n d) (y : Col m n d → ℕ) :
    (∑ c, link r c * (y c : ℤ)) = 0 ↔ y (lo r) = y (hi r) := by
  simp [link, sub_mul, Finset.sum_sub_distrib, ite_mul, sub_eq_zero]

private theorem force (y : Col m n d → ℕ) (h : ∀ r, y (lo r) = y (hi r)) :
    ∃ x : Vec n, y = x ∘ Prod.fst := by
  refine ⟨fun j => y (j,0), ?_⟩
  funext ⟨j,k⟩
  induction k using Fin.induction with
  | zero => rfl
  | succ i ih => exact (h (j,i)).symm.trans ih

private def Pass (B : ℕ) (a : Fin n) (A : ℕ → Fin (m+1) → Fin n → ℤ)
    (s : Fin (m+1) → Bool) (z : ℕ) (y : Col m n d → ℕ) : Prop :=
  (∀ c, rangeB B (y c)) ∧ ∀ r, if signs s r then
    (∑ c, expand a A d z r c * (y c : ℤ)) < 0
    else (∑ c, expand a A d z r c * (y c : ℤ)) = 0

private theorem pass_iff (e : SingleEntry a A s) (hd : ∀ i j, (A 0 i j).natAbs ≤ d)
    (B z : ℕ) (y : Col m n d → ℕ) :
    Pass B a A s z y ↔ ∃ x, y = x ∘ Prod.fst ∧ Solves B A s z x := by
  constructor
  · rintro ⟨hy,h⟩
    obtain ⟨x,rfl⟩ := force y (fun r => (link_iff r y).mp (h (.inr r)))
    refine ⟨x,rfl,fun j => hy (j,0),fun i => ?_⟩
    simpa only [expand, signs, Sum.elim_inl, Function.comp_apply, projected e hd] using h (.inl i)
  · rintro ⟨x,rfl,hx,hs⟩
    refine ⟨fun c => hx c.1,?_⟩
    rintro (i|r)
    · simpa only [expand, signs, Sum.elim_inl, Function.comp_apply, projected e hd] using hs i
    · exact (link_iff r _).mpr rfl

private theorem fixed {i : Row m n d} {c : Col m n d} (a : Fin n)
    (A : ℕ → Fin (m+1) → Fin n → ℤ)
    (h : i ≠ .inl 0 ∨ c ≠ (a,0)) (z w : ℕ) :
    expand a A d z i c = expand a A d w i c ∧
    (expand a A d z i c = 1 ∨ expand a A d z i c = 0 ∨ expand a A d z i c = -1) := by
  rcases i with i|r
  · rcases c with ⟨j,k⟩
    cases k using Fin.cases with
    | zero =>
      have hn : ¬ (i = 0 ∧ j = a) := by
        rintro ⟨rfl,rfl⟩
        exact h.elim (fun h => h rfl) (fun h => h rfl)
      simp [expand, mainEntry, hn]
    | succ k =>
      simp only [expand, Sum.elim_inl, mainEntry, Fin.cases_succ, unitPart]
      refine ⟨trivial,?_⟩
      split
      · split
        · exact Int.sign_trichotomy _
        · exact .inr (.inl rfl)
      · exact .inr (.inl rfl)
  · refine ⟨rfl,?_⟩
    simp only [expand, Sum.elim_inr, link]
    split <;> split <;> decide

private theorem target_only (a : Fin n) (A : ℕ → Fin (m+1) → Fin n → ℤ)
    (z : ℕ) (i : Fin (m+1)) (c : Col m n d) (h : mainEntry a A d z i c ≠ 0) :
    i = target c.2 := by
  rcases c with ⟨j,k⟩
  cases k using Fin.cases with
  | zero =>
    by_contra hn
    change i ≠ 0 at hn
    simp [mainEntry, hn] at h
  | succ k =>
    by_contra hn
    simp only [target, Fin.cases_succ] at hn
    simp only [mainEntry, Fin.cases_succ, if_neg hn, ne_eq, not_true_eq_false] at h

private theorem one_link (f : Link m n d → Col m n d) (hf : Function.Injective f)
    (c : Col m n d) :
    ∃ i : Row m n d, ∀ r, f r = c → (Sum.inr r : Row m n d) = i := by
  by_cases h : ∃ r, f r = c
  · obtain ⟨r,hr⟩ := h
    exact ⟨.inr r,fun _ e => congrArg Sum.inr (hf (e.trans hr.symm))⟩
  · exact ⟨.inl 0,fun r e => (h ⟨r,e⟩).elim⟩

private theorem support (a : Fin n) (A : ℕ → Fin (m+1) → Fin n → ℤ) (c : Col m n d) :
    ∃ r s t, ∀ z i, expand a A d z i c ≠ 0 → i = r ∨ i = s ∨ i = t := by
  have hl : Function.Injective (lo (m := m) (n := n) (d := d)) :=
    fun _ _ h => Prod.ext (congrArg (fun c : Col m n d => c.1) h) (Fin.castSucc_injective _ (congrArg (fun c : Col m n d => c.2) h))
  have hh : Function.Injective (hi (m := m) (n := n) (d := d)) :=
    fun _ _ h => Prod.ext (congrArg (fun c : Col m n d => c.1) h) (Fin.succ_injective _ (congrArg (fun c : Col m n d => c.2) h))
  obtain ⟨r,hr⟩ := one_link _ hl c
  obtain ⟨t,ht⟩ := one_link _ hh c
  refine ⟨.inl (target c.2),r,t,?_⟩
  rintro z (i|u) h
  · exact .inl (congrArg Sum.inl (target_only a A z i c h))
  · by_cases h₁ : lo u = c
    · exact .inr (.inl (hr u h₁))
    by_cases h₂ : hi u = c
    · exact .inr (.inr (ht u h₂))
    simp [expand,link,h₁,h₂] at h

private theorem pointed (r : Row m n d) :
    ∃ M, ∃ e : Row m n d ≃ Fin (M+1), e r = 0 := by
  let _ : Nonempty (Row m n d) := ⟨r⟩
  let e := Fintype.equivFinOfCardEq
    (show Fintype.card (Row m n d) = Fintype.card (Row m n d) - 1 + 1 from
      (Nat.sub_add_cancel Fintype.card_pos).symm)
  exact ⟨_, e.trans (Equiv.swap (e r) 0), Equiv.swap_apply_left _ _⟩

variable {N M : ℕ}

private def numberRows (a : Fin n) (A : ℕ → Fin (m+1) → Fin n → ℤ)
    (f : Row m n d ≃ Fin (M+1)) (g : Col m n d ≃ Fin N)
    (z : ℕ) (i : Fin (M+1)) (j : Fin N) : ℤ :=
  expand a A d z (f.symm i) (g.symm j)

private theorem numbered (e : SingleEntry a A s) (f : Row m n d ≃ Fin (M+1))
    (g : Col m n d ≃ Fin N) (hf : f (.inl 0) = 0) :
    SingleEntry (g (a,0)) (numberRows a A f g) (signs s ∘ f.symm) ∧
    Sparse (g (a,0)) (numberRows a A f g) := by
  have zero : f.symm 0 = .inl 0 := f.symm_apply_eq.mpr hf.symm
  have neq (i j) (h : i ≠ 0 ∨ j ≠ g (a,0)) :
      f.symm i ≠ .inl 0 ∨ g.symm j ≠ (a,0) :=
    h.imp (fun h he => h ((f.symm_apply_eq.mp he).trans hf))
      (fun h he => h (g.symm_apply_eq.mp he))
  refine ⟨⟨?_,?_,fun z w i j h => (fixed a A (neq i j h) z w).1⟩,
    fun z i j h => (fixed a A (neq i j h) z z).2,?_⟩
  · rw [Function.comp_apply, zero]
    exact e.1
  · intro z
    simp [numberRows, zero, expand, mainEntry]
  · intro j
    obtain ⟨r,u,t,ok⟩ := support a A (g.symm j)
    refine ⟨f r,f u,f t,fun z i h => ?_⟩
    exact (ok z (f.symm i) h).imp f.symm_apply_eq.mp
      (Or.imp f.symm_apply_eq.mp f.symm_apply_eq.mp)

private theorem equivalent (e : SingleEntry a A s) (hd : ∀ i j, (A 0 i j).natAbs ≤ d)
    (f : Row m n d ≃ Fin (M+1)) (g : Col m n d ≃ Fin N) (B z : ℕ) (y : Vec N) :
    Solves B (numberRows a A f g) (signs s ∘ f.symm) z y ↔
      ∃ x, y = x ∘ (Prod.fst ∘ g.symm) ∧ Solves B A s z x := by
  have hdot (i : Row m n d) : dot (numberRows a A f g z (f i)) y =
      ∑ c, expand a A d z i c * ((y ∘ g) c : ℤ) := by
    unfold dot
    rw [← g.sum_comp]
    simp only [numberRows, Function.comp_apply, Equiv.symm_apply_apply]
  have hpass : Solves B (numberRows a A f g) (signs s ∘ f.symm) z y ↔
      Pass B a A s z (y ∘ g) := by
    unfold Solves Pass
    apply and_congr
    · exact g.surjective.forall
    · rw [f.surjective.forall]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, hdot]
  rw [hpass, pass_iff e hd]
  refine exists_congr fun x => and_congr_left' ?_
  constructor
  · intro q
    funext j
    obtain ⟨c,rfl⟩ := g.surjective j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact congrFun q c
  · rintro rfl
    funext c
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

end Copies

open Copies

/-- Split every fixed integer coefficient into signed units. Projection
and inclusion are fixed coordinate maps, independent of both the base
and the varying coefficient. The inclusion lists the original coordinates,
so the displayed correspondence is a bijection on full solutions. -/
theorem SingleEntry.sparsify {a : Fin n} {A : ℕ → Fin (m+1) → Fin n → ℤ}
    {s : Fin (m+1) → Bool} (e : SingleEntry a A s) :
    ∃ (N M : ℕ) (b : Fin N) (A' : ℕ → Fin (M+1) → Fin N → ℤ) (s' : Fin (M+1) → Bool)
      (π : Fin N → Fin n) (ι : Fin n → Fin N),
      SingleEntry b A' s' ∧ Sparse b A' ∧ Function.LeftInverse π ι ∧ ι a = b ∧
      ∀ B z y, Solves B A' s' z y ↔ ∃ x, y = x ∘ π ∧ Solves B A s z x := by
  obtain ⟨d,h⟩ := (Set.finite_range
    (fun p : Fin (m+1) × Fin n => (A 0 p.1 p.2).natAbs)).bddAbove
  have hd : ∀ i j, (A 0 i j).natAbs ≤ d := fun i j => h ⟨(i,j),rfl⟩
  obtain ⟨M,f,hf⟩ := pointed (Sum.inl 0 : Row m n d)
  let g := Fintype.equivFin (Col m n d)
  have he := Copies.numbered e f g hf
  refine ⟨_,M,_,_,_,Prod.fst ∘ g.symm,fun j => g (j,0),he.1,he.2,?_,rfl,equivalent e hd f g⟩
  exact fun j => congrArg Prod.fst (g.symm_apply_apply (j,0))

end FixedQuery.Direct
