import FixedQuery.DirectMatrix
import FixedQuery.DirectValid
import FixedQuery.Inverse
import FixedQuery.Uniform

/-!
# Direct single-fold universality

The varying integer matrix entry is the input itself. This needs one extra
recurrence coordinate and a free top digit. The latter is forced by the
membership of that coordinate. All auxiliary variables are counted.
-/
namespace FixedQuery.Direct
open Anchor Wiring Raw Numerical

structure Family (S : Set (Fin 2 → ℕ)) (B h l : ℕ) where
  form : ℕ → Form (Fin (width h l))
  bare : Bare B form
  label : Vec (width h l) → ℕ
  decode : Computable label
  accept : ℕ → Vec (width h l) → Bool
  test : Computable₂ accept
  spec : ∀ z x, accept z x = true ↔ (form z).holds (rangeB B) x
  hit : ∀ z t, pair z t ∈ S ↔ ∃ x, (form z).holds (rangeB B) x ∧ label x = t
  single : ∀ z x y, (form z).holds (rangeB B) x → (form z).holds (rangeB B) y →
    label x = label y → x = y
  anchor : ∀ z x y, (form z).holds (rangeB B) x → (form z).holds (rangeB B) y →
    x anchorD = y anchorD → label x = label y
  bounds : ∀ z x, (form z).holds (rangeB B) x → ∃ N, x anchorD = term B N ∧
    ∀ i, ∃ k, label x ≤ k ∧ k ≤ 3 * N ∧ x i = term B k

variable {B h l : ℕ} {S : Set (Fin 2 → ℕ)}

/-- The same network dimensions work for all enumerable binary relations and bases. -/
theorem uniform :
    ∃ h l, ∀ S : Set (Fin 2 → ℕ), REPred (fun a => a ∈ S) →
      ∀ B : ℕ, 1 < B → Nonempty (Family S B h l) := by
  obtain ⟨h,l,e,t,all⟩ := Synthesis.uniform
  refine ⟨h,l,fun S hS B hB => ?_⟩
  obtain ⟨g,net⟩ := all S hS
  obtain ⟨form,accept,label,ht,hd,spec,he,hl,bare⟩ :=
    numbered_bare hB t (base_checks hB) (test_checks hB e g) (fun _ a => a.work mark)
  have eq (z x) : (form z).holds (rangeB B) x ↔
      ∃ b q, x = record B b q ∧ Valid B z e g b q := he z x
  refine ⟨⟨form,bare,label,hd,accept,ht,spec,?_,?_,?_,?_⟩⟩
  · intro z r
    rw [(net (pair z r)).1,pair_zero,pair_one]
    constructor
    · rintro ⟨w,hw,hw',hg⟩
      obtain ⟨b,q,ok,eb⟩ := Direct.extend hB hw.symm hg
      exact ⟨_,(eq _ _).mpr ⟨b,q,rfl,ok⟩,by rw [hl,eb,hw']⟩
    · rintro ⟨x,hx,ex⟩
      obtain ⟨b,q,rfl,ok⟩ := (eq _ _).mp hx
      exact ⟨values b,(ok.sound hB).1.symm,(hl b q).symm.trans ex,(ok.sound hB).2⟩
  · intro z x y hx hy heq
    obtain ⟨b,q,rfl,hb⟩ := (eq _ _).mp hx
    obtain ⟨c,r,rfl,hc⟩ := (eq _ _).mp hy
    rw [hl,hl] at heq
    have same := (net (pair z (values c t))).2 (values b) (values c)
      ⟨(hb.sound hB).1.symm,heq,(hb.sound hB).2⟩
      ⟨(hc.sound hB).1.symm,rfl,(hc.sound hB).2⟩
    obtain ⟨rfl,rfl⟩ := hb.unique hB hc same
    rfl
  · intro z x y hx hy heq
    obtain ⟨b,q,rfl,hb⟩ := (eq _ _).mp hx
    obtain ⟨c,r,rfl,hc⟩ := (eq _ _).mp hy
    rw [record_anchor,record_anchor] at heq
    rw [hl,hl,hb.same hB hc heq]
  · intro z x hx
    obtain ⟨b,q,rfl,hb⟩ := (eq _ _).mp hx
    rw [hl]
    refine ⟨_,record_anchor B b q,fun i => ?_⟩
    rcases record_cases B b q i with hi|⟨j,hi⟩
    · rw [hi]
      exact hb.q_bound hB t
    · rw [hi]
      exact hb.pin_bound hB t j

theorem universal (S : Set (Fin 2 → ℕ)) (hS : REPred (fun a => a ∈ S)) :
    ∃ h l, ∀ B : ℕ, 1 < B → Nonempty (Family S B h l) := by
  obtain ⟨h,l,all⟩ := uniform
  exact ⟨h,l,all S hS⟩

variable (M : Family S B h l)

theorem Family.inverse :
    ∃ f : ℕ → ℕ →. Vec (width h l), Partrec₂ f ∧
      (∀ z t x, x ∈ f z t ↔ (M.form z).holds (rangeB B) x ∧ M.label x = t) ∧
      (∀ z t, (f z t).Dom ↔ pair z t ∈ S) := by
  obtain ⟨f,hf,hs,hh⟩ := Wiring.inverse M.accept M.test M.label M.decode
  have he (z t : ℕ) (x : Vec (width h l)) :
      x ∈ f z t ↔ (M.form z).holds (rangeB B) x ∧ M.label x = t := by
    constructor
    · intro hx
      obtain ⟨ha,hl⟩ := hs z t x hx
      exact ⟨(M.spec z x).mp ha,hl⟩
    · rintro ⟨hx,hl⟩
      obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp (hh z t x ((M.spec z x).mpr hx) hl)
      obtain ⟨ha,ht⟩ := hs z t y hy
      exact M.single z y x ((M.spec z y).mp ha) hx (ht.trans hl.symm) ▸ hy
  refine ⟨f,hf,he,fun z t => ?_⟩
  rw [Part.dom_iff_mem,M.hit]
  exact exists_congr (he _ _)

def Solves {n m : ℕ} (B : ℕ) (A : ℕ → Fin (m+1) → Fin n → ℤ)
    (strict : Fin (m+1) → Bool) (z : ℕ) (x : Vec n) : Prop :=
  (∀ j, rangeB B (x j)) ∧ ∀ i, if strict i then dot (A z i) x < 0 else dot (A z i) x = 0

def SingleEntry {n m : ℕ} (a : Fin n) (A : ℕ → Fin (m+1) → Fin n → ℤ)
    (strict : Fin (m+1) → Bool) : Prop :=
  strict 0 = false ∧ (∀ z, A z 0 a = z) ∧
    ∀ z w i j, i ≠ 0 ∨ j ≠ a → A z i j = A w i j

theorem Family.matrix :
    ∃ (m : ℕ) (A : ℕ → Fin (m+1) → Fin (width h l) → ℤ) (strict : Fin (m+1) → Bool),
      SingleEntry pivotD A strict ∧
      ∀ z x, (M.form z).holds (rangeB B) x ↔ Solves B A strict z x := by
  obtain ⟨m,A,s,h0,ha,hf,he⟩ := M.bare.matrix (by
    intro z x hx i
    obtain ⟨_,_,hi⟩ := M.bounds z x hx
    obtain ⟨k,_,_,hk⟩ := hi i
    exact ⟨k,hk⟩)
  exact ⟨m,A,s,⟨h0,ha,hf⟩,he⟩

/-- At every coefficient the full set of matrix solutions is the graph of
a partial recursive map of the labels. Its domain is the prescribed fiber. -/
theorem fibers (S : Set (Fin 2 → ℕ)) (hS : REPred (fun a => a ∈ S)) :
    ∃ (n : ℕ) (a : Fin n), ∀ B : ℕ, 1 < B →
      ∃ (m : ℕ) (A : ℕ → Fin (m+1) → Fin n → ℤ) (s : Fin (m+1) → Bool)
        (d : Vec n → ℕ) (f : ℕ → ℕ →. Vec n), SingleEntry a A s ∧
        Computable d ∧ Partrec₂ f ∧ (∀ z t, (f z t).Dom ↔ pair z t ∈ S) ∧
        ∀ z t x, x ∈ f z t ↔ Solves B A s z x ∧ d x = t := by
  obtain ⟨h,l,hf⟩ := universal S hS
  refine ⟨width h l,pivotD,fun B hB => ?_⟩
  obtain ⟨M⟩ := hf B hB
  obtain ⟨m,A,s,entry,eq⟩ := M.matrix
  obtain ⟨f,p,g,d⟩ := M.inverse
  exact ⟨m,A,s,M.label,f,entry,M.decode,p,d,fun z t x =>
    (g z t x).trans (and_congr_left' (eq z x))⟩

end FixedQuery.Direct
