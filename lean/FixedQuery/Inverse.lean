import FixedQuery.Marker

/-!
# Effective inverse of the raw label map

The search enumerates full raw vectors and tests both the coefficient and
the decoded label. It terminates exactly on the represented relation.
-/

namespace FixedQuery.Wiring
open Computable
open Raw (Vec)
open Numerical (rangeB)

theorem inverse {n : ℕ} (accept : ℕ → Vec n → Bool) (hc : Computable₂ accept)
    (label : Vec n → ℕ) (hl : Computable label) :
    ∃ f : ℕ → ℕ →. Vec n, Partrec₂ f ∧
      (∀ z t x, x ∈ f z t → accept z x = true ∧ label x = t) ∧
      (∀ z t x, accept z x = true → label x = t → (f z t).Dom) := by
  let test (q : ℕ × ℕ) (x : Vec n) :=
    cond (accept q.1 x && decide (label x = q.2)) (some x) none
  let trial (q : ℕ × ℕ) (i : ℕ) :=
    (@Encodable.decode (Vec n) (inferInstance : Primcodable (Vec n)).toEncodable i).bind (test q)
  have ht : Computable₂ test :=
    (Primrec.and.to_comp.comp (hc.comp (fst.comp fst) snd)
      (Primrec.eq.decide.to_comp.comp (hl.comp snd) (snd.comp fst))).cond
        (option_some.comp snd) (const none)
  have h : Computable₂ trial := (Computable.bind_decode_iff (f := test)).mpr ht
  refine ⟨fun z t => Nat.rfindOpt (trial (z,t)),Partrec.rfindOpt h,?_,?_⟩
  · intro z t x hx
    obtain ⟨i,hi⟩ := Nat.rfindOpt_spec hx
    unfold trial at hi
    rw [Option.mem_def,Option.bind_eq_some_iff] at hi
    obtain ⟨y,_,hy⟩ := hi
    simp only [test,cond_eq_ite] at hy
    split at hy
    · rename_i hyes
      cases hy
      simpa only [Bool.and_eq_true,decide_eq_true_iff] using hyes
    · contradiction
  · intro z t x hx he
    let i := @Encodable.encode _ (inferInstance : Primcodable (Vec n)).toEncodable x
    exact Nat.rfindOpt_dom.mpr ⟨i,x,by simp [trial,i,test,hx,he]⟩

variable {B n : ℕ} {S : Set (Fin 2 → ℕ)} {a : Fin n}

/-- A single partial recursive inverse, uniform in both the coefficient
and the label. The graph identity applies also to nonpower coefficients. -/
theorem Marker.inverse (M : Marker S B n a) :
    ∃ f : ℕ → ℕ →. Vec n, Partrec₂ f ∧
      (∀ z t x, x ∈ f z t ↔ (M.form z).holds (rangeB B) x ∧ M.label x = t) ∧
      (∀ e t, (f (B ^ e) t).Dom ↔ pair e t ∈ S) := by
  obtain ⟨f,hf,hs,hh⟩ := Wiring.inverse M.accept M.test M.label M.decode
  have he (z t : ℕ) (x : Vec n) :
      x ∈ f z t ↔ (M.form z).holds (rangeB B) x ∧ M.label x = t := by
    constructor
    · intro hx
      obtain ⟨ha,hl⟩ := hs z t x hx
      exact ⟨(M.spec z x).mp ha,hl⟩
    · rintro ⟨hx,hl⟩
      obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp (hh z t x ((M.spec z x).mpr hx) hl)
      obtain ⟨ha,ht⟩ := hs z t y hy
      exact M.single z y x ((M.spec z y).mp ha) hx (ht.trans hl.symm) ▸ hy
  refine ⟨f,hf,he,fun e t => ?_⟩
  rw [Part.dom_iff_mem, M.hit]
  exact exists_congr (he _ _)

end FixedQuery.Wiring
