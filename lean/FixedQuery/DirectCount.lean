import FixedQuery.DirectMarker

/-!
# Finite solution counts beyond every computable bound

Look at all programs of code at most z on all arguments at most z.
The largest halting output (with zero as default) is finite. Adding z+1
makes the count positive and strictly increasing. Its strict lower cut
is computably enumerable, which is exactly what the direct single-entry
representation needs. Counting *all* raw solutions is essential here.
-/

namespace FixedQuery.Direct

open Nat.Partrec (Code)
open Computable Wiring Raw

namespace Counts

private noncomputable def value (e i : ℕ) : ℕ := by
  classical
  exact if h : ((Denumerable.ofNat Code e).eval i).Dom then
    ((Denumerable.ofNat Code e).eval i).get h else 0

private noncomputable def peak (z : ℕ) :=
  (Finset.range (z+1)).sup (fun e => (Finset.range (z+1)).sup (value e))

noncomputable def count (z : ℕ) := z + 1 + peak z

theorem positive (z : ℕ) : 0 < count z := by unfold count; omega

theorem increasing : StrictMono count := by
  intro z w hz
  have hn := Finset.range_mono (Nat.succ_le_succ hz.le)
  have he : peak z ≤ peak w :=
    Finset.sup_le fun _ h => Finset.le_sup_of_le (hn h) (Finset.sup_mono hn)
  unfold count
  omega

private theorem peak_ge {e i z y : ℕ} (he : e ≤ z) (hi : i ≤ z)
    (hy : y ∈ (Denumerable.ofNat Code e).eval i) : y ≤ peak z := by
  have hd := Part.dom_iff_mem.mpr ⟨_,hy⟩
  have hv : y = value e i := by
    rw [value, dif_pos hd]
    exact Part.mem_unique hy (Part.get_mem hd)
  rw [hv]
  exact Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr he))
    (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi)))

theorem dominates (f : ℕ → ℕ) (hf : Computable f) : ∃ k, ∀ z ≥ k, f z < count z := by
  obtain ⟨e,he⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf.partrec)
  refine ⟨Encodable.encode e,fun z hz => ?_⟩
  have hv : f z ∈ (Denumerable.ofNat Code (Encodable.encode e)).eval z := by
    rw [Denumerable.ofNat_encode,he]
    exact Part.mem_some_iff.mpr rfl
  have := peak_ge hz le_rfl hv
  unfold count
  omega

private def trial (a : Fin 2 → ℕ) (w : ℕ) : Bool :=
  let u := w.unpair.1.unpair
  let v := w.unpair.2.unpair
  decide (a 1 ≤ a 0) || (decide (u.1 ≤ a 0) && (decide (u.2 ≤ a 0) &&
    (decide (a 1 ≤ a 0 + v.2) &&
      decide (Code.evaln v.1 (Denumerable.ofNat Code u.1) u.2 = some v.2))))

private theorem trial_comp : Computable₂ trial := by
  apply Computable₂.mk
  have ht : Computable fun t : (Fin 2 → ℕ) × ℕ => t.1 1 := fin_app.comp fst (const 1)
  have hz : Computable fun t : (Fin 2 → ℕ) × ℕ => t.1 0 := fin_app.comp fst (const 0)
  have hu : Computable fun t : (Fin 2 → ℕ) × ℕ => t.2.unpair.1.unpair :=
    unpair.comp (fst.comp (unpair.comp snd))
  have hv : Computable fun t : (Fin 2 → ℕ) × ℕ => t.2.unpair.2.unpair :=
    unpair.comp (snd.comp (unpair.comp snd))
  have hc := (Primrec.ofNat Code).to_comp.comp (fst.comp hu)
  have hb := Code.primrec_evaln.to_comp.comp (((fst.comp hv).pair hc).pair (snd.comp hu))
  have hl := Primrec.nat_le.decide.to_comp
  exact Primrec.or.to_comp.comp (hl.comp ht hz)
    (Primrec.and.to_comp.comp (hl.comp (fst.comp hu) hz)
    (Primrec.and.to_comp.comp (hl.comp (snd.comp hu) hz)
    (Primrec.and.to_comp.comp (hl.comp ht (Primrec.nat_add.to_comp.comp hz (snd.comp hv)))
      (Primrec.eq.decide.to_comp.comp hb (option_some.comp (snd.comp hv))))))

private theorem trial_iff (a : Fin 2 → ℕ) :
    a 1 < count (a 0) ↔ ∃ w, trial a w = true := by
  simp only [trial,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_iff,count]
  constructor
  · intro h
    by_cases h₀ : a 1 ≤ a 0
    · exact ⟨0,Or.inl h₀⟩
    have hu : a 1 - (a 0 + 1) < peak (a 0) := by omega
    rw [peak,Finset.lt_sup_iff] at hu
    obtain ⟨e,he,hu⟩ := hu
    rw [Finset.lt_sup_iff] at hu
    obtain ⟨i,hi,hu⟩ := hu
    rw [Finset.mem_range,Nat.lt_succ_iff] at he hi
    unfold value at hu
    split at hu
    · rename_i hd
      obtain ⟨k,hk⟩ := Code.evaln_complete.mp (Part.get_mem hd)
      let y := ((Denumerable.ofNat Code e).eval i).get hd
      refine ⟨Nat.pair (Nat.pair e i) (Nat.pair k y),Or.inr ?_⟩
      simp only [Nat.unpair_pair]
      exact ⟨he,hi,by unfold y; omega,hk⟩
    · omega
  · rintro ⟨w,h|⟨he,hi,ht,hv⟩⟩
    · omega
    · have h := peak_ge he hi (Code.evaln_sound hv)
      omega

def cut : Set (Fin 2 → ℕ) := {a | a 1 < count (a 0)}

theorem enumerable : REPred (fun a => a ∈ cut) := by
  let test (a : Fin 2 → ℕ) (w : ℕ) := cond (trial a w) (some 0) none
  have hc : Computable₂ test :=
    Computable.cond trial_comp (const (some 0)) (const none)
  apply (Partrec.rfindOpt hc).dom_re.of_eq
  intro a
  change _ ↔ a 1 < count (a 0)
  rw [Nat.rfindOpt_dom,trial_iff]
  apply exists_congr
  intro w
  unfold test
  cases trial a w <;> simp

end Counts

/-- For every base, a single changing matrix entry produces nonempty finite
solution sets. Their exact counts are the same in all bases and eventually
exceed each total computable function, even though the row type and all
other matrix entries are fixed at that base. -/
theorem finite_counts :
    ∃ (C : ℕ → ℕ) (n : ℕ) (a : Fin n), (∀ z, 0 < C z) ∧ StrictMono C ∧
      (∀ f : ℕ → ℕ, Computable f → ∃ k, ∀ z ≥ k, f z < C z) ∧
      ∀ B : ℕ, 1 < B → ∃ (m : ℕ) (A : ℕ → Fin (m+1) → Fin n → ℤ)
        (s : Fin (m+1) → Bool), SingleEntry a A s ∧
        ∀ z, Finite {x : Vec n // Solves B A s z x} ∧
          Nat.card {x : Vec n // Solves B A s z x} = C z := by
  obtain ⟨h,l,hf⟩ := universal Counts.cut Counts.enumerable
  refine ⟨Counts.count,width h l,pivotD,Counts.positive,Counts.increasing,
    Counts.dominates,fun B hB => ?_⟩
  obtain ⟨M⟩ := hf B hB
  obtain ⟨m,A,s,entry,eq⟩ := M.matrix
  refine ⟨m,A,s,entry,fun z => ?_⟩
  have lab (t : ℕ) :
      t < Counts.count z ↔ ∃ x, Solves B A s z x ∧ M.label x = t := by
    have hh := M.hit z t
    change (pair z t 1 < Counts.count (pair z t 0)) ↔ _ at hh
    simp only [pair_zero,pair_one,eq] at hh
    exact hh
  let T := {x : Vec (width h l) // Solves B A s z x}
  let f : T → Fin (Counts.count z) :=
    fun x => ⟨M.label x.val,(lab _).mpr ⟨x.val,x.property,rfl⟩⟩
  have inj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (M.single z _ _ ((eq z _).mpr x.property) ((eq z _).mpr y.property)
      (congrArg Fin.val he))
  have onto : Function.Surjective f := by
    intro t
    obtain ⟨x,hx,he⟩ := (lab t.val).mp t.isLt
    exact ⟨⟨x,hx⟩,Fin.ext he⟩
  let e := Equiv.ofBijective f ⟨inj,onto⟩
  exact ⟨Finite.of_equiv _ e.symm,(Nat.card_congr e).trans (Nat.card_fin _)⟩

end FixedQuery.Direct
