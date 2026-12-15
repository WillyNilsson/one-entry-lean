import FixedQuery.Direct

/-! The free top gap is determined later by a recurrence membership condition.
The other boundary equations fix the same work budget for every top gap. -/

namespace FixedQuery.Direct
open Anchor Wiring

variable {B K z q h l : ℕ} {b : Board h l}

def Valid (B z : ℕ) (e : Fin h) (g : Fin l → Atom (Fin h)) (b : Board h l) (q : ℕ) : Prop :=
  (∀ j, 3 ≤ address b j) ∧ Base B b ∧ Test B e g b ∧ Coeff B z q b

theorem Base.decode (a : Base B b) (hB : 1 < B) :
    ∃ K D c, Decoded B K (b root).1 D (b root).2 c ∧
      D = span c + 4 * B ^ span c ∧
      (b left).1 = (b root).1 + 4 * B ^ span c ∧
      (b right).1 = (b root).1 + D := by
  let K := top (b root).2 - span (b root).2
  have ha : AnchorRows B K (b root).1 (b root).2 := by
    refine ⟨(a.work root).read.ordered,a.2.1,?_⟩
    rw [← Nat.pow_add, Nat.pow_right_inj hB]
    have hm := (powers_mono_iff hB _).mp (a.work root).read.ordered
    exact (Nat.sub_add_cancel (hm (Fin.castSucc_lt_last (Fin.last h))).le).symm
  obtain ⟨D,c,d⟩ := Anchor.decode hB ha
  have w := a.work right
  have p := a.work left
  obtain ⟨_,_,endEq,gapEq,remEq⟩ := a
  have hw := (Nat.pow_right_inj hB).mp endEq
  simp only [d.digits,shift,d.start,Nat.add_zero] at hw
  have hg := (Nat.pow_right_inj hB).mp gapEq
  simp only [((d.work_iff hB).mp p).2.2, ((d.work_iff hB).mp w).2.2,
    shift, d.start, Nat.add_zero] at hg
  have hpw : (b right).1 = (b left).1 + span c := by unfold span; omega
  have hr : remainder B (b left).1 (b left).2 = 4 * B ^ (b right).1 :=
    Nat.add_left_cancel (((p.read.split hB).1).trans remEq.symm)
  rw [d.remainder_eq hB p.window p.read, hpw, Nat.pow_add, Nat.mul_comm (B ^ (b left).1),
    ← Nat.mul_assoc] at hr
  have hp := Nat.mul_right_cancel (Nat.pow_pos (by omega)) hr
  have hn := ((d.window_iff hB).mp p.window).1
  exact ⟨K,D,c,d,by omega,by omega,hw⟩

end FixedQuery.Direct
