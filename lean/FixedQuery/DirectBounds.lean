import FixedQuery.DirectDecode

/-!
# Soundness and growth of the direct coefficient system

No common final gap is assumed. The free gap is recovered along with
the rest of the digits from the main index. The boundary budget alone
suffices to place all the board pins in the required index window.
-/

namespace FixedQuery.Direct
open Anchor Wiring

variable {B z q q' h l : ℕ} {b b' : Board h l} {e : Fin h} {g : Fin l → Atom (Fin h)}

theorem Valid.sound (a : Valid B z e g b q) (hB : 1 < B) :
    z = values b e ∧ ∀ i, (g i).Holds (values b) := by
  obtain ⟨_,base,tests,coeff⟩ := a
  obtain ⟨K,D,c,d,_,_,_⟩ := base.decode hB
  have hw := base.work mark
  have hm := (d.wire_move hB (base.work root) hw e).mp tests.1
  have hv : values b = wires c := by rw [values, d.digits, wires_shift]
  rw [hv]
  constructor
  · have eq := coeff.2.2
    rw [coeff.2.1, d.remainder_eq hB hw.window hw.read, hm,
      Nat.add_sub_cancel_left] at eq
    exact Nat.mul_right_cancel (Nat.pow_pos (by omega)) eq
  · intro i
    exact gate_sound_room hB d ((d.work_iff hB).mp hw).2.1 (g i)
      (s := fun j => b (port i j)) (fun j => base.work (port i j)) (tests.2 i)

theorem Valid.same (a : Valid B z e g b q) (hB : 1 < B) (a' : Valid B z e g b' q')
    (same : term B (b root).1 = term B (b' root).1) : values b = values b' := by
  have he := (a.2.1.2.1.trans same).trans a'.2.1.2.1.symm
  have eq := (leading_unique hB
    ((powers_mono_iff hB _).mp (a.2.1.work root).read.ordered)
    ((powers_mono_iff hB _).mp (a'.2.1.work root).read.ordered)
    (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) he).1
  exact congrArg wires eq

private theorem Base.interval (a : Base B b) (hB : 1 < B) (j : Addr h l) :
    3 ≤ address b j ∧ address b j ≤ 3 * (b root).1 ∧
    ∀ t, values b t ≤ address b j - 1 := by
  rcases j with ⟨p,j⟩
  obtain ⟨K,D,c,d,hd,_,_⟩ := a.decode hB
  have gap : top c = span c + K := d.gap
  have hp : 0 < B ^ span c := Nat.pow_pos (by omega)
  have hn := d.index_bound hB
  obtain ⟨⟨hl,hu⟩,_,he⟩ := (d.work_iff hB).mp (a.work p)
  have hv : values b = wires c := by rw [values, d.digits, wires_shift]
  rw [hv]
  have low : 3 ≤ address b (p,j) ∧ (b root).1 ≤ address b (p,j) ∧
      address b (p,j) ≤ 3 * (b root).1 := by
    rcases j with _ | j
    · simp only [address]
      omega
    · have eq : (b p).2 j = (b p).1 + D + c j := congrFun he j
      have hh : c j ≤ top c := d.ordered.monotone (Fin.le_last _)
      simp only [address]
      omega
  refine ⟨low.1, low.2.2, fun t => ?_⟩
  have := d.toLayout.wire_lt t
  omega

theorem Base.bounds (a : Base B b) (hB : 1 < B) (j : Addr h l) : 3 ≤ address b j :=
  (a.interval hB j).1

theorem Valid.bounds (a : Valid B z e g b q) (hB : 1 < B) (t : Fin h) (j : Addr h l) :
    3 ≤ address b j ∧ values b t ≤ address b j - 1 ∧ address b j ≤ 3 * (b root).1 := by
  obtain ⟨hl,hu,h⟩ := a.2.1.interval hB j
  exact ⟨hl,h t,hu⟩

theorem Valid.pin_bound (a : Valid B z e g b q) (hB : 1 < B) (t : Fin h) (j : Pin h l) :
    ∃ k, values b t ≤ k ∧ k ≤ 3 * (b root).1 ∧ packed B address b j = term B k := by
  obtain ⟨_,hg,hu⟩ := a.bounds hB t j.1
  unfold packed
  split
  · exact ⟨_,by omega,hu,rfl⟩
  · exact ⟨_,hg,by omega,rfl⟩

/-- If a recurrence value is exactly a power at the mark, its index is
at most the marking position and strictly greater than half that position.
This controls the single extra column without decoding the highest digit. -/
theorem Valid.q_bound (a : Valid B z e g b q) (hB : 1 < B) (t : Fin h) :
    ∃ k, values b t ≤ k ∧ k ≤ 3 * (b root).1 ∧ q = term B k := by
  obtain ⟨k, hk⟩ := a.2.2.2.1
  have eq : k * B ^ k = B ^ (b mark).1 := hk.symm.trans a.2.2.2.2.1
  have positive : 0 < k := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, Nat.zero_mul] at eq
    exact (Nat.ne_of_gt (Nat.pow_pos (by omega))) eq.symm)
  have above : (b mark).1 < k+k := by
    apply (Nat.pow_lt_pow_iff_right hB).mp
    rw [← eq, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self hB) (Nat.pow_pos (by omega))
  have below : k ≤ (b mark).1 := by
    apply (Nat.pow_le_pow_iff_right hB).mp
    rw [← eq]
    exact Nat.le_mul_of_pos_left _ positive
  obtain ⟨K,D,c,d,hd,_,_⟩ := a.2.1.decode hB
  have hn := d.index_bound hB
  have gap : top c = span c + K := d.gap
  have hs := d.toLayout.wire_lt t
  have hw := ((d.work_iff hB).mp (a.2.1.work mark)).1
  rw [values, d.digits, wires_shift]
  exact ⟨k, by omega, by omega, hk⟩

end FixedQuery.Direct
