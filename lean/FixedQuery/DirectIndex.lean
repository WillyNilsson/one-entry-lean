import FixedQuery.DirectDecode

/-!
# Uniqueness of the extra digit

A power B^m belongs to the range of i B^i precisely when m = B^s + s.
The visible leading digit determines s. Thus the *membership* of one
auxiliary variable fixes a gap which was deliberately left undetermined
by the boundary equations.
-/

namespace FixedQuery.Direct
open Anchor Wiring

variable {B K z q h l D M m n r : ℕ} {b : Board h l} {e : Fin h}
  {g : Fin l → Atom (Fin h)} {c x : Fin (h+2) → ℕ}

theorem pure_iff (hB : 1 < B) :
    (∃ i, B ^ m = term B i) ↔ ∃ s, m = B ^ s + s := by
  constructor
  · rintro ⟨i,hi⟩
    unfold term at hi
    have ip : 0 < i := by
      have := Nat.pow_pos (n := m) (show 0 < B by omega)
      by_contra! h
      rw [show i = 0 by omega, zero_mul] at hi
      omega
    have le : i ≤ m := (Nat.pow_le_pow_iff_right hB).mp
      (hi.symm ▸ (Nat.le_mul_of_pos_left (B ^ i) ip))
    have he : B ^ (m - i) = i := by
      apply Nat.mul_right_cancel (Nat.pow_pos (n := i) (show 0 < B by omega))
      rw [← Nat.pow_add, Nat.sub_add_cancel le]
      exact hi
    exact ⟨m - i, by rw [he]; omega⟩
  · rintro ⟨s,rfl⟩
    exact ⟨B ^ s, by rw [term, Nat.pow_add, Nat.mul_comm]⟩

private theorem prefix_lt (hB : 1 < B) {u : Fin (n+1) → ℕ} (hm : StrictMono u)
    (hr : r < B ^ u 0) :
    mass B (fun i : Fin n => u i.castSucc) + r < B ^ u (Fin.last n) := by
  induction n generalizing r with
  | zero => simpa [mass] using hr
  | succ n ih =>
    have ht : B ^ u 0 + r < B ^ u (0 : Fin (n+1)).succ := by
      have p := Nat.pow_le_pow_right (show 0 < B by omega)
        (show u 0 + 1 ≤ u (0 : Fin (n+1)).succ from hm (Fin.succ_pos 0))
      rw [Nat.pow_succ] at p
      have := Nat.mul_le_mul_left (B ^ u 0) hB
      omega
    have h := ih (u := fun i => u i.succ)
      (fun _ _ h => hm (Fin.succ_lt_succ_iff.mpr h)) ht
    unfold mass at *
    rw [Fin.sum_univ_succ, Nat.add_comm (B ^ _), Nat.add_assoc]
    exact h

private theorem digit_iff (hB : 1 < B) {d N t : ℕ} (hlt : N + t < B ^ d) :
    (∃ i, B ^ (N + B ^ d + t) = term B i) ↔ d = N + t := by
  rw [pure_iff hB]
  constructor
  · rintro ⟨s,hs⟩
    have e : d = s := by
      have hb (j : ℕ) : B ^ j + B ^ j ≤ B ^ (j+1) := by
        rw [Nat.pow_succ]
        have := Nat.mul_le_mul_left (B ^ j) hB
        omega
      have hl := Nat.lt_pow_self (n := s) hB
      rcases lt_trichotomy d s with h | h | h
      · have := (hb d).trans (Nat.pow_le_pow_right (by omega : 0 < B) h)
        omega
      · exact h
      · have := (hb s).trans (Nat.pow_le_pow_right (by omega : 0 < B) h)
        omega
    rw [← e] at hs
    omega
  · intro he
    exact ⟨d, by omega⟩

def reach (v : Fin h → ℕ) := prefixOffsets v (Fin.last h)

def budget (B : ℕ) (v : Fin h → ℕ) := reach v + 4 * B ^ reach v

def lower (B : ℕ) (v : Fin h → ℕ) := mass B (shift (budget B v) (prefixOffsets v))

def height (B : ℕ) (v : Fin h → ℕ) (e : Fin h) := lower B v + v e

def gap (B : ℕ) (v : Fin h → ℕ) (e : Fin h) := height B v e - (budget B v + reach v)

theorem gap_pos (hB : 1 < B) (v : Fin h → ℕ) (i : Fin h) :
    budget B v + reach v < lower B v ∧ 0 < gap B v i := by
  have he : B ^ (budget B v + reach v) ≤ lower B v := by
    unfold lower mass
    rw [Fin.sum_univ_castSucc]
    exact Nat.le_add_left _ _
  have := Nat.lt_pow_self (n := budget B v + reach v) hB
  unfold gap height
  omega

theorem low_span (a : Layout K c) : span c = reach (wires c) := by
  have h := congrFun a.reencode (Fin.last h).castSucc
  rw [offsets, Fin.lastCases_castSucc] at h
  exact h.symm

private theorem low_eq (a : Layout K c) (hd : D = budget B (wires c)) :
    mass B (fun i : Fin (h+1) => shift D c i.castSucc) = lower B (wires c) := by
  unfold lower
  rw [hd]
  congr 1
  funext i
  have hc := congrFun a.reencode i.castSucc
  rw [offsets, Fin.lastCases_castSucc] at hc
  exact congrArg (budget B (wires c) + ·) hc.symm

theorem leading (hB : 1 < B) (d : Decoded B K M D x c)
    (hd : D = span c + 4 * B ^ span c) (i : Fin h) :
    (∃ k, B ^ (M + wires c i) = term B k) ↔
      D + top c = height B (wires c) i := by
  have hb : D = budget B (wires c) := by rw [hd, low_span d.toLayout]; rfl
  have hr : wires c i < B ^ shift D c 0 := by
    rw [shift, d.start, Nat.add_zero]
    have := d.toLayout.wire_lt i
    exact lt_trans (by omega) (Nat.lt_pow_self hB)
  have hl := prefix_lt hB (shift_mono d.ordered D) hr
  have hm : M = lower B (wires c) + B ^ (D + top c) := by
    rw [d.index, ← low_eq d.toLayout hb]
    exact Fin.sum_univ_castSucc (fun j => B ^ shift D c j)
  rw [low_eq d.toLayout hb] at hl
  rw [hm]
  exact digit_iff hB hl

end FixedQuery.Direct
