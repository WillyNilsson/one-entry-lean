import FixedQuery.DirectDecode

/-!
# Uniqueness of the direct system from the anchor

Use the decoding of the first board for every block of both boards.
The right boundary is read from the anchor and the left boundary from
the right boundary. No prior choice of the top gap is needed.
-/

namespace FixedQuery.Direct
open Anchor Wiring

theorem Valid.unique_of_root {B z h l : ℕ} {e : Fin h} {g : Fin l → Atom (Fin h)}
    {b b' : Board h l} {q q' : ℕ} (a : Valid B z e g b q) (hB : 1 < B)
    (a' : Valid B z e g b' q') (hr : b root = b' root) : b = b' ∧ q = q' := by
  obtain ⟨K,D,c,d,hd,_,_⟩ := a.2.1.decode hB
  have room : B ^ span c + 2 * (span c + 1) < D := by
    have := Nat.lt_pow_self (n := span c) hB
    omega
  have w := a.2.1.work
  have w' := a'.2.1.work
  rw [← hr] at w'
  have eq (p : Place l) (main : (b p).1 = (b' p).1) : b p = b' p := by
    apply Prod.ext main
    rw [((d.work_iff hB).mp (w p)).2.2, ((d.work_iff hB).mp (w' p)).2.2, main]
  have er : b right = b' right := by
    apply eq
    apply (Nat.pow_right_inj hB).mp
    rw [a.2.1.2.2.1, a'.2.1.2.2.1, hr]
  have el : b left = b' left := by
    apply eq
    have h := a.2.1.2.2.2.1
    rw [er, ← a'.2.1.2.2.2.1, Nat.pow_right_inj hB,
      ((d.work_iff hB).mp (w left)).2.2, ((d.work_iff hB).mp (w' left)).2.2] at h
    simp only [shift] at h
    omega
  have em : b mark = b' mark := by
    apply eq
    have hm := a'.2.2.1.1
    unfold move at hm
    rw [← hr] at hm
    exact ((d.wire_move hB (w root) (w mark) e).mp a.2.2.1.1).trans
      ((d.wire_move hB (w root) (w' mark) e).mp hm).symm
  refine ⟨?_, by rw [a.2.2.2.2.1, a'.2.2.2.2.1, em]⟩
  funext p
  rcases p with ⟨_ | _, _ | _⟩ | ⟨i,j⟩
  · exact hr
  · exact el
  · exact er
  · exact em
  have test := a'.2.2.1.2 i
  rw [← hr] at test
  have holds := gate_sound_room hB d (by omega) (g i)
    (s := fun k => b (port i k)) (fun k => w (port i k)) (a.2.2.1.2 i)
  have gates := (gate_iff_room hB d room (g i)).mpr holds
  exact congrFun (gates.unique (y₁ := fun k => b (port i k)) (y₂ := fun k => b' (port i k))
    ⟨fun k => w (port i k),a.2.2.1.2 i⟩ ⟨fun k => w' (port i k),test⟩) j

end FixedQuery.Direct
