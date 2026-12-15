import FixedQuery.DirectIndex
import FixedQuery.DirectBounds
import FixedQuery.DirectUnique

/-!
# Exact realization with a single direct coefficient

Every satisfying assignment on the network extends in exactly one way
to all index blocks and the additional recurrence coordinate. Its direct
coefficient is the designated wire itself, including when that wire is zero.
-/

namespace FixedQuery.Direct
open Anchor Wiring

variable {B z q q' h l : ℕ} {e : Fin h} {g : Fin l → Atom (Fin h)}
  {b b' : Board h l}

def home (B : ℕ) (e : Fin h) (v : Fin h → ℕ) : Stop h :=
  let c := offsets (gap B v e) v
  let D := budget B v
  let M := mass B (shift D c)
  (M, shift (M + D) c)

/-- The pivot's membership fixes the final gap, hence also the anchor. -/
theorem Valid.recover (a : Valid B z e g b q) (hB : 1 < B) :
    b root = home B e (values b) := by
  obtain ⟨K,D,c,d,hd,_,_⟩ := a.2.1.decode hB
  have hm := (d.wire_move hB (a.2.1.work root) (a.2.1.work mark) e).mp a.2.2.1.1
  have hq := a.2.2.2.1
  rw [a.2.2.2.2.1, hm] at hq
  have hh := (leading hB d hd e).mp hq
  have hv : values b = wires c := by rw [values, d.digits, wires_shift]
  have hw := low_span d.toLayout
  have hb : budget B (wires c) = D := by rw [budget, ← hw, hd]
  have hk : gap B (wires c) e = K := by
    have hg : top c = span c + K := d.gap
    rw [gap, ← hh, hb, ← hw]
    omega
  rw [hv, home]
  rw [hk, hb, d.toLayout.reencode, ← d.index]
  exact Prod.ext rfl d.digits

theorem Valid.unique (a : Valid B z e g b q) (hB : 1 < B) (a' : Valid B z e g b' q')
    (same : values b = values b') : b = b' ∧ q = q' :=
  a.unique_of_root hB a' (by rw [a.recover hB, a'.recover hB, same])

private def join (r p w m : Stop h) (s : Fin l → Fin 7 → Stop h) : Board h l :=
  Sum.elim (fun a => if a.1 then (if a.2 then m else w) else (if a.2 then p else r))
    (fun a => s a.1 a.2)

private theorem local_data {K M D : ℕ} {c x : Fin (h+2) → ℕ} (hB : 1 < B)
    (d : Decoded B K M D x c) (hd : D = span c + 4 * B ^ span c)
    (he : z = wires c e) (hg : ∀ i, (g i).Holds (wires c))
    (hh : D + top c = height B (wires c) e) :
    ∃ b q, Valid B z e g b q ∧ values b = wires c := by
  have hs : span c < B ^ span c := Nat.lt_pow_self hB
  have hr : B ^ span c + 2 * (span c + 1) < D := by omega
  let p := M + 4 * B ^ span c
  let w := M + D
  let m := M + wires c e
  let y (j : ℕ) := shift (j + D) c
  have a : Work B M x M x :=
    (d.work_iff hB).mpr ⟨⟨by omega,by omega⟩,by omega,d.digits⟩
  have ap : Work B M x p (y p) :=
    (d.work_iff hB).mpr ⟨by unfold p; omega,by omega,rfl⟩
  have aw : Work B M x w (y w) :=
    (d.work_iff hB).mpr ⟨by unfold w; omega,by omega,rfl⟩
  have am : Work B M x m (y m) :=
    (d.work_iff hB).mpr ⟨by have := d.toLayout.wire_lt e; unfold m; omega,by omega,rfl⟩
  have hw : w = p + span c := by unfold p w; omega
  have gate (i : Fin l) := ((gate_iff_room hB d hr (g i)).mpr (hg i)).exists
  choose s ht using gate
  let b := join (M,x) (p,y p) (w,y w) (m,y m) s
  have hb : Base B b := by
    refine ⟨?_,(d.anchor hB).total,?_,?_,?_⟩
    · intro j
      rcases j with ⟨_ | _, _ | _⟩ | ⟨i,j⟩
      · exact a
      · exact ap
      · exact aw
      · exact am
      · exact (ht i).1 j
    · change B ^ w = B ^ x 0
      rw [d.digits, shift, d.start, Nat.add_zero]
    · change B ^ y p (Fin.last h).castSucc = B ^ y w 0
      apply (Nat.pow_right_inj hB).mpr
      simp only [y, shift, d.start]
      unfold span at hw
      omega
    · change mass B (y p) + 4 * B ^ w = term B p
      have hp : remainder B p (y p) = 4 * B ^ w := by
        rw [d.remainder_eq hB ap.window ap.read, hw, Nat.pow_add B p (span c),
          Nat.mul_comm (B ^ p), ← Nat.mul_assoc]
        unfold p
        rw [Nat.add_sub_cancel_left]
      rw [← hp]
      exact (ap.read.split hB).1
  have test : Test B e g b :=
    ⟨(d.wire_move hB a am e).mpr rfl, fun i => (ht i).2⟩
  have coeff : Coeff B z (B ^ m) b := by
    refine ⟨(leading hB d hd e).mpr hh,rfl,?_⟩
    change z * B ^ m = remainder B m (y m)
    rw [d.remainder_eq hB am.window am.read, show m-M = z by unfold m; omega]
  exact ⟨b, B ^ m, ⟨hb.bounds hB, hb, test, coeff⟩,
    show wires x = wires c by rw [d.digits, wires_shift]⟩

theorem extend (hB : 1 < B) {v : Fin h → ℕ} (he : z = v e)
    (hg : ∀ i, (g i).Holds v) : ∃ b q, Valid B z e g b q ∧ values b = v := by
  let K := gap B v e
  let c := offsets K v
  let D := budget B v
  let M := mass B (shift D c)
  obtain ⟨hn,hk⟩ := gap_pos hB v e
  have hc : Layout K c := offsets_layout hk v
  have d : Decoded B K M D (shift (M+D) c) c := ⟨hc,rfl,rfl⟩
  have hv : wires c = v := wires_offsets K v
  have hw : span c = reach v := (low_span hc).trans (congrArg reach hv)
  have hd : D = span c + 4 * B ^ span c := by rw [hw]; rfl
  have ht : D + top c = height B (wires c) e := by
    have ht : top c = span c + K := hc.gap
    rw [hv,ht,hw]
    unfold D K gap height
    omega
  have h := local_data (e := e) (g := g) (z := z) hB d hd (by rw [hv,he])
    (by rw [hv]; exact hg) ht
  rwa [hv] at h

end FixedQuery.Direct
