import FixedQuery.Wiring

/-!
# Linear observations of the digit frame

Order uses adjacent comparisons, so the number of row tests is finite
already before expansion into syntax. A valid reading gives the exact
difference of the main column and the sum of the digit powers.
-/

namespace FixedQuery.Wiring
open Anchor

variable {X : Type} {S : Set (X → ℕ)} {B h : ℕ} {a b c : X → Stop h}

theorem Seen.mass_span (ha : Seen S B a) : Span S (fun x => mass B (a x).2) :=
  Span.sum (f := fun i x => B ^ (a x).2 i) ha.digit

private theorem ordered_checks (ha : Seen S B a) :
    Checks S (fun x => StrictMono (fun i => B ^ (a x).2 i)) := by
  apply Checks.iff (Checks.all (P := fun (i : Fin (h+1)) x =>
    B ^ (a x).2 i.castSucc < B ^ (a x).2 i.succ)
    (fun i => Checks.lt (ha.digit i.castSucc) (ha.digit i.succ)))
  exact fun x => (Fin.strictMono_iff_lt_succ (f := fun i => B ^ (a x).2 i)).symm

private theorem reading_checks (ha : Seen S B a) :
    Checks S (fun x => Reading B (a x).1 (a x).2) := by
  apply Checks.iff ((ordered_checks ha).both ((Checks.lt ha.power (ha.digit 0)).both
    ((Checks.lt ha.mass_span (ha.main.add ha.power)).both
      (Checks.lt ha.main (ha.mass_span.add (ha.digit 0))))))
  intro x
  exact ⟨fun ⟨ho,ha,hl,hu⟩ => ⟨ho,ha,hl,hu⟩,
    fun r => ⟨r.ordered,r.above,r.lower,r.upper⟩⟩

private theorem window_checks (ha : Seen S B a) (hb : Seen S B b) :
    Checks S (fun x => Window B (a x).1 (a x).2 (b x).1) :=
  (Checks.lt ha.power (hb.power.scale B)).both (Checks.lt hb.power ((ha.digit 0).scale B))

theorem work_checks (ha : Seen S B a) (hb : Seen S B b) :
    Checks S (fun x => Work B (a x).1 (a x).2 (b x).1 (b x).2) :=
  ((window_checks ha hb).both (reading_checks hb)).iff
    (fun _ => ⟨fun w => ⟨w.1,w.2⟩,fun w => ⟨w.window,w.read⟩⟩)

private theorem anchor_checks (K : ℕ) (ha : Seen S B a) :
    Checks S (fun x => AnchorRows B K (a x).1 (a x).2) := by
  apply Checks.iff ((ordered_checks ha).both ((Checks.eq ha.mass_span ha.main).both
    (Checks.eq (ha.digit (Fin.last (h+1))) ((ha.digit (Fin.last h).castSucc).scale (B ^ K)))))
  intro x
  exact ⟨fun ⟨ho,ht,hg⟩ => ⟨ho,ht,hg⟩,fun r => ⟨r.ordered,r.total,r.gap⟩⟩

private theorem boundary_checks (hB : 1 < B)
    (ha : Seen S B a) (hb : Seen S B b) (hc : Seen S B c) :
    Checks S (fun x => Boundary B (a x).1 (a x).2 (b x).1 (c x).1 (b x).2 (c x).2) := by
  have he := Checks.eq hc.power (ha.digit 0)
  have hg := Checks.eq (hb.digit (Fin.last (h+1))) (hc.digit 0)
  have hr := Checks.eq (hb.mass_span.add hc.power) hb.main
  apply Checks.iff ((work_checks ha hb).both ((work_checks ha hc).both (he.both (hg.both hr))))
  intro x
  constructor
  · rintro ⟨p,w,e,g,r⟩
    refine ⟨p.window,w.window,p.read,w.read,e,g,?_⟩
    exact Nat.add_left_cancel (((p.read.split hB).1).trans r.symm)
  · intro t
    refine ⟨⟨t.pWindow,t.pRead⟩,⟨t.wWindow,t.wRead⟩,t.endEq,t.gapEq,?_⟩
    rw [← t.remEq]
    exact (t.pRead.split hB).1

theorem frame_checks (hB : 1 < B) (K : ℕ)
    (ha : Seen S B a) (hb : Seen S B b) (hc : Seen S B c) :
    Checks S (fun x => Frame.Rows B K
      (Frame.mk (a x).1 (a x).2 (b x).1 (c x).1 (b x).2 (c x).2)) :=
  (anchor_checks K ha).both ((window_checks ha ha).both
    ((reading_checks ha).both (boundary_checks hB ha hb hc)))

private theorem extra_of_span {P : X → Prop} {f : X → ℕ} (hf : Span S f) :
    Span (Extra S P) f :=
  .base ⟨_,_,Span.zero,hf,fun _ _ => Nat.add_zero _⟩

theorem readable {P : X → Prop} (hB : 1 < B) (ha : Seen S B a)
    (hr : ∀ x, P x → Reading B (a x).1 (a x).2) : Readable (Extra S P) B a where
  main := extra_of_span ha.main
  power := extra_of_span ha.power
  digit i := extra_of_span (ha.digit i)
  rem := .base ⟨_,_,ha.mass_span,ha.main,fun x hx =>
    (Nat.add_comm _ _).trans (((hr x hx).split hB).1)⟩

end FixedQuery.Wiring
