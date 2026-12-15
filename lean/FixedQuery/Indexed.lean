import FixedQuery.EvalRows
import FixedQuery.Board

/-!
# Numbering the raw pins

The same bijection numbers the system, the varying coefficient, and the two
coordinates for reading the label. The arity depends only on the network.
The formula at every coefficient is literally the fixed positive system
conjoined with the one marked equation.
-/

namespace FixedQuery.Wiring
open Raw Numerical Anchor

variable {B K h l n : ℕ}

def OneRow (B : ℕ) (a : Fin n) (form : ℕ → Raw.Form (Fin n)) : Prop :=
  ∃ (F : Raw.Form (Fin n)) (u v : Raw.Term (Fin n)),
    Positive F ∧ Hom u ∧ Hom v ∧ form = markedForm F u v a ∧
    ∀ z x, (form z).holds (rangeB B) x ↔
      F.holds (rangeB B) x ∧ z * x a + u.val x = v.val x

theorem OneRow.positive {a : Fin n} {form : ℕ → Raw.Form (Fin n)}
    (p : OneRow B a form) (z : ℕ) : Positive (form z) := by
  obtain ⟨_,_,_,hf,hu,hv,rfl,_⟩ := p
  exact .both hf (.eq (.add ((Hom.var a).repeatTerm z) hu) hv)

noncomputable def flat (B : ℕ) (b : Board h l) : Raw.Vec (Fintype.card (Pin h l)) :=
  packed B address b ∘ (Fintype.equivFin (Pin h l)).symm

noncomputable def pivot : Fin (Fintype.card (Pin h l)) :=
  (Fintype.equivFin (Pin h l)) ((root,none),true)

theorem flat_pin (B : ℕ) (b : Board h l) (i : Pin h l) :
    flat B b (Fintype.equivFin (Pin h l) i) = packed B address b i := by
  simp only [flat, Function.comp_apply, Equiv.symm_apply_apply]

theorem flat_pivot (B : ℕ) (b : Board h l) :
    flat B b pivot = term B (b root).1 := by
  rw [pivot, flat_pin]
  rfl

theorem flat_bounds (hB : 1 < B) (hK : 2 ≤ K) {b : Board h l} (a : Base B K b)
    (t : Fin h) (i : Fin (Fintype.card (Pin h l))) :
    ∃ k, values b t ≤ k ∧ k ≤ 3 * (b root).1 ∧ flat B b i = term B k :=
  a.pin_bounds hB hK t ((Fintype.equivFin (Pin h l)).symm i)

theorem flat_iff (B : ℕ) (x : Raw.Vec (Fintype.card (Pin h l))) (b : Board h l) :
    x ∘ Fintype.equivFin (Pin h l) = packed B address b ↔ x = flat B b := by
  constructor
  · intro eq
    funext j
    obtain ⟨i,rfl⟩ := (Fintype.equivFin (Pin h l)).surjective j
    rw [flat_pin]
    exact congrFun eq i
  · rintro rfl
    exact funext (flat_pin B b)

theorem flat_label (hB : 1 < B) (t : Fin h) :
    ∃ d : Raw.Vec (Fintype.card (Pin h l)) → ℕ, Computable d ∧
      ∀ b : Board h l, d (flat B b) = values b t := by
  let e := Fintype.equivFin (Pin h l)
  obtain ⟨d,hd,he⟩ := gapDecoder hB
    (e ((root, some t.castSucc.castSucc),true)) (e ((root, some t.succ.castSucc),true))
  refine ⟨d,hd,fun b => he (flat B b) ((b root).2 t.castSucc.castSucc)
    ((b root).2 t.succ.castSucc) ?_ ?_⟩
  · exact flat_pin B b _
  · exact flat_pin B b _

theorem indexed (hB : 1 < B) (t : Fin h) (H : ℕ → Board h l → Prop)
    (F : Raw.Form (Pin h l)) (u v : Raw.Term (Pin h l))
    (hf : Positive F) (hu : Hom u) (hv : Hom v)
    (he : ∀ z y, (F.holds (fun t => ∃ k, t = term B k) y ∧
      z * y ((root,none),true) + u.val y = v.val y) ↔
      ∃ b, y = packed B address b ∧ H z b) :
    ∃ (form : ℕ → Raw.Form (Fin (Fintype.card (Pin h l))))
      (accept : ℕ → Raw.Vec (Fintype.card (Pin h l)) → Bool)
      (label : Raw.Vec (Fintype.card (Pin h l)) → ℕ),
      Computable₂ accept ∧ Computable label ∧
      (∀ z x, accept z x = true ↔ (form z).holds (rangeB B) x) ∧
      (∀ z x, (form z).holds (rangeB B) x ↔ ∃ b, x = flat B b ∧ H z b) ∧
      (∀ b, label (flat B b) = values b t) ∧ OneRow B pivot form := by
  classical
  let e := Fintype.equivFin (Pin h l)
  obtain ⟨d,hd,heq⟩ := flat_label (l := l) hB t
  have hp := marked_primrec hB (F.ren e) (u.ren e) (v.ren e) pivot
  refine ⟨markedForm (F.ren e) (u.ren e) (v.ren e) pivot, _, d,
    hp.decide.to_comp, hd, fun _ _ => decide_eq_true_iff, ?_, heq,
    ⟨_,_,_,hf.ren e,hu.ren e,hv.ren e,rfl,markedForm_iff _ _ _ _⟩⟩
  intro z x
  rw [markedForm_iff, form_ren, term_ren, term_ren]
  exact (he z (x ∘ e)).trans
    (exists_congr fun b => and_congr_left' (flat_iff B x b))

end FixedQuery.Wiring
