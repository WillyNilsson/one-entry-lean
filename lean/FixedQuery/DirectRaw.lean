import FixedQuery.Indexed
import FixedQuery.Direct

/-!
# A single coefficient on a single new recurrence variable

The coordinate carrying the changing coefficient is separate from the
anchor. All other terms in its equation use only old board coordinates.
Hence in matrix notation the varying entry is exactly z. In particular
there is no shift or second occurrence from clearing a difference.
-/

namespace FixedQuery.Direct
open Anchor Wiring Raw Numerical

variable {B h l : ℕ} {P Q : Board h l → Prop}

/-- Place the extra variable in the unique empty slot. -/
abbrev width (h l : ℕ) := Fintype.card (Option (Pin h l))

noncomputable def number : Option (Pin h l) ≃ Fin (width h l) :=
  Fintype.equivFin (Option (Pin h l))

noncomputable def namedPin (i : Pin h l) : Fin (width h l) := number (some i)

noncomputable def pivotD : Fin (width h l) := number none

noncomputable def anchorD : Fin (width h l) := namedPin ((root,none),true)

theorem named_ne (i : Pin h l) : namedPin i ≠ pivotD := by
  intro eq
  have he : some i = none := number.injective eq
  cases he

noncomputable def record (B : ℕ) (b : Board h l) (q : ℕ) : Raw.Vec (width h l) :=
  fun i => Option.elim (number.symm i) q (packed B address b)

theorem record_pivot (B : ℕ) (b : Board h l) (q : ℕ) :
    record B b q pivotD = q := by
  simp only [record, pivotD, Equiv.symm_apply_apply]
  rfl

theorem record_pin (B : ℕ) (b : Board h l) (q : ℕ) (i : Pin h l) :
    record B b q (namedPin i) = packed B address b i := by
  simp only [record, namedPin, Equiv.symm_apply_apply]
  rfl

theorem record_anchor (B : ℕ) (b : Board h l) (q : ℕ) :
    record B b q anchorD = term B (b root).1 := record_pin B b q _

theorem record_cases (B : ℕ) (b : Board h l) (q : ℕ) (i : Fin (width h l)) :
    record B b q i = q ∨ ∃ j, record B b q i = packed B address b j := by
  obtain ⟨_ | j,rfl⟩ := number.surjective i
  · exact .inl (record_pivot B b q)
  · exact .inr ⟨j,record_pin B b q j⟩

theorem record_eq (B : ℕ) (x : Raw.Vec (width h l)) (b : Board h l)
    (hx : x ∘ namedPin = packed B address b) : x = record B b (x pivotD) := by
  funext i
  obtain ⟨_ | j,rfl⟩ := number.surjective i
  · exact (record_pivot _ _ _).symm
  · exact (congrFun hx j).trans (record_pin _ _ _ j).symm

theorem record_label (hB : 1 < B) (t : Fin h) :
    ∃ d : Raw.Vec (width h l) → ℕ, Computable d ∧
      ∀ (b : Board h l) q, d (record B b q) = values b t := by
  obtain ⟨d,hd,he⟩ := gapDecoder hB
    (namedPin (l := l) ((root, some t.castSucc.castSucc),true))
    (namedPin ((root, some t.succ.castSucc),true))
  refine ⟨d,hd,fun b q => he (record B b q) ((b root).2 t.castSucc.castSucc)
    ((b root).2 t.succ.castSucc) ?_ ?_⟩
  · exact record_pin B b q _
  · exact record_pin B b q _

/-- The non-varying terms are renamed from the old pin set, whose image
misses the new pivot. This is stronger than a single marked row. -/
def Bare (B : ℕ) (form : ℕ → Raw.Form (Fin (width h l))) : Prop :=
  ∃ (F : Raw.Form (Fin (width h l))) (u v : Raw.Term (Pin h l)),
    Positive F ∧ Hom u ∧ Hom v ∧
    form = markedForm F (u.ren namedPin) (v.ren namedPin) pivotD ∧
    ∀ z x, (form z).holds (rangeB B) x ↔
      F.holds (rangeB B) x ∧ z * x pivotD + u.val (x ∘ namedPin) = v.val (x ∘ namedPin)

theorem Bare.oneRow {form : ℕ → Raw.Form (Fin (width h l))} (p : Bare B form) :
    OneRow B pivotD form := by
  obtain ⟨F,u,v,hf,hu,hv,rfl,_⟩ := p
  exact ⟨_,_,_,hf,hu.ren namedPin,hv.ren namedPin,rfl,markedForm_iff _ _ _ _⟩

private theorem fixed_board (hB : 1 < B) (hp : Checks (Basic B address) P)
    (hq : Checks (Extra (Basic B address) P) Q) :
    ∃ F : Raw.Form (Pin h l), Positive F ∧ ∀ y, F.holds (rangeB B) y ↔
      ∃ b, y = packed B address b ∧ (∀ j, 3 ≤ address b j) ∧ P b ∧ Q b := by
  have base := signed_basic B (address (h := h) (l := l))
  obtain ⟨A,hA,a⟩ := adjacent_block hB address (onto (h := h) (l := l))
  obtain ⟨F,hF,f⟩ := compiled (rangeB B) base hp
  obtain ⟨G,hG,g⟩ := compiled (rangeB B) (signed_extra base) hq
  have adj (y : Pin h l → ℕ) : A.holds (rangeB B) y ↔
      ∃ b, y = packed B address b ∧ ∀ j, 3 ≤ address b j := a y
  refine ⟨_, .both hA (.both hF hG), fun y => ?_⟩
  rw [Form.holds, Form.holds, adj]
  constructor
  · rintro ⟨⟨b,rfl,hb⟩,hf,hg⟩
    have pb := (f b hb).mp hf
    exact ⟨b,rfl,hb,pb,(g b ⟨hb,pb⟩).mp hg⟩
  · rintro ⟨b,rfl,hb,pb,qb⟩
    exact ⟨⟨b,rfl,hb⟩,(f b hb).mpr pb,(g b ⟨hb,pb⟩).mpr qb⟩

private theorem direct_rows (hB : 1 < B) (hp : Checks (Basic B address) P)
    (hq : Checks (Extra (Basic B address) P) Q)
    (hw : ∀ b, P b → Work B (b root).1 (b root).2 (b mark).1 (b mark).2) :
    ∃ (F : Raw.Form (Fin (width h l))) (u v : Raw.Term (Pin h l)),
      Positive F ∧ Hom u ∧ Hom v ∧ ∀ z x,
      (F.holds (rangeB B) x ∧ z * x pivotD + u.val (x ∘ namedPin) = v.val (x ∘ namedPin)) ↔
        ∃ b q, x = record B b q ∧ (∀ j, 3 ≤ address b j) ∧ P b ∧ Q b ∧ Coeff B z q b := by
  obtain ⟨A,hA,a⟩ := fixed_board hB hp hq
  have r := readable (P := P) hB (seen B mark) (fun b hb => (hw b hb).read)
  have s := signed_extra (P := P) (signed_basic B (address (h := h) (l := l)))
  obtain ⟨d,e,hd,he,de⟩ := signed_span s r.power
  obtain ⟨u,v,hu,hv,uv⟩ := signed_span s r.rem
  refine ⟨_,u,v,.both (hA.ren namedPin) (.both (.mem pivotD)
    (.eq (.add (.var pivotD) (hd.ren namedPin)) (he.ren namedPin))),hu,hv,?_⟩
  intro z x
  simp only [Form.holds, Term.val, form_ren, term_ren, a]
  constructor
  · rintro ⟨⟨⟨b,hx,hb,pb,qb⟩,hq,ht⟩,hz⟩
    refine ⟨b,x pivotD,record_eq B x b hx,hb,pb,qb,hq,?_,?_⟩
    · rw [hx, ← de b ⟨hb,pb⟩] at ht
      exact Nat.add_right_cancel ht
    · rw [hx, ← uv b ⟨hb,pb⟩] at hz
      exact Nat.add_right_cancel hz
  · rintro ⟨b,q,rfl,hb,pb,qb,hq,ht,hz⟩
    have hx : record B b q ∘ namedPin = packed B address b := funext (record_pin B b q)
    rw [hx, record_pivot]
    exact ⟨⟨⟨b,rfl,hb,pb,qb⟩,hq,by rw [ht]; exact de b ⟨hb,pb⟩⟩,
      by rw [hz]; exact uv b ⟨hb,pb⟩⟩


theorem numbered_bare (hB : 1 < B) (t : Fin h) (hp : Checks (Basic B address) P)
    (hq : Checks (Extra (Basic B address) P) Q)
    (hw : ∀ b, P b → Work B (b root).1 (b root).2 (b mark).1 (b mark).2) :
    ∃ (form : ℕ → Raw.Form (Fin (width h l))) (accept : ℕ → Raw.Vec (width h l) → Bool)
      (label : Raw.Vec (width h l) → ℕ),
      Computable₂ accept ∧ Computable label ∧
      (∀ z x, accept z x = true ↔ (form z).holds (rangeB B) x) ∧
      (∀ z x, (form z).holds (rangeB B) x ↔
        ∃ b q, x = record B b q ∧ (∀ j, 3 ≤ address b j) ∧ P b ∧ Q b ∧ Coeff B z q b) ∧
      (∀ b q, label (record B b q) = values b t) ∧ Bare B form := by
  classical
  obtain ⟨F,u,v,hf,hu,hv,he⟩ := direct_rows hB hp hq hw
  obtain ⟨d,hd,heq⟩ := record_label (l := l) hB t
  let G := markedForm F (u.ren namedPin) (v.ren namedPin) pivotD
  have g : ∀ z x, (G z).holds (rangeB B) x ↔
      F.holds (rangeB B) x ∧ z * x pivotD + u.val (x ∘ namedPin) = v.val (x ∘ namedPin) := by
    intro z x
    unfold G
    rw [markedForm_iff, term_ren, term_ren]
  have hr := marked_primrec hB F (u.ren namedPin) (v.ren namedPin) pivotD
  exact ⟨G, _, d, hr.decide.to_comp, hd, fun _ _ => decide_eq_true_iff,
    fun z x => (g z x).trans (he z x), heq, ⟨F,u,v,hf,hu,hv,rfl,g⟩⟩

theorem numbered (hB : 1 < B) (t : Fin h) (hp : Checks (Basic B address) P)
    (hq : Checks (Extra (Basic B address) P) Q)
    (hw : ∀ b, P b → Work B (b root).1 (b root).2 (b mark).1 (b mark).2) :
    ∃ (form : ℕ → Raw.Form (Fin (width h l))) (accept : ℕ → Raw.Vec (width h l) → Bool)
      (label : Raw.Vec (width h l) → ℕ),
      Computable₂ accept ∧ Computable label ∧
      (∀ z x, accept z x = true ↔ (form z).holds (rangeB B) x) ∧
      (∀ z x, (form z).holds (rangeB B) x ↔
        ∃ b q, x = record B b q ∧ (∀ j, 3 ≤ address b j) ∧ P b ∧ Q b ∧ Coeff B z q b) ∧
      (∀ b q, label (record B b q) = values b t) ∧ OneRow B pivotD form := by
  obtain ⟨f,a,d,ha,hd,hf,hg,he,p⟩ := numbered_bare hB t hp hq hw
  exact ⟨f,a,d,ha,hd,hf,hg,he,p.oneRow⟩

end FixedQuery.Direct
