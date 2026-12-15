import FixedQuery.JumpLine

/-!
# Deciding exact keys from a bound on one certificate

The certificate carries the program, emitted tag and label, and the active
tuple. The bound is required only for keys that actually occur. There is
no hypothesis on the other certificates, nor any effectiveness hypothesis
on the map from coefficients to formula syntax.
-/

namespace FixedQuery.Jump

open Nat.Partrec (Code)
open Computable
open Interface (coefficient coefficient_computable)

variable {B n m : ℕ} (M : Numerical.Realization B n m)

abbrev KeyCertificate (n m : ℕ) := Code × (Bool × ℕ) × Raw.Event n m

/-- Use the same primitive-recursive encoding as the search. For a finite
vector this convention matters, since there are several natural encodings. -/
def certificateCode (c : KeyCertificate n m) : ℕ :=
  @Encodable.encode _ (inferInstance : Primcodable (KeyCertificate n m)).toEncodable c

/-- At each occupied key some valid row, together with its program and
decoded tag and label, has code at most the specified bound. -/
def KeyBound (bound : ℕ → ℕ → ℕ) : Prop :=
  ∀ z k, (∃ x, (M.F z).valid x ∧ (M.F z).keyed.anchor x = k) →
    ∃ (p : Code) (x : Raw.Event n m), z = coefficient B p ∧ (M.system p).valid x ∧
      (M.system p).keyed.anchor x = k ∧
      certificateCode (p, ((M.system p).tag x, M.label p x), x) ≤ bound z k

/-- The tag in the certificate is checked by the presentation test. This
avoids any need to compute the tag from an abstract presentation. -/
private def checkKey (q : ℕ × ℕ) (c : KeyCertificate n m) : Bool :=
  decide (q.1 = coefficient B c.1) &&
    (M.test (c.1, c.2.1) c.2.2 &&
      decide (2 * (M.system c.1).anchor c.2.2 + c.2.1.1.toNat = q.2))

private theorem checkKey_computable : Computable₂ (checkKey M) := by
  apply Computable₂.mk
  have hc : Computable (fun x : (ℕ × ℕ) × KeyCertificate n m => x.2.1) := fst.comp snd
  have hv : Computable (fun x : (ℕ × ℕ) × KeyCertificate n m => x.2.2.1) :=
    fst.comp (snd.comp snd)
  have hr : Computable (fun x : (ℕ × ℕ) × KeyCertificate n m => x.2.2.2) :=
    snd.comp (snd.comp snd)
  have ht : Computable Bool.toNat :=
    (Computable.id.cond (const 1) (const 0)).of_eq (fun b => by cases b <;> rfl)
  exact Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp (fst.comp fst) ((coefficient_computable B).comp hc))
    (Primrec.and.to_comp.comp (M.test_comp.comp (hc.pair hv) hr)
      (Primrec.eq.decide.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (const 2) (M.anchor_comp.comp hc hr))
          (ht.comp (fst.comp hv))) (snd.comp fst)))

private theorem checkKey_iff (z k a : ℕ) :
    (∃ c, certificateCode c ≤ a ∧ checkKey M (z,k) c = true) ↔
    ∃ (p : Code) (x : Raw.Event n m), z = coefficient B p ∧ (M.system p).valid x ∧
      (M.system p).keyed.anchor x = k ∧
      certificateCode (p, ((M.system p).tag x, M.label p x), x) ≤ a := by
  constructor
  · rintro ⟨⟨p,v,x⟩,ha,hc⟩
    simp only [checkKey, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hz,ht,hk⟩ := hc
    obtain ⟨hx,rfl⟩ := (M.spec p v x).mp ht
    exact ⟨p,x,hz,hx,hk,ha⟩
  · rintro ⟨p,x,hz,hx,hk,ha⟩
    have ht := (M.spec p ((M.system p).tag x, M.label p x) x).mpr ⟨hx,rfl⟩
    refine ⟨(p, ((M.system p).tag x, M.label p x), x), ha, ?_⟩
    simp only [checkKey, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hz,ht,hk⟩


section Search

variable {α : Type} [Primcodable α]

/-- Restrict to canonical codes so even a decoder that accepts redundant
representations preserves the bound on the actual encoded certificate. -/
private def codedTest (f : ℕ × ℕ → α → Bool) (q : ℕ × ℕ) (w : ℕ) :=
  ((Encodable.decode (α := α) w).map fun c =>
    decide (Encodable.encode c = w) && f q c).getD false

private theorem codedTest_comp {f : ℕ × ℕ → α → Bool} (hf : Computable₂ f) :
    Computable₂ (codedTest f) := by
  let g (x : (ℕ × ℕ) × ℕ) (c : α) := decide (Encodable.encode c = x.2) && f x.1 c
  have hg : Computable₂ g := Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp (Computable.encode.comp snd) (snd.comp fst))
    (hf.comp (fst.comp fst) snd)
  have hc : Computable (fun x : (ℕ × ℕ) × ℕ =>
      (Encodable.decode (α := α) x.2).map (g x)) :=
    (Computable.decode.comp snd).option_map hg
  exact hc.option_getD (const false)

private theorem codedTest_iff (f : ℕ × ℕ → α → Bool) (q : ℕ × ℕ) (a : ℕ) :
    (∃ w ≤ a, codedTest f q w = true) ↔
      ∃ c, Encodable.encode c ≤ a ∧ f q c = true := by
  constructor
  · rintro ⟨w, hw, ht⟩
    cases hd : Encodable.decode (α := α) w with
    | none => simp [codedTest, hd] at ht
    | some c =>
      have he : Encodable.encode c = w ∧ f q c = true := by
        simpa [codedTest, hd] using ht
      exact ⟨c, he.1.trans_le hw, he.2⟩
  · rintro ⟨c,hc,ht⟩
    exact ⟨Encodable.encode c, hc, by simp [codedTest, ht]⟩

/-- Bounded existential search includes both zero and the upper endpoint. -/
private def scan (f : ℕ × ℕ → ℕ → Bool) (q : ℕ × ℕ) (a : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f q 0) (fun i b => b || f q (i+1)) a

private theorem scan_comp {f : ℕ × ℕ → ℕ → Bool} (hf : Computable₂ f)
    {a : ℕ × ℕ → ℕ} (ha : Computable a) :
    Computable (fun q => scan f q (a q)) := by
  let step (q : ℕ × ℕ) (u : ℕ × Bool) := u.2 || f q (u.1+1)
  have hs : Computable₂ step := Primrec.or.to_comp.comp (snd.comp snd)
    (hf.comp fst (Primrec.nat_add.to_comp.comp (fst.comp snd) (const 1)))
  exact Computable.nat_rec ha (hf.comp Computable.id (const 0)) hs

private theorem scan_iff (f : ℕ × ℕ → ℕ → Bool) (q : ℕ × ℕ) (a : ℕ) :
    scan f q a = true ↔ ∃ w ≤ a, f q w = true := by
  induction a with
  | zero => simp [scan]
  | succ a ih =>
    change (scan f q a || f q (a+1)) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨w,hw,ht⟩ | he)
      · exact ⟨w, Nat.le_succ_of_le hw, ht⟩
      · exact ⟨a+1, le_rfl, he⟩
    · rintro ⟨w,hw,ht⟩
      rcases Nat.eq_or_lt_of_le hw with rfl | hl
      · exact Or.inr ht
      · exact Or.inl ⟨w,Nat.le_of_lt_succ hl,ht⟩

end Search

/-- The search needs only a bound on one witness of each occupied key. -/
theorem key_decidable (bound : ℕ → ℕ → ℕ) (hcomp : Computable₂ bound)
    (hbound : KeyBound M bound) :
    ∃ hit : ℕ → ℕ → Bool, Computable₂ hit ∧ ∀ z k,
      hit z k = true ↔ ∃ x, (M.F z).valid x ∧ (M.F z).keyed.anchor x = k := by
  let hit := fun z k => scan (codedTest (checkKey M)) (z,k) (bound z k)
  refine ⟨hit, scan_comp (codedTest_comp (checkKey_computable M)) hcomp, ?_⟩
  intro z k
  unfold hit
  rw [scan_iff, codedTest_iff]
  refine (checkKey_iff M z k (bound z k)).trans ?_
  refine ⟨?_, hbound z k⟩
  rintro ⟨p,x,rfl,hx,hk,_⟩
  rw [← M.at_power]
  exact ⟨x,hx,hk⟩

/-- Even without a bound, exact-key occurrence has a uniform positive test. -/
private theorem exact_ce (z k : ℕ) :
    (∃ x, (M.F z).valid x ∧ (M.F z).keyed.anchor x = k) ↔
    ∃ w, codedTest (checkKey M) (z,k) w = true := by
  constructor
  · rintro ⟨x,hx,hk⟩
    obtain ⟨p,rfl⟩ := M.supported z x hx
    rw [← M.at_power] at hx hk
    let a := certificateCode (p, ((M.system p).tag x, M.label p x), x)
    have h := (checkKey_iff M _ k a).mpr ⟨p,x,rfl,hx,hk,le_rfl⟩
    obtain ⟨w,_,hw⟩ := (codedTest_iff (checkKey M) _ a).mpr h
    exact ⟨w,hw⟩
  · rintro ⟨w,hw⟩
    have h := (codedTest_iff (checkKey M) (z,k) w).mp ⟨w,le_rfl,hw⟩
    obtain ⟨p,x,rfl,hx,hk,_⟩ := (checkKey_iff M z k w).mp h
    rw [← M.at_power]
    exact ⟨x,hx,hk⟩

theorem key_ce :
    ∃ T : ℕ × ℕ → ℕ → Bool, Computable₂ T ∧ ∀ z k,
      (∃ x, (M.F z).valid x ∧ (M.F z).keyed.anchor x = k) ↔ ∃ w, T (z,k) w = true :=
  ⟨_, codedTest_comp (checkKey_computable M), exact_ce M⟩

/-- Conversely, if occurrence is decidable, search until a certificate
is found at an occupied key and stop at zero at an unoccupied key. -/
theorem key_bound_of_decidable (hit : ℕ → ℕ → Bool) (hc : Computable₂ hit)
    (hs : ∀ z k, hit z k = true ↔ ∃ x, (M.F z).valid x ∧ (M.F z).keyed.anchor x = k) :
    ∃ bound : ℕ → ℕ → ℕ, Computable₂ bound ∧ KeyBound M bound := by
  let f (q : ℕ × ℕ) (w : ℕ) := (!hit q.1 q.2) || codedTest (checkKey M) q w
  have hf : Computable₂ f :=
    Primrec.or.to_comp.comp (Primrec.not.to_comp.comp (hc.comp (fst.comp fst) (snd.comp fst)))
      (codedTest_comp (checkKey_computable M))
  have pred : ComputablePred (fun q : (ℕ × ℕ) × ℕ => f q.1 q.2 = true) :=
    ComputablePred.computable_iff.mpr ⟨_, hf, rfl⟩
  have ex (q : ℕ × ℕ) : ∃ w, f q w = true := by
    cases he : hit q.1 q.2 with
    | false => exact ⟨0, by simp [f, he]⟩
    | true =>
      obtain ⟨w,hw⟩ := (exact_ce M _ _).mp ((hs _ _).mp he)
      exact ⟨w, by simp [f, hw]⟩
  let bound := fun z k => Nat.find (ex (z,k))
  refine ⟨bound, Computable.find (P := fun q w => f q w = true) pred ex, ?_⟩
  intro z k h
  have hw : f (z,k) (bound z k) = true := Nat.find_spec (ex _)
  have he := (hs z k).mpr h
  simp only [f, he, Bool.not_true, Bool.false_or] at hw
  exact (checkKey_iff M z k (bound z k)).mp
    ((codedTest_iff (checkKey M) (z,k) _).mp ⟨_, le_rfl, hw⟩)

theorem key_decidable_iff :
    (∃ hit : ℕ → ℕ → Bool, Computable₂ hit ∧ ∀ z k,
      hit z k = true ↔ ∃ x, (M.F z).valid x ∧ (M.F z).keyed.anchor x = k) ↔
    ∃ bound : ℕ → ℕ → ℕ, Computable₂ bound ∧ KeyBound M bound :=
  ⟨fun ⟨hit,hc,hs⟩ => key_bound_of_decidable M hit hc hs,
   fun ⟨bound,hc,hb⟩ => key_decidable M bound hc hb⟩

end FixedQuery.Jump
