import FixedQuery.JumpGeometry

/-!
# Recovering the actual tuple at the first occupied key

Use the decision procedure for *one* key before searching certificates.
This makes lookup total even at empty keys. A separate program for the
anchor cutoff suffices for arbitrary key thresholds, including odd ones.
-/

namespace FixedQuery.Tuple
open Nat.Partrec (Code)
open Computable
open Raw (Event)
open Numerical (Realization)
open First (System)
open Interface (coefficient coefficient_computable)
open Jump (KeyCertificate KeyTest)

variable {B n m : ℕ} (M : Realization B n m)

/-- The lookup function returns a raw vector with its side, or none. -/
def Lookup (f : ℕ × ℕ → Option (Event n m)) : Prop :=
  ∀ z k x, f (z,k) = some x ↔ (M.F z).valid x ∧ (M.F z).keyed.anchor x = k

private def examine (q : ℕ × ℕ) (c : KeyCertificate n m) : Option (Event n m) :=
  cond (decide (q.1 = coefficient B c.1) &&
    (M.test (c.1,c.2.1) c.2.2 &&
      decide (2 * (M.system c.1).anchor c.2.2 + c.2.1.1.toNat = q.2)))
    (some c.2.2) none

private theorem examine_comp : Computable₂ (examine M) := by
  apply Computable₂.mk
  have hp : Computable (fun x : (ℕ × ℕ) × KeyCertificate n m => x.2.1) := fst.comp snd
  have hv : Computable (fun x : (ℕ × ℕ) × KeyCertificate n m => x.2.2.1) :=
    fst.comp (snd.comp snd)
  have hx : Computable (fun x : (ℕ × ℕ) × KeyCertificate n m => x.2.2.2) :=
    snd.comp (snd.comp snd)
  have ht := (Primrec.dom_finite Bool.toNat).to_comp
  exact (Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp (fst.comp fst) ((coefficient_computable B).comp hp))
    (Primrec.and.to_comp.comp (M.test_comp.comp (hp.pair hv) hx)
      (Primrec.eq.decide.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (const 2) (M.anchor_comp.comp hp hx))
          (ht.comp (fst.comp hv))) (snd.comp fst)))).cond (option_some.comp hx) (const none)

private def search (q : ℕ × ℕ) :=
  Nat.rfindOpt (fun i => (@Encodable.decode (KeyCertificate n m) (inferInstance : Primcodable (KeyCertificate n m)).toEncodable i).bind (examine M q))

private theorem search_comp : Partrec (search M) :=
  Partrec.rfindOpt ((Computable.bind_decode_iff (f := examine M)).mpr (examine_comp M))

private theorem search_iff (z k : ℕ) (x : Event n m) :
    x ∈ search M (z,k) ↔ (M.F z).valid x ∧ (M.F z).keyed.anchor x = k := by
  have sound : ∀ y, y ∈ search M (z,k) → (M.F z).valid y ∧ (M.F z).keyed.anchor y = k := by
    intro y hy
    obtain ⟨i,hi⟩ := Nat.rfindOpt_spec hy
    rw [Option.mem_def, Option.bind_eq_some_iff] at hi
    obtain ⟨⟨p,v,r⟩,_,hr⟩ := hi
    simp only [examine,cond_eq_ite] at hr
    split at hr
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_iff] at h
      obtain ⟨rfl,ht,hk⟩ := h
      obtain ⟨hv,rfl⟩ := (M.spec p v r).mp ht
      cases hr
      rw [← M.at_power]
      exact ⟨hv,hk⟩
    · contradiction
  refine ⟨sound x,?_⟩
  rintro ⟨hx,hk⟩
  have hd : (search M (z,k)).Dom := by
    obtain ⟨p,rfl⟩ := M.supported z x hx
    rw [← M.at_power] at hx hk
    have ht := (M.spec p ((M.system p).tag x,M.label p x) x).mpr ⟨hx,rfl⟩
    let c : KeyCertificate n m := (p,((M.system p).tag x,M.label p x),x)
    change 2 * (M.system p).anchor x + ((M.system p).tag x).toNat = k at hk
    exact Nat.rfindOpt_dom.mpr ⟨Jump.certificateCode c,x,by simp [examine,Jump.certificateCode,c,ht,hk]⟩
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨vy,ky⟩ := sound y hy
  exact ((M.F z).keyed_sep (M.perTag z) y x vy hx (ky.trans hk.symm)) ▸ hy

theorem lookup_exists (ht : KeyTest M) :
    ∃ f, Computable f ∧ Lookup M f := by
  obtain ⟨hit,hc,he⟩ := ht
  let g (q : ℕ × ℕ) := cond (hit q.1 q.2)
    ((search M q).map some) (Part.some none)
  have hg : Partrec g := Partrec.cond hc
    ((search_comp M).map (option_some.comp snd)) (const none).partrec
  have hd (q : ℕ × ℕ) : (g q).Dom := by
    unfold g
    cases hv : hit q.1 q.2 with
    | false => exact trivial
    | true =>
      obtain ⟨x,hx⟩ := (he _ _).mp hv
      exact Part.dom_iff_mem.mpr ⟨some x,(Part.mem_map_iff _).mpr
        ⟨x,(search_iff M _ _ _).mpr hx,rfl⟩⟩
  refine ⟨fun q => (g q).get (hd q),hg.of_eq_tot (fun q => Part.get_mem (hd q)),?_⟩
  intro z k x
  have eq := Part.get_mem (hd (z,k))
  have hh : (g (z,k)).get (hd (z,k)) = some x ↔ some x ∈ g (z,k) :=
    ⟨fun h => h ▸ eq, fun h => Part.mem_unique eq h⟩
  refine hh.trans ?_
  change some x ∈ cond (hit z k) ((search M (z,k)).map some) (Part.some none) ↔ _
  cases hv : hit z k with
  | false =>
    refine ⟨by simp,fun hx => ?_⟩
    exact (Bool.noConfusion (hv.symm.trans ((he z k).mpr ⟨x,hx⟩)))
  | true =>
    simp [Part.mem_map_iff,search_iff]

abbrev Found (n m : ℕ) := Option (ℕ × Event n m)

def entry (z : ℕ) (u : Option (Event n m)) : Found n m :=
  u.map fun x => ((M.F z).keyed.anchor x,x)

variable (f : ℕ × ℕ → Option (Event n m))

private def probe (p : ℕ × ℕ × ℕ) (k : ℕ) : Bool :=
  decide (p.2.1 ≤ k) && (decide (p.2.2 = 0) || (f (p.1,k)).isSome)

private def seek (p : ℕ × ℕ × ℕ) : Part (Found n m) :=
  (Nat.rfind fun k => Part.some (probe f p k)).map fun k =>
    (f (p.1,k)).map fun x => (k,x)

private theorem seek_comp (hf : Computable f) : Partrec (seek f) := by
  have hp : Computable₂ (probe f) := Primrec.and.to_comp.comp
    (Primrec.nat_le.decide.to_comp.comp (fst.comp (snd.comp fst)) snd)
    (Primrec.or.to_comp.comp
      (Primrec.eq.decide.to_comp.comp (snd.comp (snd.comp fst)) (const 0))
      (Primrec.option_isSome.to_comp.comp (hf.comp ((fst.comp fst).pair snd))))
  exact (Partrec.rfind hp.partrec₂).map ((hf.comp ((fst.comp fst).pair snd)).option_map
    ((snd.comp fst).pair snd).to₂)

/-- If the line is empty at ⌈b/2⌉, only the boundary key b can remain.
The search therefore stops at b even when the lookup there is empty. -/
def choose (q : ℕ × Code) (b : ℕ) : Part (Found n m) :=
  (q.2.eval ((b+1)/2)).bind fun i => seek f (q.1,b,i)

theorem choose_comp (hf : Computable f) : Partrec₂ (choose f) := by
  have he : Partrec (fun v : (ℕ × Code) × ℕ => v.1.2.eval ((v.2+1)/2)) :=
    Code.eval_part.comp (snd.comp fst)
      (Primrec.nat_div.to_comp.comp (Primrec.nat_add.to_comp.comp snd (const 1)) (const 2))
  exact he.bind ((seek_comp f hf).comp
    ((fst.comp (fst.comp fst)).pair ((snd.comp fst).pair snd)))

private theorem seek_eq (z b i k : ℕ)
    (here : probe f (z,b,i) k = true) (prior : ∀ t < k, probe f (z,b,i) t = false) :
    seek f (z,b,i) = Part.some ((f (z,k)).map fun x => (k,x)) := by
  apply Part.eq_some_iff.mpr
  apply (Part.mem_map_iff _).mpr
  exact ⟨k, Nat.mem_rfind.mpr ⟨by simp [here], fun {t} ht => by simp [prior t ht]⟩, rfl⟩

theorem choose_eq (hl : Lookup M f) (z : ℕ) (d : Code)
    (hd : Compiler.Decides d (Compiler.Line (M.F z))) (b : ℕ) (u : Option (Event n m))
    (hu : (M.F z).keyed.Pick b u) : choose f (z,d) b = Part.some (entry M z u) := by
  obtain ⟨i,hi⟩ := Part.dom_iff_mem.mp (hd.total ((b+1)/2))
  change ((d.eval ((b+1)/2)).bind fun i => seek f (z,b,i)) = _
  rw [Part.eq_some_iff.mpr hi, Part.bind_some]
  have zero : i = 0 ↔ ¬ Compiler.Line (M.F z) ((b+1)/2) :=
    ⟨fun h => (hd.spec _).mp (h ▸ hi),fun h => Part.mem_unique hi ((hd.spec _).mpr h)⟩
  cases u with
  | none =>
    have hz : i = 0 := by
      apply zero.mpr
      rintro ⟨x,hx,hb⟩
      exact hu x ⟨hx,by simp only [System.keyed]; omega⟩
    have em : f (z,b) = none := by
      cases h : f (z,b) with
      | none => rfl
      | some x =>
        obtain ⟨hx,hk⟩ := (hl z b x).mp h
        exact (hu x ⟨hx,hk.ge⟩).elim
    rw [seek_eq f z b i b (by simp [probe,hz])
      (fun t ht => by simp [probe,ht.not_ge]), em]
    rfl
  | some x =>
    change (M.F z).keyed.Least b x at hu
    let k := (M.F z).keyed.anchor x
    have hb : b ≤ k := hu.1.2
    have hh : f (z,k) = some x := (hl _ _ _).mpr ⟨hu.1.1,rfl⟩
    have minimal (t : ℕ) (ht : t < k) : probe f (z,b,i) t = false := by
      by_cases hbt : b ≤ t
      · have hn : i ≠ 0 := by
          intro h
          apply (zero.mp h)
          refine ⟨x,hu.1.1,?_⟩
          have gt : b < (M.F z).keyed.anchor x := hbt.trans_lt ht
          simp only [System.keyed] at gt
          cases htag : (M.F z).tag x <;> simp [htag] at gt <;> omega
        have em : f (z,t) = none := by
          cases h : f (z,t) with
          | none => rfl
          | some y =>
            obtain ⟨hy,he⟩ := (hl z t y).mp h
            exact (ht.not_ge ((hu.2 y ⟨hy,hbt.trans_eq he.symm⟩).trans_eq he)).elim
        simp [probe,hn,em]
      · simp [probe,hbt]
    rw [seek_eq f z b i k (by simp [probe,hb,hh]) minimal,hh]
    rfl

end FixedQuery.Tuple
