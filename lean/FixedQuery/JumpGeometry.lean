import FixedQuery.JumpWitness
import FixedQuery.JumpKey
import FixedQuery.Slots
import FixedQuery.JumpBox

/-! A local geometric condition on the raw columns suffices to decide
occurrence at an exact key. This discharges the additional computability
premise of the two-record compiler theorem. No property of the efficiency
or monotonicity of the library's encoding of vectors is used. -/

namespace FixedQuery.Jump
open Nat.Partrec (Code)
open Computable
open Encodable (encode)

variable {B n m : ℕ}

theorem cubic (hB : 2 ≤ B) {N j : ℕ} (hj : j ≤ 3 * N) :
    j * B ^ j ≤ 3 * (N * B ^ N) ^ 3 := by
  calc
    _ ≤ (3 * N) * B ^ (3 * N) :=
      Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    _ = 3 * N * (B ^ N) ^ 3 := by rw [Nat.mul_comm 3 N, Nat.pow_mul]
    _ ≤ 3 * (N * B ^ N) ^ 3 := by
      rw [mul_pow, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) N))

private theorem side_bound {r : ℕ} (side : Raw.Vec r → Raw.Event n m)
    (hs : Computable side) :
    ∃ g : ℕ → ℕ, Computable g ∧
      ∀ b p j t v, encode (p : Code) ≤ b → t ≤ b → (∀ i, v i ≤ b) →
        certificateCode (p,(j,t),side v) ≤ g b := by
  let f (x : ℕ × ℕ) (v : Raw.Vec r) (j : Bool) :=
    certificateCode (decodeCode x.1,(j,x.2),side v)
  have hc (j : Bool) : Computable₂ (fun x v => f x v j) := by
    apply Computable₂.mk
    exact Computable.encode.comp
      ((decodeCode_computable.comp (fst.comp fst)).pair
        (((const j).pair (snd.comp fst)).pair (hs.comp snd)))
  have ha : Computable₂ (fun x v => f x v false + f x v true) :=
    Primrec.nat_add.to_comp.comp (hc false) (hc true)
  obtain ⟨g, hg, he⟩ := box_bound r _ ha
  have ht : Computable₂ (fun q : ℕ × ℕ => fun t => g (q.1,t) q.2) :=
    hg.comp ((fst.comp fst).pair snd) (snd.comp fst)
  obtain ⟨g', hg', he'⟩ := nat_bound _ ht
  have hp : Computable₂ (fun b p => g' (p,b) b) :=
    hg'.comp (snd.pair fst) fst
  obtain ⟨g'', hg'', he''⟩ := nat_bound _ hp
  refine ⟨fun b => g'' b b, hg''.comp Computable.id Computable.id, ?_⟩
  intro b p j t v hp ht hv
  have h := (he (encode p,t) b v hv).trans
    ((he' (encode p,b) b t ht).trans (he'' b b (encode p) hp))
  simp only [f, decodeCode_encode] at h
  cases j
  · exact (Nat.le_add_right _ _).trans h
  · exact (Nat.le_add_left _ _).trans h

/-- Only indices of true active columns enter the hypothesis. For the
written allocation this follows from m ≤ N+D and D+C < N, since each
pair ends at m or m+D+cᵢ with cᵢ ≤ C. -/
def IndexWindow (M : Numerical.Realization B n m) : Prop :=
  ∀ p x, (M.system p).valid x → ∃ N : ℕ, (M.system p).anchor x = N * B ^ N ∧
    ∀ v ∈ Slots.values x, ∃ j ≤ 3 * N, v = j * B ^ j

theorem block_index {N D C r c j : ℕ} (hr : r ≤ N+D)
    (hc : c ≤ C) (hD : D+C < N) (hj : j ≤ r+D+c) : j ≤ 3*N := by omega

def budget (z k : ℕ) := z + k + 3 * (k*k*k)

theorem budget_comp : Computable₂ budget :=
  Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp fst snd)
    (Primrec.nat_mul.to_comp.comp (const 3)
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp snd snd) snd))

variable (M : Numerical.Realization B n m)

theorem key_of_window (hw : IndexWindow M) : KeyTest M := by
  obtain ⟨l, hl, el⟩ := side_bound (n := n) (m := m) Sum.inl sumInl
  obtain ⟨r, hr, er⟩ := side_bound (n := n) (m := m) Sum.inr sumInr
  let bound := fun z k => l (budget z k) + r (budget z k)
  have hb : Computable₂ bound :=
    Primrec.nat_add.to_comp.comp (hl.comp₂ budget_comp) (hr.comp₂ budget_comp)
  apply key_decidable M bound hb
  rintro z k ⟨x, hx, hk⟩
  obtain ⟨p, rfl⟩ := M.supported _ _ hx
  rw [← M.at_power] at hx hk
  refine ⟨p,x,rfl,hx,hk,?_⟩
  generalize he : Interface.coefficient B p = z
  have ep : encode p ≤ z := by
    rw [← he]
    exact Nat.le_of_lt (Nat.lt_pow_self M.base)
  have ea : (M.system p).anchor x ≤ k := by
    simp only [First.System.keyed] at hk
    omega
  have et : M.label p x ≤ (M.system p).anchor x :=
    M.floor (p,(M.system p).tag x,M.label p x) x ((M.spec _ _ _).mpr ⟨hx,rfl⟩)
  have pb : encode p ≤ budget z k := by unfold budget; omega
  have tb : M.label p x ≤ budget z k := by unfold budget; omega
  obtain ⟨N,hn,hs⟩ := hw _ _ hx
  have ev : ∀ v ∈ Slots.values x, v ≤ budget z k := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := hs v hv
    apply (cubic M.base hj).trans
    rw [← hn]
    have h := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left ea 3)
    unfold budget
    simpa [pow_succ] using h.trans (Nat.le_add_left _ (z+k))
  cases x with
  | inl v =>
    exact (el _ _ _ _ _ pb tb ((Slots.all_left v _).mp ev)).trans (Nat.le_add_right _ _)
  | inr v =>
    exact (er _ _ _ _ _ pb tb ((Slots.all_right v _).mp ev)).trans (Nat.le_add_left _ _)

/-- The same numerical family has the exact compiler degree and unique
leading witnesses. Apart from the arithmetic realization, the additional
premise here is purely a bound on the indices of its active coordinates. -/
theorem geometric_degree (hw : IndexWindow M) (O : Set (ℕ →. ℕ)) :
    Compiles O M.yes ↔ Nat.RecursiveIn O infOracle :=
  witness_degree M (key_of_window M hw)

end FixedQuery.Jump
