import FixedQuery.Numerical

/-!
# Exact bounded simulation for the time lower bound

A numbering specifies initial configurations, one deterministic transition
and a partial Boolean readout. Time counts applications of the given
transition. Halt means the first configuration with a defined readout,
including the initial configuration at time zero. The simulator freezes
that configuration even when the supplied transition would change it.

The result is relative to the given numbering. A specialization to a
universal numbering of multitape machines on canonical binary inputs
would additionally require the concrete encodings and a proof that one
transition has the intended step cost.
-/

namespace FixedQuery.Clock

open First Computable

/-- All algorithms are uniform in the machine index and numerical input.
The configuration type may include work tapes, heads and finite control. -/
structure Numbering (σ : Type) [Primcodable σ] where
  start : ℕ → ℕ → σ
  step : ℕ → σ → σ
  read : σ → Option Bool
  start_comp : Computable₂ start
  step_comp : Computable₂ step
  read_comp : Computable read

namespace Numbering

variable {σ : Type} [Primcodable σ] (D : Numbering σ)

/-- The given machine's configuration after exactly t transitions. -/
def state (k b t : ℕ) : σ := (D.step k)^[t] (D.start k b)

/-- A first halt in exactly t transitions of the original machine. -/
def HaltAt (k b t : ℕ) (v : Bool) : Prop :=
  D.read (D.state k b t) = some v ∧ ∀ i < t, D.read (D.state k b i) = none

/-- Freeze on either output bit. -/
def tick (k : ℕ) (q : σ) : σ :=
  Option.casesOn (D.read q) (D.step k q) (fun _ => q)

def run (k b t : ℕ) : σ := (D.tick k)^[t] (D.start k b)

def sim : Simulator := fun k b t => D.read (D.run k b t)

theorem tick_computable : Computable₂ D.tick := by
  apply Computable₂.mk
  exact (D.read_comp.comp snd).option_casesOn D.step_comp
    (g := fun p : ℕ × σ => fun _ : Bool => p.2) (snd.comp fst)

theorem run_computable : Computable₂ (fun p : ℕ × ℕ => D.run p.1 p.2) := by
  let next (p : (ℕ × ℕ) × ℕ) (u : ℕ × σ) := D.tick p.1.1 u.2
  have hc : Computable₂ next :=
    D.tick_computable.comp (fst.comp (fst.comp fst)) (snd.comp snd)
  apply Computable₂.mk
  apply (Computable.nat_rec snd (D.start_comp.comp (fst.comp fst) (snd.comp fst)) hc).of_eq
  rintro ⟨⟨k, b⟩, t⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    change D.tick k _ = (D.tick k)^[t + 1] (D.start k b)
    rw [Function.iterate_succ_apply']
    exact congrArg (D.tick k) ih

theorem sim_computable : Computable₂ (fun p : ℕ × ℕ => D.sim p.1 p.2) :=
  D.read_comp.comp₂ D.run_computable

variable {k b t u : ℕ} {v : Bool}

/-- The two executions agree throughout the prefix before a first halt
and at that halt itself. -/
theorem run_agrees (h : ∀ i < t, D.read (D.state k b i) = none) :
    D.run k b t = D.state k b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have step : D.tick k (D.state k b t) = D.step k (D.state k b t) := by
      rw [tick, h t (Nat.lt_succ_self _)]
    unfold run state at prev step ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', prev, step]

theorem run_frozen (h : D.sim k b t = some v) (htu : t ≤ u) :
    D.run k b u = D.run k b t := by
  have stop : D.tick k (D.run k b t) = D.run k b t := by
    change D.read (D.run k b t) = some v at h
    rw [tick, h]
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    have he : D.run k b (n + 1) = D.tick k (D.run k b n) :=
      Function.iterate_succ_apply' _ _ _
    rw [he, ih, stop]

theorem sim_of_halt (h : D.HaltAt k b t v) (htu : t ≤ u) :
    D.sim k b u = some v := by
  have first : D.sim k b t = some v := by
    rw [sim, D.run_agrees h.2, h.1]
  rw [sim, D.run_frozen first htu]
  exact first

/-- The budget is inclusive. A later change of readout under the original
transition never overwrites the first answer. -/
theorem sim_some_iff (k b t : ℕ) (v : Bool) :
    D.sim k b t = some v ↔ ∃ i ≤ t, D.HaltAt k b i v := by
  constructor
  · intro hs
    have hex : ∃ i, i ≤ t ∧ D.read (D.state k b i) ≠ none := by
      by_contra h
      have empty (i : ℕ) (hi : i ≤ t) : D.read (D.state k b i) = none :=
        by_contra fun hn => h ⟨i, hi, hn⟩
      rw [sim, D.run_agrees (fun i hi => empty i hi.le), empty t le_rfl] at hs
      contradiction
    let i := Nat.find hex
    have hi : i ≤ t ∧ D.read (D.state k b i) ≠ none := Nat.find_spec hex
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hi.2
    have halt : D.HaltAt k b i w := by
      refine ⟨hw, fun j hj => ?_⟩
      by_contra hn
      exact Nat.find_min hex hj ⟨hj.le.trans hi.1, hn⟩
    have same := Option.some.inj ((D.sim_of_halt halt hi.1).symm.trans hs)
    exact ⟨i, hi.1, same ▸ halt⟩
  · rintro ⟨i, hi, halt⟩
    exact D.sim_of_halt halt hi


theorem sim_none_iff (k b t : ℕ) :
    D.sim k b t = none ↔ ∀ i ≤ t, ∀ v, ¬D.HaltAt k b i v := by
  constructor
  · intro hn i hi v hv
    have := D.sim_of_halt hv hi
    rw [hn] at this
    contradiction
  · intro h
    by_contra hn
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hn
    obtain ⟨i, hi, halt⟩ := (D.sim_some_iff _ _ _ _).mp hv
    exact h i hi v halt

/-- A correct decision in at most t actual transitions, stated entirely
in terms of the original machine and its first halt. -/
def CorrectWithin (k b t : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ i ≤ t, ∃ v, D.HaltAt k b i v ∧ (P b ↔ v = true)

theorem correctWithin_iff (k b t : ℕ) (P : ℕ → Prop) :
    D.CorrectWithin k b t P ↔ ∃ v, D.sim k b t = some v ∧ (P b ↔ v = true) := by
  constructor
  · rintro ⟨i, hi, v, halt, ok⟩
    exact ⟨v, D.sim_of_halt halt hi, ok⟩
  · rintro ⟨v, hv, ok⟩
    obtain ⟨i, hi, halt⟩ := (D.sim_some_iff _ _ _ _).mp hv
    exact ⟨i, hi, v, halt, ok⟩

/-- A machine may be wrong or diverge on any bounded set of lengths. -/
def EventuallyDecides (k : ℕ) (P : ℕ → Prop) (f : ℕ → ℕ) : Prop :=
  ∃ c N : ℕ, ∀ b, N ≤ bits b → D.CorrectWithin k b (c * (1 + f (bits b))) P

private theorem length_bound {b c N : ℕ} (h : 2 ^ max c N ≤ b) :
    c ≤ bits b ∧ N ≤ bits b := by
  have lg := Nat.lt_size.mpr h
  unfold bits
  omega

/-- On arbitrarily large inputs and at arbitrarily large input lengths,
the true first halt is either too late, absent, or gives a wrong answer.
The simulator's own running time is immaterial. -/
theorem late_failure {P : ℕ → Prop} {f : ℕ → ℕ}
    (h : ∀ k c n₀ : ℕ, ¬∀ b, n₀ ≤ b → c * (1 + f (bits b)) ≤ allowance f b →
      ∃ v, D.sim k b (allowance f b) = some v ∧ (P b ↔ v = true))
    (k c N : ℕ) :
    ∃ b ≥ N, N ≤ bits b ∧ ¬D.CorrectWithin k b (c * (1 + f (bits b))) P := by
  by_contra never
  apply h k c (max N (2 ^ max c N))
  intro b hb _
  obtain ⟨hc, hN⟩ := length_bound ((le_max_right _ _).trans hb)
  have bound : c * (1 + f (bits b)) ≤ allowance f b :=
    Nat.mul_le_mul_right _ hc
  have good : D.CorrectWithin k b (c * (1 + f (bits b))) P := by
    by_contra bad
    exact never ⟨b, (le_max_left _ _).trans hb, hN, bad⟩
  obtain ⟨i, hi, v, halt, ok⟩ := good
  exact ⟨v, D.sim_of_halt halt (hi.trans bound), ok⟩

variable {B n m : ℕ}

/-- The same coefficient gives long numerical witnesses for every
winning answer and an eventual time lower bound for each machine.
The arithmetic realization and the transition numbering are explicit
parameters. No correctness property of a simulator is assumed. -/
theorem hard_coefficient (M : Numerical.Realization B n m) {f : ℕ → ℕ} (hf : Computable f) :
    ∃ z, (∃ p : Nat.Partrec.Code, z = Interface.coefficient B p) ∧
      (∀ b, ∃! q : Bool × (Bool → Raw.Fields n m), M.win z q.1 b q.2) ∧
      (∀ j b w, M.win z j b w →
        f (bits b) < ((w true).l (M.data z).a).size ∨
        f (bits b) < ((w true).r (M.data z).d).size) ∧
      (∀ k c N, ∃ b ≥ N, N ≤ bits b ∧
        ¬D.CorrectWithin k b (c * (1 + f (bits b))) (M.yes z)) ∧
      ∀ k, ¬D.EventuallyDecides k (M.yes z) f := by
  obtain ⟨z, power, size, cost⟩ := M.hard_coefficient (sim := D.sim) D.sim_computable hf
  have late := D.late_failure cost
  refine ⟨z, power, fun b => (M.every_coefficient z b).1, size, late, ?_⟩
  rintro k ⟨c, N, fast⟩
  obtain ⟨b, _, hN, bad⟩ := late k c N
  exact bad (fast b hN)

end Numbering
end FixedQuery.Clock
