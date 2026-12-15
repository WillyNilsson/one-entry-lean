import FixedQuery.Learning

/-! No eventual correctness even on an expanding finite test interval.
A learner may issue unrelated partial programs, with no bound on code changes
or on running times. Only rejection behavior matters in the lower bound. -/
namespace FixedQuery.Revision
open Nat.Partrec
open Computable

def refutes (c : Code) (b : ℕ) := 0 ∈ Code.eval c b

/-- At stage s consider input b if b is inside the proposed test interval.
The finite certificate includes the fuel used to witness rejection. -/
def test (a : Code → ℕ → Code) (w : Code → ℕ → ℕ) (p : Code × ℕ) (u : ℕ) :=
  let s := (Nat.unpair u).1
  let k := (Nat.unpair u).2
  decide (p.2 ≤ w p.1 s) && decide (Code.evaln k (a p.1 s) p.2 = some 0)

variable {a : Code → ℕ → Code} {w : Code → ℕ → ℕ}

theorem test_computable (ha : Computable₂ a) (hw : Computable₂ w) :
    Computable₂ (test a w) := by
  apply Computable₂.mk
  have st : Computable fun t : (Code × ℕ) × ℕ => t.2.unpair.1 := fst.comp (unpair.comp snd)
  have k : Computable fun t : (Code × ℕ) × ℕ => t.2.unpair.2 := snd.comp (unpair.comp snd)
  exact Primrec.and.to_comp.comp
    (Primrec.nat_le.decide.to_comp.comp (snd.comp fst) (hw.comp (fst.comp fst) st))
    (Primrec.eq.decide.to_comp.comp (Code.primrec_evaln.to_comp.comp
      ((k.pair (ha.comp (fst.comp fst) st)).pair (snd.comp fst))) (const (some 0)))

/-- The diagonal program depends on the learner and interval rule alone.
It does not query any mark, anchor, membership oracle or witness. -/
theorem diagonal (ha : Computable₂ a) (hw : Computable₂ w) :
    ∃ e : Code, ∀ b, (Code.eval e b).Dom ↔ ∃ s, b ≤ w e s ∧ refutes (a e s) b := by
  have h : Partrec₂ (fun e b => Runs.witness (test a w) (e,b)) :=
    Runs.witness_partrec (test_computable ha hw)
  obtain ⟨e,he⟩ := Code.fixed_point₂ h
  refine ⟨e,fun b => ?_⟩
  rw [he]
  change (Runs.witness _ (e,b)).Dom ↔ _
  rw [Runs.witness_dom]
  constructor
  · rintro ⟨u,hu⟩
    simp only [test, Bool.and_eq_true, decide_eq_true_iff] at hu
    exact ⟨u.unpair.1,hu.1,Code.evaln_sound (Option.mem_def.mpr hu.2)⟩
  · rintro ⟨s,hb,hr⟩
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp hr
    exact ⟨Nat.pair s k,by simp [test,hb,Option.mem_def.mp hk]⟩

/-- A false rejection on unbounded inputs of an all-positive line, or
complete absence of required rejections throughout a negative tail. -/
def Failure (P : ℕ → Prop) (codes : ℕ → Code) (width : ℕ → ℕ) : Prop :=
  ((∀ b, P b) ∧ ∀ n, ∃ b ≥ n, ∃ s, b ≤ width s ∧ refutes (codes s) b) ∨
  (∃ n, ∀ b ≥ n, ¬P b ∧ ∀ s, b ≤ width s → ¬refutes (codes s) b)

theorem dichotomy {α : Type} (F : Code → First.System α)
    (marks : ∀ e, Compiler.Marked e (F e))
    (ha : Computable₂ a) (hw : Computable₂ w) :
    ∃ e, Failure (Compiler.Line (F e)) (a e) (w e) := by
  obtain ⟨e,he⟩ := diagonal ha hw
  refine ⟨e,?_⟩
  by_cases hall : ∀ b, Compiler.Line (F e) b
  · refine Or.inl ⟨hall,fun n => ?_⟩
    obtain ⟨b,hb,hd⟩ := (Compiler.all_iff (marks e)).mp hall n
    exact ⟨b,hb,(he b).mp hd⟩
  · obtain ⟨n,hn⟩ := not_forall.mp hall
    refine Or.inr ⟨n,fun b hb => ?_⟩
    have neg : ¬Compiler.Line (F e) b := by
      rintro ⟨x,hx,ht⟩
      exact hn ⟨x,hx,hb.trans ht⟩
    refine ⟨neg,fun s hs hr => ?_⟩
    obtain ⟨x,hx,eq⟩ := ((marks e).hit _).mp ((he b).mpr ⟨s,hs,hr⟩)
    exact neg ⟨x,hx,eq ▸ (marks e).floor x hx⟩

/-- Uniform test-window success is impossible. It would even suffice
to get the rejection bit right while allowing divergence on positives. -/
theorem Failure.late {P : ℕ → Prop} {codes : ℕ → Code} {width : ℕ → ℕ}
    (h : Failure P codes width) (hw : ∀ n, ∃ s, n ≤ width s) (N : ℕ) :
    ∃ s ≥ N, ∃ b ≤ width s, ¬(refutes (codes s) b ↔ ¬P b) := by
  have cap : ∃ k, ∀ s < N, width s < k := by
    induction N with
    | zero => exact ⟨0,fun _ hs => (Nat.not_lt_zero _ hs).elim⟩
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨max k (width n + 1),fun s hs => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl|lt
      · omega
      · have := hk s lt
        omega
  obtain ⟨k,hk⟩ := cap
  rcases h with ⟨all,inf⟩|⟨n,neg⟩
  · obtain ⟨b,hb,s,hs,hr⟩ := inf k
    exact ⟨s,Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge (hb.trans hs) (hk s lt)),
      b,hs,fun eq => eq.mp hr (all b)⟩
  · obtain ⟨s,hs⟩ := hw (max n k)
    obtain ⟨hn,hr⟩ := neg (max n k) (le_max_left _ _)
    exact ⟨s,Nat.le_of_not_gt (fun lt => (Nat.not_lt_of_ge
      ((le_max_right _ _).trans hs)) (hk s lt)),_,hs,fun eq => hr s hs (eq.mpr hn)⟩

/-- The diagonal applies to the two-sided unique family via its all-positive
specialization. The width is allowed to depend computably on the coefficient.
All timeouts, oscillations, and completely new program texts are allowed. -/
theorem family_late_errors {α : Type} [Nonempty α]
    (F : ℕ → First.System α) (key : Code → ℕ) (hk : Computable key)
    (hs : ∀ z, (F z).PerTag)
    (marks : ∀ c, Compiler.Marked c (F (key c)))
    (pos : ∀ c x, (F (key c)).valid x → (F (key c)).tag x = true)
    {propose : ℕ → ℕ → Code} (hp : Computable₂ propose)
    {width : ℕ → ℕ → ℕ} (hw : Computable₂ width)
    (large : ∀ z n, ∃ s, n ≤ width z s) :
    ∃ z, ∀ N, ∃ s ≥ N, ∃ b ≤ width z s,
      ¬(refutes (propose z s) b ↔ ¬(F z).answer true b) := by
  have hp' : Computable₂ (fun e => propose (key e)) := hp.comp (hk.comp fst) snd
  have hw' : Computable₂ (fun e => width (key e)) := hw.comp (hk.comp fst) snd
  obtain ⟨e,he⟩ := dichotomy (fun c => F (key c)) marks hp' hw'
  refine ⟨key e,fun N => ?_⟩
  obtain ⟨s,hs',b,hb,fail⟩ := he.late (large (key e)) N
  refine ⟨s,hs',b,hb,?_⟩
  rw [(F _).only_positive (hs _) (pos e)]
  exact fail

end FixedQuery.Revision
