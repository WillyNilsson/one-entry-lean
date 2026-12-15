import FixedQuery.One

/-!
# No finite list of candidate solvers

An oracle-free partial procedure is given an input and a natural number
naming a branch. It may diverge on any number of branches. Even if the
branches are allowed to repeat candidates, it cannot cover every input by
a correct solver while producing only finitely many distinct codes per input.

The diagonal halting domain consists of the first rejections returned by
the candidate programs for its own parameter. Any correct candidate must
therefore accept everywhere. This forces the first rejections of the other
candidates to be unbounded.
-/

namespace FixedQuery.One
open Nat.Partrec (Code)
open Encodable (encode)
open Computable
open Interface.Representation

/-- Turn the range of a partial computable function depending on a code
into the domain of that very code. -/
theorem range_fixed_point {f : Code → ℕ →. ℕ} (hf : Partrec₂ f) :
    ∃ e : Code, ∀ b, (e.eval b).Dom ↔ ∃ i, b ∈ f e i := by
  obtain ⟨g, hg, he⟩ := Runs.specialize_program hf
  let T (p : Code × ℕ) (u : ℕ) :=
    decide (Code.evaln u.unpair.1 (g p.1) u.unpair.2 = some p.2)
  have hc : Computable₂ T := by
    apply Computable₂.mk
    have hu : Computable (fun p : (Code × ℕ) × ℕ => p.2.unpair) := unpair.comp snd
    have sim := Code.primrec_evaln.to_comp.comp
      (((fst.comp hu).pair (hg.comp (fst.comp fst))).pair (snd.comp hu))
    exact Primrec.eq.decide.to_comp.comp sim (option_some.comp (snd.comp fst))
  obtain ⟨e, h⟩ := Code.fixed_point₂ (f := fun c b => Runs.witness T (c,b))
    (Runs.witness_partrec hc)
  refine ⟨e, fun b => ?_⟩
  rw [h, Runs.witness_dom]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u.unpair.2, ?_⟩
    rw [← he]
    exact Code.evaln_sound (of_decide_eq_true hu)
  · rintro ⟨i, hi⟩
    rw [← he] at hi
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hi
    exact ⟨Nat.pair k i, by simp [T, Option.mem_def.mp hk]⟩

/-- Enumeration by branch. A branch can be undefined. -/
def Covers (P : ℕ → ℕ → Prop) (T : ℕ × ℕ →. Code) : Prop :=
  ∀ z, ∃ i d, d ∈ T (z,i) ∧ Compiler.Decides d (P z)

/-- At some input, erroneous candidates reject arbitrarily far out.
All correct candidates there accept every input. -/
def Escapes (P : ℕ → ℕ → Prop) : Prop :=
  ∀ T : ℕ × ℕ →. Code, Partrec T → Covers P T →
    ∃ z, (∀ b, P z b) ∧
      ∀ n : ℕ, ∃ i d, d ∈ T (z,i) ∧ ∃ b ≥ n, b ∈ (Compiler.reject d).eval 0

/-- The diagonal argument applies to labels transported to larger anchors,
provided the all-true criterion is preserved. -/
theorem escapes_marked {α : Type} (P : ℕ → ℕ → Prop)
    (key : Code → ℕ) (hk : Computable key)
    (S : Code → First.System α) (marks : ∀ c, Compiler.Marked c (S c))
    (eq : ∀ c b, P (key c) b ↔ Compiler.Line (S c) b) : Escapes P := by
  intro T hT cover
  let f (e : Code) (i : ℕ) := (T (key e,i)).bind fun d => (Compiler.reject d).eval 0
  have hf : Partrec₂ f :=
    (hT.comp ((hk.comp fst).pair snd)).bind
      (Code.eval_part.comp (Compiler.primitive_reject.to_comp.comp snd) (const 0))
  obtain ⟨e, he⟩ := range_fixed_point hf
  obtain ⟨i, d, hi, hd⟩ := cover (key e)
  have all : ∀ b, P (key e) b := by
    intro n
    by_contra hn
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp ((Compiler.reject_iff hd 0).mpr ⟨n, hn⟩)
    have mem := (he b).mpr ⟨i, Part.mem_bind_iff.mpr ⟨d, hi, hb⟩⟩
    obtain ⟨x, hx, hl⟩ := ((marks e).hit b).mp mem
    exact rejected hd hb ((eq e b).mpr ⟨x, hx, hl ▸ (marks e).floor x hx⟩)
  have inf := (Compiler.all_iff (marks e)).mp (fun b => (eq e b).mp (all b))
  refine ⟨key e, all, fun n => ?_⟩
  obtain ⟨b, hb, hd'⟩ := inf n
  obtain ⟨j, hj⟩ := (he b).mp hd'
  obtain ⟨c, hc, hr⟩ := Part.mem_bind_iff.mp hj
  exact ⟨j, c, hc, b, hb, hr⟩

theorem escapes_tail : Escapes Jump.tailQuery := by
  let S (e : Code) : First.System ℕ :=
    ⟨fun i => (e.eval i).Dom,fun _ => true,fun i => i⟩
  have marks (e : Code) : Compiler.Marked e (S e) :=
    ⟨id,fun i => ⟨fun h => ⟨i,h,rfl⟩,by rintro ⟨j,h,rfl⟩; exact h⟩,
      fun _ _ _ _ h => h,fun _ _ => le_rfl⟩
  apply escapes_marked _ encode Computable.encode S marks
  intro c b
  simp only [Jump.tailQuery, Jump.decodeCode_encode, Compiler.Line, First.System.Eligible, S]
  exact exists_congr fun _ => and_comm

variable {B n m : ℕ} (M : Numerical.Realization B n m)

theorem escapes_line : Escapes (fun z => Compiler.Line (M.F z)) :=
  escapes_marked _ (specialize B) (specialize_computable B)
    (fun c => M.F (specialize B c)) (M.marked standard) (fun _ _ => Iff.rfl)

theorem escapes_witness : Escapes M.yes := by
  apply escapes_marked _ (specialize B) (specialize_computable B)
    (fun c => M.F (specialize B c)) (M.marked standard)
  intro c b
  rw [M.agrees, M.line]

variable {P : ℕ → ℕ → Prop}

/-- At some all-yes parameter a covering enumeration must output infinitely
many distinct candidates, even when other branches may diverge. -/
theorem Escapes.infinite (h : Escapes P) {T : ℕ × ℕ →. Code}
    (ht : Partrec T) (hc : Covers P T) :
    ∃ z, (∀ b, P z b) ∧ Set.Infinite {d : Code | ∃ i, d ∈ T (z,i)} := by
  obtain ⟨z, hall, large⟩ := h T ht hc
  refine ⟨z, hall, ?_⟩
  intro small
  obtain ⟨k, hk⟩ := (small.image encode).bddAbove
  obtain ⟨a, ha⟩ := finite_outputs (k+1)
  obtain ⟨i, d, hd, b, hb, hr⟩ := large (a+1)
  have he : encode d ≤ k := hk ⟨d, ⟨i,hd⟩, rfl⟩
  exact Nat.not_lt_of_ge (ha d (Nat.lt_succ_of_le he) b hr) hb

/-- No bound on sizes or effective end-of-enumeration signal is required. -/
def FiniteMenu (P : ℕ → ℕ → Prop) : Prop :=
  ∃ R : ℕ × Code → Prop, REPred R ∧
    (∀ z, Set.Finite {d | R (z,d)}) ∧
    ∀ z, ∃ d, R (z,d) ∧ Compiler.Decides d (P z)

/-- Even a finite computably enumerable menu cannot always include a solver. -/
theorem Escapes.no_menu (h : Escapes P) : ¬ FiniteMenu P := by
  rintro ⟨R, hr, hfin, pick⟩
  let name (p : ℕ × ℕ) := (p.1, Jump.decodeCode p.2)
  have hn : Computable name := fst.pair (Jump.decodeCode_computable.comp snd)
  let T (p : ℕ × ℕ) :=
    (Part.assert (R (name p)) (fun _ => Part.some ())).map (fun _ => (name p).2)
  unfold REPred at hr
  have ht : Partrec T := (hr.comp hn).map (snd.comp (hn.comp fst))
  have mem (z i : ℕ) (d : Code) :
      d ∈ T (z,i) ↔ R (z,Jump.decodeCode i) ∧ Jump.decodeCode i = d := by
    simp [T, name, Part.mem_map_iff, Part.mem_assert_iff]
  have hc : Covers P T := by
    intro z
    obtain ⟨d, hd, ok⟩ := pick z
    exact ⟨encode d, d, (mem ..).mpr (by simp [hd]), ok⟩
  obtain ⟨z, _, inf⟩ := h.infinite ht hc
  apply inf
  apply (hfin z).subset
  rintro d ⟨i, hi⟩
  obtain ⟨hr', rfl⟩ := (mem ..).mp hi
  exact hr'

/-- The branch for an adaptive binary computation can be specified by its
answers in order, padded to the computable budget q z. No restriction is
placed on the choice of transcript. Even mutually inconsistent transcripts
may be used on different inputs. Replay is partial on wrong answers. -/
def BoundedAnswers (P : ℕ → ℕ → Prop) : Prop :=
  ∃ q : ℕ → ℕ, Computable q ∧ ∃ replay : ℕ × ℕ →. Code, Partrec replay ∧
    ∀ z, ∃ t < 2 ^ q z, ∃ d, d ∈ replay (z,t) ∧ Compiler.Decides d (P z)

private theorem binary_budget : Computable (fun n : ℕ => 2 ^ n) := by
  let step (_ : ℕ) (u : ℕ × ℕ) := u.2 * 2
  have hc : Computable₂ step := Primrec.nat_mul.to_comp.comp (snd.comp snd) (const 2)
  apply (Computable.nat_rec Computable.id (const 1) hc).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change _ * 2 = 2 ^ (n + 1)
    rw [Nat.pow_succ]
    exact congrArg (· * 2) ih

/-- There is no computable bound on the number of binary answers in
this replay model. No properties of the binary oracle are assumed. -/
theorem Escapes.no_bounded (h : Escapes P) : ¬ BoundedAnswers P := by
  rintro ⟨q, hq, replay, hr, pick⟩
  let T (p : ℕ × ℕ) := replay (p.1, p.2 % (2 ^ q p.1))
  have ht : Partrec T :=
    hr.comp (fst.pair (Primrec.nat_mod.to_comp.comp snd (binary_budget.comp (hq.comp fst))))
  have hc : Covers P T := by
    intro z
    obtain ⟨i, hi, d, hd, ok⟩ := pick z
    exact ⟨i, d, by simpa [T, Nat.mod_eq_of_lt hi] using hd, ok⟩
  obtain ⟨z, _, inf⟩ := h.infinite ht hc
  apply inf
  let branch (i : ℕ) := {d : Code | d ∈ replay (z,i)}
  have hb (i : ℕ) : (branch i).Finite :=
    Set.Subsingleton.finite (fun _ hx _ hy => Part.mem_unique hx hy)
  have hf := (Finset.range (2 ^ q z)).finite_toSet.biUnion
    (t := branch) (fun i _ => hb i)
  apply hf.subset
  rintro d ⟨i, hi⟩
  exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.mod_lt i (Nat.pow_pos (by decide : 0 < 2)))) hi

/-- One solver request decides infinitude, while binary replies with any
computable input-dependent budget do not suffice in the reverse direction. -/
theorem asymmetric_tail :
    OneCall Jump.tailQuery ∧ ¬ FiniteMenu Jump.tailQuery ∧ ¬ BoundedAnswers Jump.tailQuery :=
  ⟨one_tail, escapes_tail.no_menu, escapes_tail.no_bounded⟩

theorem asymmetric_line :
    OneCall (fun z => Compiler.Line (M.F z)) ∧
      ¬ FiniteMenu (fun z => Compiler.Line (M.F z)) ∧
      ¬ BoundedAnswers (fun z => Compiler.Line (M.F z)) :=
  ⟨one_line M, (escapes_line M).no_menu, (escapes_line M).no_bounded⟩

theorem asymmetric_witness :
    OneCall M.yes ∧ ¬ FiniteMenu M.yes ∧ ¬ BoundedAnswers M.yes :=
  ⟨one_witness M, (escapes_witness M).no_menu, (escapes_witness M).no_bounded⟩

end FixedQuery.One
