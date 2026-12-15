import FixedQuery.OneSupport
import FixedQuery.OneDomain
import FixedQuery.OneRace

/-!
# A single request for an ordinary solver decides infinitude

The request depends effectively on the input program and is fixed before
the solver is seen. The ordinary partial recursive postprocessor terminates
for every correct response, regardless of the index chosen by the compiler.
There is no need to evaluate the compiler on a second coefficient.
-/

namespace FixedQuery.One

open Nat.Partrec (Code)
open Encodable (encode)
open Interface.Representation

def Large (e d : Code) := ∃ i : ℕ, encode d ≤ i ∧ (e.eval i).Dom

/-- Finitely many halting inputs trigger only finitely many searches.
We need the existence of the bound, never its computation. -/
theorem reflect_infinite {e g : Code} (h : ∀ b, (g.eval b).Dom ↔ Extra e b)
    (hg : Runs.InfDomain g) : Runs.InfDomain e := by
  intro n
  by_contra hn
  obtain ⟨a, ha⟩ := finite_outputs n
  obtain ⟨b,hb,hg'⟩ := hg (a+1)
  obtain ⟨i,hi,c,hc,hy⟩ := (h b).mp hg'
  have small : i < n := Nat.lt_of_not_ge (fun h => hn ⟨i,h,hi⟩)
  exact (Nat.not_lt_of_ge (ha c (hc.trans_lt small) b hy)) hb

/-- For any correct reply, exactly one arm of the race succeeds.
A rejection by a program of sufficiently small code would create a
witness at least as large as its own rejected input. -/
theorem race_spec {α : Type} {S : First.System α} {e g d : Code}
    (h : ∀ b, (g.eval b).Dom ↔ Extra e b)
    (marks : Compiler.Marked g S) (ok : Compiler.Decides d (Compiler.Line S)) :
    (Large e d ↔ ¬ ((Compiler.reject d).eval 0).Dom) ∧
    (Large e d ↔ Runs.InfDomain e) := by
  have disjoint : Large e d → ¬ ((Compiler.reject d).eval 0).Dom := by
    rintro ⟨i,hi,he⟩ hr
    obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp hr
    have grow := (h b).mpr ⟨i,he,d,hi,hb⟩
    obtain ⟨x,hx,hl⟩ := (marks.hit b).mp grow
    exact rejected ok hb ⟨x,hx,hl ▸ marks.floor x hx⟩
  have back : ¬ ((Compiler.reject d).eval 0).Dom → Runs.InfDomain e := by
    intro hn
    apply reflect_infinite h
    apply (Compiler.all_iff marks).mp
    intro b
    by_contra no
    exact hn ((Compiler.reject_iff ok 0).mpr ⟨b,no⟩)
  exact ⟨⟨disjoint,fun hn => back hn (encode d)⟩,
    ⟨fun h => back (disjoint h),fun h => h (encode d)⟩⟩

/-- One computable request and one oracle-free postprocessor, with
universal quantification over all correct solver codes. -/
def OneCall (P : ℕ → ℕ → Prop) : Prop :=
  ∃ q : Code → ℕ, Computable q ∧ ∃ f : Code × Code →. ℕ, Partrec f ∧
    ∀ e d, Compiler.Decides d (P (q e)) →
      (f (e,d)).Dom ∧ (0 ∈ f (e,d) ↔ Runs.InfDomain e)

theorem one_marked {α : Type} (P : ℕ → ℕ → Prop)
    (key : Code → ℕ) (hk : Computable key)
    (S : Code → First.System α) (marks : ∀ c, Compiler.Marked c (S c))
    (eq : ∀ c b, P (key c) b ↔ Compiler.Line (S c) b) : OneCall P := by
  obtain ⟨g,hg,h⟩ := build
  obtain ⟨f,hf,race⟩ := race_exists
  refine ⟨fun e => key (g e), hk.comp hg, f, hf, fun e d ok => ?_⟩
  have dec : Compiler.Decides d (Compiler.Line (S (g e))) :=
    ⟨ok.total,fun b => (ok.spec b).trans (not_congr (eq _ _))⟩
  obtain ⟨he,hL⟩ := race_spec (h e) (marks _) dec
  obtain ⟨hd,hf'⟩ := race e d he
  exact ⟨hd,hf'.trans hL⟩

/-- This instance uses no recurrence or arithmetic assumptions. -/
theorem one_tail : OneCall Jump.tailQuery := by
  let S (e : Code) : First.System ℕ :=
    ⟨fun i => (e.eval i).Dom,fun _ => true,fun i => i⟩
  have marks (e : Code) : Compiler.Marked e (S e) :=
    ⟨id,fun i => ⟨fun h => ⟨i,h,rfl⟩,by rintro ⟨j,h,rfl⟩; exact h⟩,
      fun _ _ _ _ h => h,fun _ _ => le_rfl⟩
  apply one_marked _ encode Computable.encode S marks
  intro c b
  simp only [Jump.tailQuery, Jump.decodeCode_encode, Compiler.Line, First.System.Eligible, S]
  exact exists_congr fun _ => and_comm

variable {B n m : ℕ} (M : Numerical.Realization B n m)

/-- The existential initial-segment queries suffice. -/
theorem one_line : OneCall (fun z => Compiler.Line (M.F z)) :=
  one_marked _ (specialize B) (specialize_computable B)
    (fun c => M.F (specialize B c)) (M.marked standard) (fun _ _ => Iff.rfl)

/-- The request is at a positive-only specialization. It works unchanged
when the compiler is for the full two-record numerical family. -/
theorem one_witness : OneCall M.yes := by
  apply one_marked _ (specialize B) (specialize_computable B)
    (fun c => M.F (specialize B c)) (M.marked standard)
  intro c b
  rw [M.agrees, M.line]


/-- Without a solver reply, an ordinary computation guaranteed to return
on every e cannot perform the same test. -/
theorem no_zero_calls :
    ¬ ∃ f : Code →. ℕ, Partrec f ∧ ∀ e, (f e).Dom ∧ (0 ∈ f e ↔ Runs.InfDomain e) := by
  rintro ⟨f, hf, he⟩
  let d (x : ℕ) := (f (Jump.decodeCode x)).get (he _).1
  have eq (x : ℕ) : f (Jump.decodeCode x) = Part.some (d x) :=
    Part.eq_some_iff.mpr (Part.get_mem (he _).1)
  have hc : Nat.RecursiveIn {Jump.haltOracle} (fun x => Part.some (d x)) :=
    (Partrec.nat_iff.mp (hf.comp Jump.decodeCode_computable)).recursiveIn.of_eq eq
  apply Jump.beyond_halting
  apply Jump.normalize_inf hc
  intro x
  rw [← (he _).2, eq, Part.mem_some_iff, eq_comm]

/-- Every computable Π₂ problem inherits the same single-request bound. -/
theorem OneCall.transfer {P : ℕ → ℕ → Prop} (h : OneCall P)
    {X : Type} [Primcodable X] {R : X × ℕ → ℕ → Bool} (hr : Computable₂ R) :
    ∃ q : X → ℕ, Computable q ∧ ∃ f : X × Code →. ℕ, Partrec f ∧
      ∀ x d, Compiler.Decides d (P (q x)) →
        (f (x,d)).Dom ∧ (0 ∈ f (x,d) ↔ ∀ i, ∃ t, R (x,i) t = true) := by
  obtain ⟨q,hq,f,hf,ok⟩ := h
  obtain ⟨g,hg,he⟩ := Runs.piTwo_to_inf hr
  refine ⟨fun x => q (g x),hq.comp hg,fun p => f (g p.1,p.2),
    hf.comp ((hg.comp Computable.fst).pair Computable.snd),fun x d hd => ?_⟩
  obtain ⟨ht,hs⟩ := ok _ _ hd
  exact ⟨ht,hs.trans (he x).symm⟩

end FixedQuery.One
