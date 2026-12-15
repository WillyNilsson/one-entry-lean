import FixedQuery.One
import FixedQuery.JumpGeometry

/-!
# One compiler request recovers the complete finite graph

A budget is adequate when bounded evaluation already has every defined
input and output of a program. Report zero for an infinite domain, and
one plus the *least* adequate budget otherwise. The result is canonical
even though the compiler may return any correct code.

To obtain a bound, apply the rejection race to a program whose domain
records the stages at which new inputs first appear. In the finite case
the returned solver's code exceeds all such stages. The reverse reduction
runs bounded evaluation on the enumerator of a downward closed line.
-/

namespace FixedQuery.One
open Nat.Partrec (Code)
open Computable
open Encodable (encode)
open Interface.Representation

variable {e d : Code} {i k t : ℕ}

def Adequate (e : Code) (k : ℕ) :=
  ∀ i y, y ∈ e.eval i ↔ y ∈ Code.evaln k e i

/-- Zero is reserved for infinity. A reply of one encodes the empty graph. -/
def Profile (e : Code) : ℕ → Prop
  | 0 => Runs.InfDomain e
  | k+1 => Adequate e k ∧ ∀ j < k, ¬ Adequate e j

/-- In particular, all inputs occur strictly below the reported budget. -/
theorem Profile.graph (p : Profile e (k+1)) (i y : ℕ) :
    y ∈ e.eval i ↔ i < k ∧ y ∈ Code.evaln k e i := by
  rw [p.1 i y]
  exact ⟨fun h => ⟨Code.evaln_bound h,h⟩,And.right⟩

private def birth (p : Code × ℕ) (i : ℕ) : Bool :=
  (Code.evaln p.2 p.1 i).isSome && !(Code.evaln (p.2 - 1) p.1 i).isSome

private theorem birth_primrec : Primrec₂ birth := by
  open Primrec in
    exact Primrec.and.comp
      (option_isSome.comp (Code.primrec_evaln.comp
        (((Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)))
      (Primrec.not.comp (option_isSome.comp (Code.primrec_evaln.comp
        (((nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)).pair (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))))

private def arrival (p : Code × ℕ) : Bool :=
  birth p (Nat.findGreatest (fun i => birth p i = true) p.2)

private theorem arrival_primrec : Primrec arrival := by
  have hp : PrimrecRel (fun p i => birth p i = true) :=
    Primrec.eq.comp birth_primrec (Primrec.const true)
  exact birth_primrec.comp Primrec.id (Primrec.nat_findGreatest Primrec.snd hp)

private theorem birth_iff (e : Code) (k i : ℕ) :
    birth (e,k) i = true ↔ ∃ y, y ∈ Code.evaln k e i ∧ Code.evaln (k-1) e i = none := by
  simp only [birth, Bool.and_eq_true, Bool.not_eq_true', Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none, Option.isSome_iff_exists]
  exact ⟨fun ⟨⟨y,hy⟩,h⟩ => ⟨y,hy,h⟩,fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,h⟩⟩

private theorem arrive (h : birth (e,k) i = true) : arrival (e,k) = true := by
  obtain ⟨_,hy,_⟩ := (birth_iff ..).mp h
  exact Nat.findGreatest_spec (P := fun i => birth (e,k) i = true) (Code.evaln_bound hy).le h

private theorem born {y : ℕ} (h : y ∈ e.eval i) :
    ∃ k, arrival (e,k) = true ∧ y ∈ Code.evaln k e i := by
  have ex := Code.evaln_complete.mp h
  let k := Nat.find ex
  have hy : y ∈ Code.evaln k e i := Nat.find_spec ex
  refine ⟨k, arrive ((birth_iff e k i).mpr ⟨y,hy,?_⟩), hy⟩
  have hi := Code.evaln_bound hy
  cases hprev : Code.evaln (k-1) e i with
  | none => rfl
  | some v =>
    have hv : v ∈ Code.evaln (k-1) e i := hprev
    obtain rfl := Part.mem_unique (Code.evaln_sound hv) h
    exact (Nat.find_min ex (show k-1 < k by omega) hv).elim

private theorem adequate_iff (e : Code) (k : ℕ) :
    Adequate e k ↔ ∀ t > k, arrival (e,t) ≠ true := by
  constructor
  · intro h t ht a
    unfold arrival at a
    obtain ⟨v,hv,hn⟩ := (birth_iff ..).mp a
    have earlier := Code.evaln_mono (show k ≤ t-1 by omega) ((h _ v).mp (Code.evaln_sound hv))
    simp [hn] at earlier
  · refine fun bound i y => ⟨fun hy => ?_,Code.evaln_sound⟩
    obtain ⟨t,ht,hy⟩ := born hy
    exact Code.evaln_mono (le_of_not_gt (fun h => bound t h ht)) hy

private theorem finite_budget (e : Code) (n : ℕ) :
    ∃ k, ∀ i < n, ∀ y, y ∈ e.eval i → y ∈ Code.evaln k e i := by
  induction n with
  | zero => exact ⟨0,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    by_cases h : (e.eval n).Dom
    · obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp h
      obtain ⟨j,hj⟩ := Code.evaln_complete.mp hy
      refine ⟨max k j,fun i hi v hv => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Code.evaln_mono (le_max_left _ _) (hk i hlt v hv)
      · rw [Part.mem_unique hv hy]
        exact Code.evaln_mono (le_max_right _ _) hj
    · refine ⟨k,fun i hi v hv => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hk i hlt v hv
      · exact (h (Part.dom_iff_mem.mpr ⟨v,hv⟩)).elim

theorem finite_iff_adequate (e : Code) :
    ¬ Runs.InfDomain e ↔ ∃ k, Adequate e k := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := not_forall.mp h
    obtain ⟨k,hk⟩ := finite_budget e n
    refine ⟨k,fun i y => ⟨fun hy => hk i ?_ y hy,Code.evaln_sound⟩⟩
    exact Nat.lt_of_not_ge (fun h => hn ⟨i,h,Part.dom_iff_mem.mpr ⟨y,hy⟩⟩)
  · rintro ⟨k,hk⟩ h
    obtain ⟨i,hi,hd⟩ := h k
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
    exact hi.not_gt (Code.evaln_bound ((hk i y).mp hy))

theorem profile_unique (e : Code) : ∃! k, Profile e k := by
  classical
  by_cases h : Runs.InfDomain e
  · refine ⟨0,h,?_⟩
    rintro (_|k) hk
    · rfl
    · exact ((finite_iff_adequate e).mpr ⟨k,hk.1⟩ h).elim
  · have ex := (finite_iff_adequate e).mp h
    refine ⟨Nat.find ex + 1,⟨Nat.find_spec ex,fun _ hlt => Nat.find_min ex hlt⟩,?_⟩
    rintro (_|k) hk
    · exact (h hk).elim
    · exact congrArg Nat.succ (le_antisymm
        (le_of_not_gt (fun hlt => hk.2 _ hlt (Nat.find_spec ex))) (Nat.find_min' ex hk.1))

/-- Uniformly enumerate precisely the first-appearance stages. -/
private theorem arrival_factory :
    ∃ a : Code → Code, Computable a ∧
      ∀ e t, ((a e).eval t).Dom ↔ arrival (e,t) = true := by
  let R (p : Code × ℕ) (_ : ℕ) := arrival p
  have hc : Computable₂ R := arrival_primrec.to_comp.comp fst
  obtain ⟨a,ha,he⟩ :=
    Runs.specialize_domain (f := fun e t => Runs.witness R (e,t)) (Runs.witness_partrec hc)
  exact ⟨a,ha,fun e t => (he e t).trans
    ((Runs.witness_dom R _).trans ⟨fun ⟨_,h⟩ => h,fun h => ⟨0,h⟩⟩)⟩

private theorem arrivals_inf {a : Code}
    (h : ∀ t, (a.eval t).Dom ↔ arrival (e,t) = true) :
    Runs.InfDomain a ↔ Runs.InfDomain e := by
  constructor
  · intro inf
    by_contra finite
    obtain ⟨k,hk⟩ := (finite_iff_adequate e).mp finite
    obtain ⟨t,ht,hd⟩ := inf (k+1)
    exact (adequate_iff e k).mp hk _ ht ((h t).mp hd)
  · intro inf n
    obtain ⟨i,hi,hd⟩ := inf n
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨t,ht,he⟩ := born hy
    exact ⟨t,hi.trans (Code.evaln_bound he).le,(h t).mpr ht⟩

private def trim (p : Code × Code) (v : ℕ) : ℕ :=
  if v = 0 then 0 else
    Nat.findGreatest (fun k => arrival (p.1,k) = true) (encode p.2) + 1

private theorem trim_computable : Computable₂ trim := by
  have hp : PrimrecRel (fun p : Code × Code => fun k => arrival (p.1,k) = true) :=
    Primrec.eq.comp
      (arrival_primrec.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)) (Primrec.const true)
  have last := Primrec.nat_findGreatest (Primrec.encode.comp Primrec.snd) hp
  apply Computable₂.mk
  exact ((Primrec.eq.decide.to_comp.comp snd (const 0)).cond (const 0)
    (succ.comp (last.to_comp.comp fst))).of_eq fun _ => by simp [trim, Bool.cond_decide]

private theorem trim_profile {a : Code} {v : ℕ}
    (h : ∀ t, (a.eval t).Dom ↔ arrival (e,t) = true)
    (flag : v = 0 ↔ Large a d) (race : Large a d ↔ Runs.InfDomain a) :
    Profile e (trim (e,d) v) := by
  rw [trim]
  split
  · rename_i hz
    exact (arrivals_inf h).mp (race.mp (flag.mp hz))
  · rename_i hn
    have cap (t : ℕ) (ht : arrival (e,t) = true) : t < encode d :=
      Nat.lt_of_not_ge (fun hge => hn (flag.mpr ⟨t,hge,(h t).mpr ht⟩))
    let P := fun t => arrival (e,t) = true
    let k := Nat.findGreatest P (encode d)
    have m : k ≤ encode d ∧ (k ≠ 0 → P k) ∧ ∀ ⦃t⦄, k < t → t ≤ encode d → ¬P t :=
      Nat.findGreatest_eq_iff.mp rfl
    refine ⟨(adequate_iff e k).mpr (fun t ht ha => m.2.2 ht (cap t ha).le ha), ?_⟩
    exact fun j hj ha => (adequate_iff e j).mp ha k hj (m.2.1 (Nat.ne_of_gt ((Nat.zero_le j).trans_lt (show j < k from hj))))

/-- The compiler is a multivalued problem. Every correct reply must
give the same profile through the one fixed partial postprocessor. -/
def ToProfile (P : ℕ → ℕ → Prop) : Prop :=
  ∃ q : Code → ℕ, Computable q ∧ ∃ f : Code × Code →. ℕ, Partrec f ∧
    ∀ e d, Compiler.Decides d (P (q e)) →
      ∃ k, f (e,d) = Part.some k ∧ Profile e k ∧
        (¬ Runs.InfDomain e → Adequate e (encode d))

/-- The reverse direction gets just one profile value. The ordinary
postprocessor here is total even when that value was incorrect. -/
def FromProfile (P : ℕ → ℕ → Prop) : Prop :=
  ∃ q : ℕ → Code, Computable q ∧ ∃ f : ℕ × ℕ → Code, Computable f ∧
    ∀ z k, Profile (q z) k → Compiler.Decides (f (z,k)) (P z)

theorem to_profile_marked {α : Type} (P : ℕ → ℕ → Prop)
    (key : Code → ℕ) (hk : Computable key)
    (S : Code → First.System α) (marks : ∀ c, Compiler.Marked c (S c))
    (eq : ∀ c b, P (key c) b ↔ Compiler.Line (S c) b) : ToProfile P := by
  obtain ⟨a,ha,h⟩ := arrival_factory
  obtain ⟨g,hg,hg'⟩ := build
  obtain ⟨f,hf,race⟩ := race_exists
  have run : Partrec (fun p : Code × Code => f (a p.1,p.2)) :=
    hf.comp ((ha.comp fst).pair snd)
  refine ⟨fun e => key (g (a e)),hk.comp (hg.comp ha),
    fun p => (f (a p.1,p.2)).map (trim p),run.map trim_computable,fun e d ok => ?_⟩
  have dec : Compiler.Decides d (Compiler.Line (S (g (a e)))) :=
    ⟨ok.total,fun b => (ok.spec b).trans (not_congr (eq _ _))⟩
  obtain ⟨he,hL⟩ := race_spec (hg' (a e)) (marks _) dec
  obtain ⟨hd,hf'⟩ := race (a e) d he
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp hd
  rw [Part.eq_some_iff.mpr hv, Part.mem_some_iff] at hf'
  refine ⟨trim (e,d) v,?_,trim_profile (h e) (eq_comm.trans hf') hL,?_⟩
  · dsimp only
    rw [Part.eq_some_iff.mpr hv, Part.map_some]
  · intro finite
    refine (adequate_iff _ _).mpr (fun t ht ha => ?_)
    exact finite ((arrivals_inf (h e)).mp (hL.mp ⟨t,ht.le,(h e t).mpr ha⟩))

private def useProfile (p : Code × ℕ) (n : ℕ) : ℕ :=
  if p.2 = 0 then 1 else (Code.evaln (p.2 - 1) p.1 n).isSome.toNat

private theorem useProfile_computable : Computable₂ useProfile := by
  apply Computable₂.mk
  have b : Computable fun t : (Code × ℕ) × ℕ => t.1.2 := snd.comp fst
  have test := Code.primrec_evaln.to_comp.comp
    (((Primrec.nat_sub.to_comp.comp b (const 1)).pair (fst.comp fst)).pair snd)
  exact ((Primrec.eq.decide.to_comp.comp b (const 0)).cond (const 1)
    ((Primrec.dom_finite Bool.toNat).to_comp.comp (Primrec.option_isSome.to_comp.comp test))).of_eq
      fun _ => by simp [useProfile, Bool.cond_decide]

/-- Every uniformly c.e. family of initial segments can be compiled
from one request to the profile function. -/
theorem from_profile_initial {P : ℕ → ℕ → Prop} {T : ℕ × ℕ → ℕ → Bool}
    (down : ∀ x i j, i ≤ j → P x j → P x i)
    (hc : Computable₂ T) (ht : ∀ x i, P x i ↔ ∃ w, T (x,i) w = true) :
    FromProfile P := by
  obtain ⟨q,hq,h⟩ :=
    Runs.specialize_domain (f := fun x i => Runs.witness T (x,i)) (Runs.witness_partrec hc)
  have he (x i) : ((q x).eval i).Dom ↔ P x i :=
    (h x i).trans ((Runs.witness_dom T _).trans (ht x i).symm)
  obtain ⟨make,hm,ho⟩ := Runs.specialize_program
    (f := fun p n => Part.some (useProfile p n)) useProfile_computable.partrec
  refine ⟨q,hq,fun p => make (q p.1,p.2),hm.comp ((hq.comp fst).pair snd),
    fun x k hp => ⟨?_,?_⟩⟩
  · intro n
    dsimp only
    rw [ho]
    trivial
  · intro n
    dsimp only
    rw [ho, Part.mem_some_iff]
    cases k with
    | zero =>
      obtain ⟨i,hi,hd⟩ := (show Runs.InfDomain (q x) from hp) n
      simp [useProfile, down x n i hi ((he x i).mp hd)]
    | succ k =>
      have eval : (Code.evaln k (q x) n).isSome = true ↔ P x n := by
        rw [← he, Part.dom_iff_mem, Option.isSome_iff_exists]
        exact exists_congr fun y => (hp.1 n y).symm
      by_cases yes : P x n
      · simp [useProfile, yes, eval.mpr yes]
      · simp [useProfile, yes, Bool.eq_false_iff.mpr (mt eval.mp yes)]

/-- The canonical profile and compilation are equivalent with exactly
one request in either direction. -/
def ProfileEquivalent (P : ℕ → ℕ → Prop) : Prop := ToProfile P ∧ FromProfile P

theorem profile_tail : ProfileEquivalent Jump.tailQuery := by
  constructor
  · let S (e : Code) : First.System ℕ :=
      ⟨fun i => (e.eval i).Dom,fun _ => true,fun i => i⟩
    have marks (e : Code) : Compiler.Marked e (S e) :=
      ⟨id,fun i => ⟨fun h => ⟨i,h,rfl⟩,by rintro ⟨j,h,rfl⟩; exact h⟩,
        fun _ _ _ _ h => h,fun _ _ => le_rfl⟩
    apply to_profile_marked _ encode Computable.encode S marks
    intro c b
    simp only [Jump.tailQuery, Jump.decodeCode_encode, Compiler.Line, First.System.Eligible, S]
    exact exists_congr fun _ => and_comm
  · have hc : Computable₂ (fun p : ℕ × ℕ => Runs.haltTest (Jump.decodeCode p.1, p.2)) :=
      Runs.haltTest_computable.comp
        ((Jump.decodeCode_computable.comp (fst.comp fst)).pair (snd.comp fst)) snd
    refine from_profile_initial ?_ hc Jump.tail_ce
    rintro x i j hij ⟨t,ht,hd⟩
    exact ⟨t,hij.trans ht,hd⟩

variable {B n m : ℕ} (M : Numerical.Realization B n m)

theorem profile_line : ProfileEquivalent (fun z => Compiler.Line (M.F z)) := by
  obtain ⟨_,hc,he⟩ := Jump.line_ce M
  exact ⟨to_profile_marked _ (specialize B) (specialize_computable B)
    (fun c => M.F (specialize B c)) (M.marked standard) (fun _ _ => Iff.rfl),
    from_profile_initial (Jump.line_down M) hc he⟩

theorem profile_witness (hw : Jump.IndexWindow M) : ProfileEquivalent M.yes := by
  constructor
  · apply to_profile_marked _ (specialize B) (specialize_computable B)
      (fun c => M.F (specialize B c)) (M.marked standard)
    intro c b
    rw [M.agrees, M.line]
  · obtain ⟨q,hq,f,hf,ok⟩ := (profile_line M).2
    obtain ⟨hit,hc,hh⟩ := Jump.key_of_window M hw
    obtain ⟨make,hm,hs⟩ := Jump.key_factory hit hc
    refine ⟨q,hq,fun p => make (p.1,f p),hm.comp (fst.pair hf),fun z k hk => ?_⟩
    have out (b : ℕ) : ∃ t, (make (z,f (z,k))).eval b = Part.some (t % 2) ∧
        (t % 2 = 0 ↔ ¬ M.yes z b) := by
      obtain ⟨t,hr,hbit⟩ := Jump.read_key _ (M.perTag z) b (ok z k hk) (hh z)
      rw [M.agrees]
      exact ⟨t,hs _ _ _ _ hr,hbit⟩
    constructor
    · intro b
      obtain ⟨t,ht,_⟩ := out b
      dsimp only
      rw [ht]
      trivial
    · intro b
      obtain ⟨t,ht,hbit⟩ := out b
      dsimp only
      rw [ht, Part.mem_some_iff, eq_comm, hbit]

end FixedQuery.One
