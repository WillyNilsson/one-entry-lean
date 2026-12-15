import FixedQuery.OneMenu

/-!
# Adaptive queries with a finite answer alphabet

The next partial computation takes the input and the entire history
(newest answer first). It may diverge, request an oracle value at any
natural index, or return an ordinary program. The budget counts only
actual oracle replies. There is no bound on sizes of requested indices
or on time between replies. The lower bound holds on arbitrarily large
inputs, even for an arbitrary oracle with a fixed finite answer alphabet.
-/

namespace FixedQuery.One.Adaptive

open Nat.Partrec (Code)
open Computable

variable {A : Type}

/-- An ordinary partial computation between oracle calls. A left result
requests an index, a right result returns a solver. -/
abbrev Procedure (A : Type) := ℕ × List A →. ℕ ⊕ Code

/-- A transcript can grow only after the actual next query has been
computed. The empty transcript is reached before the first call. -/
inductive Reached (p : Procedure A) (oracle : ℕ → A) (z : ℕ) : List A → Prop
  | start : Reached p oracle z []
  | ask {w i} (prev : Reached p oracle z w) (next : Sum.inl i ∈ p (z,w)) :
      Reached p oracle z (oracle i :: w)

/-- Correctness is required along the actual path. Replaying a different
sequence of answers need not return anything. -/
def Compiles (P : ℕ → ℕ → Prop) (p : Procedure A) (oracle : ℕ → A) : Prop :=
  ∀ z, ∃ w d, Reached p oracle z w ∧ Sum.inr d ∈ p (z,w) ∧ Compiler.Decides d (P z)

variable {P : ℕ → ℕ → Prop} {p : Procedure A} {oracle : ℕ → A}

private theorem finite_budget (hc : Compiles P p oracle) (n : ℕ) :
    ∃ K : ℕ, ∀ z < n, ∃ w : List A, w.length ≤ K ∧
      ∃ d, Sum.inr d ∈ p (z,w) ∧ Compiler.Decides d (P z) := by
  induction n with
  | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨w,d,_,hd,ok⟩ := hc n
    refine ⟨max K w.length,fun z hz => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hz) with rfl | lt
    · exact ⟨w,le_max_right _ _,d,hd,ok⟩
    obtain ⟨v,hv,rest⟩ := hK z lt
    exact ⟨v,hv.trans (le_max_left _ _),rest⟩

private theorem finite_lists [Finite A] (n : ℕ) :
    Set.Finite {w : List A | w.length ≤ n} := by
  induction n with
  | zero => simp
  | succ n ih =>
    let head (a : A) := List.cons a '' {w : List A | w.length ≤ n}
    have hs := (Set.finite_univ (α := A)).biUnion (t := head) (fun a _ => ih.image _)
    apply ((Set.finite_singleton []).union hs).subset
    rintro (_ | ⟨a,w⟩) h
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_biUnion (Set.mem_univ a) ⟨w,Nat.le_of_succ_le_succ h,rfl⟩)

private def extract (v : ℕ ⊕ Code) : Code := Sum.casesOn v (fun _ => Code.zero) id

variable [Primcodable A] [Finite A]

/-- At one input, even trying all short histories, including histories
inconsistent with the oracle, never produces a correct solver. -/
theorem missed (h : Escapes P) (hp : Partrec p) {q : ℕ → ℕ} (hq : Computable q) :
    ∃ z, ¬ ∃ w : List A, w.length ≤ q z ∧
      ∃ d, Sum.inr d ∈ p (z,w) ∧ Compiler.Decides d (P z) := by
  by_contra hm
  let word (i : ℕ) : List A := (Encodable.decode i).getD []
  let choose (u : ℕ × ℕ) := (u.1,(word u.2).take (q u.1))
  have hw : Computable word := Computable.decode.option_getD (const [])
  have hchoose : Computable choose :=
    fst.pair (Primrec.list_take.to_comp.comp (hq.comp fst) (hw.comp snd))
  let T (u : ℕ × ℕ) := (p (choose u)).map extract
  have he : Computable extract :=
    Computable.id.sumCasesOn (g := fun _ _ => Code.zero) (h := fun _ v => v)
      (const Code.zero).to₂ snd
  have ht : Partrec T := (hp.comp hchoose).map (he.comp snd)
  have hc : Covers P T := by
    intro z
    obtain ⟨w,hsize,d,hd,ok⟩ := not_not.mp (not_exists.mp hm z)
    refine ⟨Encodable.encode w,d,Part.mem_map_iff _ |>.mpr ⟨Sum.inr d,?_,rfl⟩,ok⟩
    simpa [choose, word, List.take_of_length_le hsize] using hd
  obtain ⟨z,_,inf⟩ := h.infinite ht hc
  apply inf
  let out (w : List A) := {d | d ∈ (p (z,w)).map extract}
  have fin (w : List A) : (out w).Finite :=
    Set.Subsingleton.finite (fun _ hx _ hy => Part.mem_unique hx hy)
  apply ((finite_lists (A := A) (q z)).biUnion (t := out) (fun w _ => fin w)).subset
  rintro d ⟨i,hi⟩
  exact Set.mem_biUnion (s := {w : List A | w.length ≤ q z}) (x := (word i).take (q z)) (t := out)
    (List.length_take_le _ _) hi

/-- Every correct adaptive procedure uses more than any prescribed
computable input-dependent budget on arbitrarily large inputs. In fact
at the exhibited input every possible successful transcript is long. -/
theorem arbitrarily_large (h : Escapes P) (hp : Partrec p) (hc : Compiles P p oracle)
    {q : ℕ → ℕ} (hq : Computable q) (n : ℕ) :
    ∃ z ≥ n, (∃ w d, Reached p oracle z w ∧ Sum.inr d ∈ p (z,w) ∧
      Compiler.Decides d (P z)) ∧ ∀ w d, Sum.inr d ∈ p (z,w) →
      Compiler.Decides d (P z) → q z < w.length := by
  obtain ⟨K,hK⟩ := finite_budget hc n
  obtain ⟨z,hz⟩ := missed h hp (Primrec.nat_max.to_comp.comp (const K) hq)
  refine ⟨z,?_,hc z,fun w d hd ok => ?_⟩
  · by_contra! small
    obtain ⟨w,hw,rest⟩ := hK z small
    exact hz ⟨w,hw.trans (le_max_left _ _),rest⟩
  · exact lt_of_not_ge (fun short => hz ⟨w,short.trans (le_max_right _ _),d,hd,ok⟩)

/-- The binary special case, stated directly for the active transcript. -/
theorem binary {p : Procedure Bool} {oracle : ℕ → Bool} (h : Escapes P)
    (hp : Partrec p) (hc : Compiles P p oracle)
    {q : ℕ → ℕ} (hq : Computable q) (n : ℕ) :
    ∃ z ≥ n, ∃ w d, Reached p oracle z w ∧ Sum.inr d ∈ p (z,w) ∧
      Compiler.Decides d (P z) ∧ q z < w.length := by
  obtain ⟨z,hz,⟨w,d,reach,out,ok⟩,large⟩ := arbitrarily_large h hp hc hq n
  exact ⟨z,hz,w,d,reach,out,ok,large w d out ok⟩

end FixedQuery.One.Adaptive
