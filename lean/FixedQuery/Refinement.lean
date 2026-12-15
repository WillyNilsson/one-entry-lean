import FixedQuery.Table

/-!
# Forgetting redundant fields of a threshold table

The refined key can contain both a sign and a residue for each row.
Projecting a *joint* key takes a supremum over its refinements. The
encoding follows `FixedQuery.Table`: `none` denotes infinity, and `some n`
denotes the integer cutoff `n - 1`. Thus `some 0` means impossible and a
strict query above a natural number `t` uses `allowed entry (t + 1)`.
-/

namespace FixedQuery.Refinement

open Table

variable {k r q : ℕ} {σ τ υ γ : Type}

/-- Maximum of two cutoffs, with infinity absorbing. -/
def joinEntry : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (max a b)
  | _, _ => none

theorem join_allowed (a b : Option ℕ) (t : ℕ) :
    allowed (joinEntry a b) t = true ↔ allowed a t = true ∨ allowed b t = true := by
  cases a <;> cases b <;> simp [joinEntry, allowed]

private theorem join_infinite (a b : Option ℕ) :
    joinEntry a b = none ↔ a = none ∨ b = none := by
  cases a <;> cases b <;> simp [joinEntry]

private theorem join_empty (a b : Option ℕ) :
    joinEntry a b = some 0 ↔ a = some 0 ∧ b = some 0 := by
  cases a <;> cases b <;> simp [joinEntry]

/-- Supremum over a finite list of refined keys. Duplicates are harmless. -/
def supremum (T : σ → Option ℕ) : List σ → Option ℕ
  | [] => some 0
  | s :: keys => joinEntry (T s) (supremum T keys)

theorem supremum_query (T : σ → Option ℕ) (keys : List σ) (t : ℕ) :
    allowed (supremum T keys) t = true ↔ ∃ s ∈ keys, allowed (T s) t = true := by
  induction keys with
  | nil => simp [supremum, allowed]
  | cons s keys ih => simp [supremum, join_allowed, ih]

theorem supremum_infinite (T : σ → Option ℕ) (keys : List σ) :
    supremum T keys = none ↔ ∃ s ∈ keys, T s = none := by
  induction keys with
  | nil => simp [supremum]
  | cons s keys ih => simp [supremum, join_infinite, ih]

theorem supremum_empty (T : σ → Option ℕ) (keys : List σ) :
    supremum T keys = some 0 ↔ ∀ s ∈ keys, T s = some 0 := by
  induction keys with
  | nil => simp [supremum]
  | cons s keys ih => simp [supremum, join_empty, ih]

/-- A sparse dictionary may omit any impossible key. -/
def Covers (T : Entries k σ) (keys : Mask k → List σ) : Prop :=
  ∀ I s, T I s ≠ some 0 → s ∈ keys I

variable [DecidableEq τ] {T : Entries k σ} {keys : Mask k → List σ}

/-- The reduced table takes a maximum over the entire fiber of a key. -/
def reduce (π : σ → τ) (T : Entries k σ) (keys : Mask k → List σ) : Entries k τ :=
  fun I p => supremum (T I) ((keys I).filter fun s => decide (π s = p))

theorem reduce_query (π : σ → τ) (hc : Covers T keys) (I : Mask k) (p : τ) (t : ℕ) :
    allowed (reduce π T keys I p) t = true ↔
      ∃ s, π s = p ∧ allowed (T I s) t = true := by
  simp only [reduce, supremum_query, List.mem_filter, decide_eq_true_iff]
  constructor
  · rintro ⟨s, ⟨_, hs⟩, ht⟩
    exact ⟨s, hs, ht⟩
  · rintro ⟨s, hs, ht⟩
    exact ⟨s, ⟨hc I s (by intro h; simp [h, allowed] at ht), hs⟩, ht⟩

theorem reduce_infinite (π : σ → τ) (hc : Covers T keys) (I : Mask k) (p : τ) :
    reduce π T keys I p = none ↔ ∃ s, π s = p ∧ T I s = none := by
  simp only [reduce, supremum_infinite, List.mem_filter, decide_eq_true_iff]
  constructor
  · rintro ⟨s, ⟨_, hs⟩, ht⟩
    exact ⟨s, hs, ht⟩
  · rintro ⟨s, hs, ht⟩
    exact ⟨s, ⟨hc I s (by simp [ht]), hs⟩, ht⟩

theorem reduce_empty (π : σ → τ) (hc : Covers T keys) (I : Mask k) (p : τ) :
    reduce π T keys I p = some 0 ↔ ∀ s, π s = p → T I s = some 0 := by
  simp only [reduce, supremum_empty, List.mem_filter, decide_eq_true_iff]
  constructor
  · intro h s hs
    by_contra ht
    exact ht (h s ⟨hc I s ht, hs⟩)
  · exact fun h s hs => h s hs.2

/-- The reduction is exact for every simultaneous pattern and lower bound,
with the same witness tuple as in the defining refined key. -/
theorem reduce_valid (π : σ → τ) (hc : Covers T keys)
    {summ : Mask k → Point k → σ} (hT : Valid summ T) :
    Valid (fun I y => π (summ I y)) (reduce π T keys) := by
  intro I p t
  rw [reduce_query π hc]
  constructor
  · rintro ⟨s, hs, ht⟩
    obtain ⟨y, hy, rfl⟩ := (hT I s t).mp ht
    exact ⟨y, hy, hs⟩
  · rintro ⟨y, hy, hs⟩
    exact ⟨summ I y, hs, (hT I _ _).mpr ⟨y, hy, rfl⟩⟩

private theorem entry_ext {a b : Option ℕ}
    (h : ∀ t, allowed a t = true ↔ allowed b t = true) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some n => specialize h n; simp [allowed] at h
  | some m =>
    cases b with
    | none => specialize h m; simp [allowed] at h
    | some n =>
      have hm := h m
      have hn := h n
      simp only [allowed, decide_eq_true_iff] at hm hn
      congr 1
      omega

/-- Equality of tables, including the distinction between an impossible key
and a key witnessed only at minimum zero. -/
theorem reduce_eq (π : σ → τ) (hc : Covers T keys)
    {summ : Mask k → Point k → σ} (hT : Valid summ T)
    {U : Entries k τ} (hU : Valid (fun I y => π (summ I y)) U) :
    reduce π T keys = U := by
  funext I p
  apply entry_ext
  intro t
  exact (reduce_valid π hc hT I p t).trans (hU I p t).symm

/-- Scanning the refined table while ignoring redundant fields is equivalent
to scanning the reduced one. This identity holds for any choice of scales. -/
theorem search_iff [Fintype σ] [Fintype τ] (π : σ → τ) (hc : Covers T keys)
    (v : ℕ → ℕ) (merge : Mask k → Point k → τ → υ) (accept : υ → Bool) :
    search (reduce π T keys) v merge accept = true ↔
      search T v (fun I x s => merge I x (π s)) accept = true := by
  unfold search
  rw [decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨j, I, x, p, ht, ha⟩
    obtain ⟨s, rfl, hs⟩ := (reduce_query π hc I p _).mp ht
    exact ⟨j, I, x, s, hs, ha⟩
  · rintro ⟨j, I, x, s, ht, ha⟩
    exact ⟨j, I, x, π s, (reduce_query π hc I _ _).mpr ⟨s, rfl, ht⟩, ha⟩

/-- The two row sets may overlap. Unary tags are always retained. -/
abbrev ReducedPattern (k q : ℕ) (γ : Type) (Js Jr : Finset (Fin r)) :=
  (↥Js → Ordering) × (↥Jr → Fin q) × (Fin k → γ)

def forget (Js Jr : Finset (Fin r)) (p : Pattern k r q γ) : ReducedPattern k q γ Js Jr :=
  (fun l => (p.1 l.val).1, fun l => (p.1 l.val).2, p.2)

/-- Section 4's reduced table, instantiated at the sign and residue fields
of the original row observations. -/
theorem row_table [DecidableEq γ] (Js Jr : Finset (Fin r))
    {B : ℕ} {A : Fin r → Row k} {hq : 0 < q} {tag : Fin k → ℕ → γ}
    {U : Entries k (Pattern k r q γ)} {stored : Mask k → List (Pattern k r q γ)}
    (hc : Covers U stored) (hU : Valid (summarize B A hq tag) U) :
    Valid (fun I y => forget Js Jr (summarize B A hq tag I y))
      (reduce (forget Js Jr) U stored) :=
  reduce_valid (forget Js Jr) hc hU

end FixedQuery.Refinement
