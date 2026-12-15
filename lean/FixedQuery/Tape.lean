import FixedQuery.Clock

/-!
# Deterministic multitape machines for the time lower bound

A description consists of the initial state, the number of work tapes and
a finite transition table. Symbols and states have natural-number names.
The finite table supplies all symbols that can be written and all target
states. The input tape is read-only. Heads on all tapes move synchronously.
-/

namespace FixedQuery.Tape

open First

/-- Two stacks, nearest cell first, with the scanned cell in the middle.
Outside the stored region both directions are blank (symbol zero). -/
abbrev Track := List ℕ × ℕ × List ℕ
abbrev Move := Option Bool
abbrev Write := ℕ × Move
abbrev Key := ℕ × ℕ × List ℕ
abbrev Action := ℕ × Move × List Write
abbrev Table := List (Key × Action)
abbrev Machine := ℕ × ℕ × Table
abbrev Config := ℕ × Track × List Track

def blank : Track := ([], 0, [])

/-- Bit position i from the right. Zero and one have tape names 1 and 2. -/
def digit (b i : ℕ) := (b / 2 ^ i % 2).succ

def word (b : ℕ) : List ℕ := (List.range (bits b)).reverse.map (digit b)

def load (s : List ℕ) : Track := ([], s.headI, s.tail)

def initial (M : Machine) (b : ℕ) : Config :=
  (M.1, load (word b), (List.range M.2.1).map (fun _ => blank))

def left (t : Track) : Track := (t.1.tail, t.1.headI, t.2.1 :: t.2.2)
def right (t : Track) : Track := (t.2.1 :: t.1, t.2.2.headI, t.2.2.tail)

/-- None stays, false moves left, true moves right. -/
def shift (t : Track) (d : Move) : Track :=
  Option.casesOn d t (fun b => cond b (right t) (left t))

def write (t : Track) (a : Write) : Track :=
  shift (t.1, a.1, t.2.2) a.2

def parallel (w : List Track) (a : List Write) : List Track :=
  (List.range w.length).map fun i => write (w.getD i blank) (a.getD i (0, none))

def key (q : Config) : Key := (q.1, q.2.1.2.1, q.2.2.map (fun t => t.2.1))

def applyAction (q : Config) (a : Action) : Config :=
  (a.1, shift q.2.1 a.2.1, parallel q.2.2 a.2.2)

/-- The first matching row specifies a simultaneous transition. Without
a match, the machine loops. Missing work instructions write a blank and
stay put, and extra work instructions are ignored. -/
def lookup {α β : Type} [DecidableEq α] (k : α) (table : List (α × β)) :=
  table.lookup k

def transition (M : Machine) (q : Config) : Config :=
  Option.casesOn (lookup (key q) M.2.2) q (applyAction q)

/-- State 0 rejects and state 1 accepts. All others continue. -/
def read (q : Config) : Option Bool :=
  if q.1 = 0 then some false else if q.1 = 1 then some true else none

/-- Every natural number denotes a finite description, with a looping
machine as the fallback for an invalid code. -/
def machine (k : ℕ) : Machine := (Encodable.decode k : Option Machine).getD (2, 0, [])

theorem machine_encode (M : Machine) : machine (Encodable.encode M) = M := by
  simp [machine]

section Effective

open Primrec

private theorem powers : Primrec (fun n : ℕ => 2 ^ n) := by
  apply (nat_iterate Primrec.id (const 1) (nat_mul.comp Primrec.snd (const 2)).to₂).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fun u : ℕ => u * 2)^[n + 1] 1 = _
    change (fun u : ℕ => u * 2)^[n] 1 = _ at ih
    rw [Function.iterate_succ_apply', ih, Nat.pow_succ]

private theorem digit_prim : Primrec₂ digit :=
  succ.comp (nat_mod.comp (nat_div.comp fst (powers.comp snd)) (const 2))

private theorem word_comp : Computable word := by
  have p : Primrec₂ (fun b n : ℕ => (List.range n).reverse.map (digit b)) := by
    apply Primrec₂.mk
    exact (list_reverse.comp (list_range.comp snd)).list_map
      (digit_prim.comp (fst.comp fst) snd)
  exact p.to_comp.comp Computable.id Emission.bits_computable

private theorem load_prim : Primrec load :=
  (const []).pair (list_headI.pair list_tail)

private theorem initial_comp : Computable₂ initial := by
  have work : Primrec (fun n => (List.range n).map (fun _ => blank)) :=
    list_range.list_map (Primrec₂.const _)
  exact (Computable.fst.comp Computable.fst).pair
    ((load_prim.to_comp.comp (word_comp.comp Computable.snd)).pair
      (work.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))))

private theorem left_prim : Primrec left :=
  (list_tail.comp fst).pair ((list_headI.comp fst).pair
    (list_cons.comp (fst.comp snd) (snd.comp snd)))

private theorem right_prim : Primrec right :=
  (list_cons.comp (fst.comp snd) fst).pair ((list_headI.comp (snd.comp snd)).pair
    (list_tail.comp (snd.comp snd)))

private theorem shift_prim : Primrec₂ shift := by
  apply Primrec₂.mk
  exact snd.option_casesOn fst (g := fun p : Track × Move => fun b : Bool =>
    cond b (right p.1) (left p.1))
    (snd.cond (right_prim.comp (fst.comp fst)) (left_prim.comp (fst.comp fst)))

private theorem write_prim : Primrec₂ write :=
  shift_prim.comp ((fst.comp fst).pair ((fst.comp snd).pair (snd.comp (snd.comp fst))))
    (snd.comp snd)

private theorem parallel_prim : Primrec₂ parallel := by
  apply Primrec₂.mk
  exact (list_range.comp (list_length.comp fst)).list_map
    (write_prim.comp ((list_getD blank).comp (fst.comp fst) snd)
      ((list_getD (0, none)).comp (snd.comp fst) snd))

private theorem key_prim : Primrec key :=
  fst.pair ((fst.comp (snd.comp (fst.comp snd))).pair
    ((snd.comp snd).list_map (fst.comp (snd.comp snd)).to₂))

private theorem action_prim : Primrec₂ applyAction :=
  (fst.comp snd).pair
    ((shift_prim.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd))).pair
      (parallel_prim.comp (snd.comp (snd.comp fst)) (snd.comp (snd.comp snd))))

private theorem transition_prim : Primrec₂ transition := by
  have find : Primrec₂ (lookup (α := Key) (β := Action)) := listLookup
  apply Primrec₂.mk
  exact (find.comp (key_prim.comp snd) (snd.comp (snd.comp fst))).option_casesOn snd
    (action_prim.comp (snd.comp fst) snd)

private theorem read_prim : Primrec read :=
  Primrec.ite (Primrec.eq.comp fst (const 0)) (const (some false))
    (Primrec.ite (Primrec.eq.comp fst (const 1)) (const (some true)) (const none))

private theorem machine_prim : Primrec machine :=
  option_getD.comp Primrec.decode (const (2, 0, []))

end Effective

def numbering : Clock.Numbering Config where
  start k := initial (machine k)
  step k := transition (machine k)
  read := read
  start_comp := initial_comp.comp (machine_prim.to_comp.comp Computable.fst) Computable.snd
  step_comp := transition_prim.to_comp.comp (machine_prim.to_comp.comp Computable.fst) Computable.snd
  read_comp := read_prim.to_comp

/-- The input has exactly the bit length used in the lower bound. -/
theorem word_length (b : ℕ) : (word b).length = bits b := by
  simp [word]

theorem zero_word : word 0 = [1] := by decide

/-- The input is most significant bit first, shifting each digit by one
to reserve the name 0 for blank. -/
theorem word_get (b i : ℕ) (h : i < (word b).length) :
    (word b)[i] = digit b (bits b - 1 - i) := by
  simp [word, List.getElem_reverse]

theorem leading_one (b : ℕ) (hb : 0 < b) :
    (word b)[0]? = some 2 := by
  have hp := Nat.size_pos.mpr hb
  have hw : 0 < (word b).length := by rw [word_length, bits]; omega
  have hl : 2 ^ (b.size - 1) ≤ b := Nat.lt_size.mp (by omega)
  have hu : b < 2 * 2 ^ (b.size - 1) := by
    rw [Nat.mul_comm, ← Nat.pow_succ, show (b.size - 1).succ = b.size by omega]
    exact Nat.lt_size_self _
  have div : b / 2 ^ (b.size - 1) = 1 :=
    Nat.div_eq_of_lt_le (by simpa using hl) hu
  rw [List.getElem?_eq_getElem hw, word_get, bits, max_eq_right hp, Nat.sub_zero, digit, div]

/-- The native machine time index counts transitions, starting at zero. -/
def state (M : Machine) (b t : ℕ) : Config := (transition M)^[t] (initial M b)

theorem state_succ (M : Machine) (b t : ℕ) :
    state M b (t+1) = transition M (state M b t) :=
  Function.iterate_succ_apply' _ _ _

/-- A model with finite alphabets and control, even though different
descriptions can use arbitrarily many natural-number names. -/
def alphabet (M : Machine) : List ℕ :=
  0 :: 1 :: 2 :: M.2.2.flatMap (fun row => row.2.2.2.map Prod.fst)

def control (M : Machine) : List ℕ :=
  0 :: 1 :: M.1 :: M.2.2.map (fun row => row.2.1)

def Uses (s : List ℕ) (t : Track) : Prop :=
  (∀ a ∈ t.1, a ∈ s) ∧ t.2.1 ∈ s ∧ ∀ a ∈ t.2.2, a ∈ s

def Valid (M : Machine) (q : Config) : Prop :=
  q.1 ∈ control M ∧ Uses [0,1,2] q.2.1 ∧ q.2.2.length = M.2.1 ∧
  ∀ t ∈ q.2.2, Uses (alphabet M) t

private theorem top_mem {l s : List ℕ} (h0 : 0 ∈ s) (h : ∀ a ∈ l, a ∈ s) :
    l.headI ∈ s := by
  cases l with
  | nil => exact h0
  | cons a l => exact h a (by simp)

private theorem uses_shift {s : List ℕ} {t : Track} (h0 : 0 ∈ s)
    (ht : Uses s t) (d : Move) : Uses s (shift t d) := by
  rcases ht with ⟨hl, hc, hr⟩
  rcases d with _ | (_ | _)
  · exact ⟨hl,hc,hr⟩
  · refine ⟨fun a ha => hl a (List.mem_of_mem_tail ha), top_mem h0 hl, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hc
    · exact hr _ ha
  · refine ⟨?_, top_mem h0 hr, fun a ha => hr a (List.mem_of_mem_tail ha)⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hc
    · exact hl _ ha

private theorem uses_blank (M : Machine) : Uses (alphabet M) blank := by
  simp [Uses, alphabet, blank]

private theorem initial_valid (M : Machine) (b : ℕ) : Valid M (initial M b) := by
  have hw : ∀ a ∈ word b, a ∈ ([0,1,2] : List ℕ) := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    simp [digit]
    omega
  refine ⟨by simp [initial, control], ?_, by simp [initial], ?_⟩
  · exact ⟨by simp [initial, load], top_mem (by simp) hw,
      fun a ha => hw a (List.mem_of_mem_tail ha)⟩
  · intro t ht
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
    exact uses_blank M

private theorem getD_mem {α : Type} (P : α → Prop) (l : List α) (a : α)
    (h : ∀ x ∈ l, P x) (h0 : P a) (i : ℕ) : P (l.getD i a) := by
  rw [List.getD_eq_getElem?_getD]
  cases he : l[i]? with
  | none => exact h0
  | some x => exact h x (List.mem_of_getElem? he)

private theorem lookup_mem {α β : Type} [DecidableEq α] {l : List (α × β)}
    {k : α} {a : β} (h : lookup k l = some a) : (k,a) ∈ l := by
  obtain ⟨u,v,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem next_valid {M : Machine} {q : Config} (hq : Valid M q) :
    Valid M (transition M q) := by
  unfold transition
  cases h : lookup (key q) M.2.2 with
  | none => exact hq
  | some a =>
    have row := lookup_mem h
    have hz : 0 ∈ alphabet M := by simp [alphabet]
    have writ : ∀ x ∈ a.2.2, x.1 ∈ alphabet M := by
      intro x hx
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨_, row, List.mem_map.mpr ⟨x, hx, rfl⟩⟩
    change Valid M (applyAction q a)
    refine ⟨?_, uses_shift (by simp) hq.2.1 _, ?_, ?_⟩
    · apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨_,row,rfl⟩
    · simp [applyAction, parallel, hq.2.2.1]
    · intro t ht
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      have hw := getD_mem (Uses (alphabet M)) q.2.2 blank hq.2.2.2 (uses_blank M) i
      have hs := getD_mem (fun x : Write => x.1 ∈ alphabet M) a.2.2 (0,none) writ hz i
      unfold write
      apply uses_shift hz
      exact ⟨hw.1,hs,hw.2.2⟩

/-- At every time, all control states and work symbols in use belong
to fixed finite lists determined by the machine alone. The read-only
input has only the blank and the two digit symbols. The number of
work tapes never changes. -/
theorem finite_resources (M : Machine) (b t : ℕ) : Valid M (state M b t) := by
  induction t with
  | zero => exact initial_valid M b
  | succ t ih => rw [state_succ]; exact next_valid ih

theorem exact_steps (M : Machine) (b t : ℕ) :
    numbering.state (Encodable.encode M) b t = state M b t := by
  simp [Clock.Numbering.state, numbering, machine_encode, state]

def HaltAt (M : Machine) (b t : ℕ) (v : Bool) : Prop :=
  read (state M b t) = some v ∧ ∀ i < t, read (state M b i) = none

/-- Includes an immediate answer in the initial state. The simulator
reports the first result even if the table contains rows for halting states. -/
theorem sim_iff (M : Machine) (b t : ℕ) (v : Bool) :
    numbering.sim (Encodable.encode M) b t = some v ↔ ∃ i ≤ t, HaltAt M b i v := by
  rw [numbering.sim_some_iff]
  simp only [Clock.Numbering.HaltAt, exact_steps, HaltAt]
  rfl

def CorrectWithin (M : Machine) (b t : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ i ≤ t, ∃ v, HaltAt M b i v ∧ (P b ↔ v = true)

theorem correct_iff (M : Machine) (b t : ℕ) (P : ℕ → Prop) :
    numbering.CorrectWithin (Encodable.encode M) b t P ↔ CorrectWithin M b t P := by
  simp only [Clock.Numbering.CorrectWithin, Clock.Numbering.HaltAt, exact_steps,
    CorrectWithin, HaltAt]
  rfl

def EventuallyDecides (M : Machine) (P : ℕ → Prop) (f : ℕ → ℕ) : Prop :=
  ∃ c N : ℕ, ∀ b, N ≤ bits b → CorrectWithin M b (c * (1 + f (bits b))) P

/-- Specialization to finite multitape machine descriptions, counting
actual transitions on canonical binary input. -/
theorem hard_coefficient {B n m : ℕ} (R : Numerical.Realization B n m)
    {f : ℕ → ℕ} (hf : Computable f) :
    ∃ z, (∃ p : Nat.Partrec.Code, z = Interface.coefficient B p) ∧
      (∀ b, ∃! q : Bool × (Bool → Raw.Fields n m), R.win z q.1 b q.2) ∧
      (∀ j b w, R.win z j b w →
        f (bits b) < ((w true).l (R.data z).a).size ∨
        f (bits b) < ((w true).r (R.data z).d).size) ∧
      (∀ M c N, ∃ b ≥ N, N ≤ bits b ∧
        ¬CorrectWithin M b (c * (1 + f (bits b))) (R.yes z)) ∧
      ∀ M, ¬EventuallyDecides M (R.yes z) f := by
  obtain ⟨z, hp, hu, hs, late, slow⟩ := numbering.hard_coefficient R hf
  refine ⟨z, hp, hu, hs, ?_, ?_⟩
  · intro M c N
    obtain ⟨b, hb, hl, hbad⟩ := late (Encodable.encode M) c N
    exact ⟨b, hb, hl, fun h => hbad ((correct_iff _ _ _ _).mpr h)⟩
  · rintro M ⟨c, N, fast⟩
    exact slow (Encodable.encode M) ⟨c, N, fun b hb => (correct_iff _ _ _ _).mpr (fast b hb)⟩

end FixedQuery.Tape
