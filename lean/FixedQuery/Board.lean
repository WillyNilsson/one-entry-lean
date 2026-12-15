import FixedQuery.Wiring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-! # Index coordinates of the marked system

There are four distinguished blocks (anchor, two boundaries, coefficient)
and seven blocks for each gate. Every block contains one working index and
all of its digit indices. There are no additional raw coordinates.
-/

namespace FixedQuery.Wiring
open Anchor

abbrev Place (l : ℕ) := (Bool × Bool) ⊕ (Fin l × Fin 7)
abbrev Board (h l : ℕ) := Place l → Stop h
abbrev Addr (h l : ℕ) := Place l × Option (Fin (h+2))
abbrev Pin (h l : ℕ) := Addr h l × Bool

variable {B K z h l : ℕ}

def root : Place l := .inl (false, false)
def left : Place l := .inl (false, true)
def right : Place l := .inl (true, false)
def mark : Place l := .inl (true, true)
def port (i : Fin l) (j : Fin 7) : Place l := .inr (i,j)

def address (b : Board h l) : Addr h l → ℕ
  | (p, none) => (b p).1
  | (p, some i) => (b p).2 i

theorem onto : Function.Surjective (address (h := h) (l := l)) := by
  intro f
  refine ⟨fun p => (f (p,none), fun i => f (p,some i)), ?_⟩
  funext ⟨p,o⟩
  cases o <;> rfl

def frame (b : Board h l) : Frame h :=
  ⟨(b root).1, (b root).2, (b left).1, (b right).1, (b left).2, (b right).2⟩

def values (b : Board h l) := wires (b root).2

def Base (B K : ℕ) (b : Board h l) : Prop :=
  (frame b).Rows B K ∧
  Work B (b root).1 (b root).2 (b mark).1 (b mark).2 ∧
  ∀ i j, Work B (b root).1 (b root).2 (b (port i j)).1 (b (port i j)).2

def move (B : ℕ) (i : Fin h) (b : Board h l) : Prop :=
  B ^ (b root).2 i.succ.castSucc = B * B ^ (b mark).2 i.castSucc.castSucc

def Match (B z : ℕ) (b : Board h l) : Prop :=
  z * term B (b root).1 = mass B (b mark).2

variable {b b' : Board h l}

theorem Base.work (a : Base B K b) (p : Place l) :
    Work B (b root).1 (b root).2 (b p).1 (b p).2 := by
  rcases p with ⟨_ | _, _ | _⟩ | ⟨i,j⟩
  · exact ⟨a.1.2.1, a.1.2.2.1⟩
  · exact ⟨a.1.2.2.2.pWindow, a.1.2.2.2.pRead⟩
  · exact ⟨a.1.2.2.2.wWindow, a.1.2.2.2.wRead⟩
  · exact a.2.1
  exact a.2.2 i j

theorem Base.code (hB : 1 < B) (a : Base B K b) {i : Fin h}
    (m : move B i b) (e : Match B z b) : z = B ^ values b i :=
  ((a.1.external_iff hB a.2.1 i z).mp ⟨m,e⟩).2

theorem Base.same (hB : 1 < B) (a : Base B K b) (a' : Base B K b')
    (e : term B (b root).1 = term B (b' root).1) : values b = values b' := by
  have he := (term_strictMono hB).injective e
  have hy : AnchorRows B K (b root).1 (b' root).2 := by rw [he]; exact a'.1.1
  have eq : (b root).2 = (b' root).2 := a.1.1.unique hB hy
  exact congrArg wires eq

theorem Base.bounds (hB : 1 < B) (hK : 2 ≤ K) (a : Base B K b)
    (t : Fin h) (j : Addr h l) :
    3 ≤ address b j ∧ values b t ≤ address b j - 1 ∧ address b j ≤ 3 * (b root).1 := by
  rcases j with ⟨p,j⟩
  obtain ⟨D,c,d⟩ := decode hB (show AnchorRows B K (b root).1 (b root).2 from a.1.1)
  have w := a.work p
  obtain ⟨hN,hm,hy,hg⟩ := d.growth hB hK w
  have hd := d.index_bound hB
  have hu := ((d.window_iff hB).mp w.window).2
  have hv : values b = wires c := by rw [values, d.digits, wires_shift]
  rw [hv]
  rcases j with _ | j
  · have := (hg t).2.1
    change 3 ≤ (b p).1 ∧ _ ≤ (b p).1 - 1 ∧ (b p).1 ≤ _
    omega
  · have := (hg t).2.2 j
    have hh := hy j
    have eq := congrFun ((d.work_iff hB).mp w).2.2 j
    have hl : c j ≤ top c := d.ordered.monotone (Fin.le_last _)
    change (b p).2 j = (b p).1 + D + c j at eq
    change 3 ≤ (b p).2 j ∧ _ ≤ (b p).2 j - 1 ∧ (b p).2 j ≤ _
    omega

theorem Base.pin_bounds (hB : 1 < B) (hK : 2 ≤ K) (a : Base B K b)
    (t : Fin h) (j : Pin h l) : ∃ k, values b t ≤ k ∧ k ≤ 3 * (b root).1 ∧
      packed B address b j = term B k := by
  obtain ⟨_,hg,hu⟩ := a.bounds hB hK t j.1
  unfold packed
  split
  · exact ⟨_,by omega,hu,rfl⟩
  · exact ⟨_,hg,by omega,rfl⟩

theorem seen (B : ℕ) (p : Place l) :
    Seen (Basic B address) B (fun b : Board h l => b p) := by
  exact ⟨.base ⟨(p,none),.inl rfl⟩, .base ⟨(p,none),.inr rfl⟩,
    fun j => .base ⟨(p,some j),.inr rfl⟩⟩

end FixedQuery.Wiring
