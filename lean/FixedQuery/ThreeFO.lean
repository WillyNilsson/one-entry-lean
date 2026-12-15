import FixedQuery.Three

/-!
# First-order transfer for three named indices

The target language has addition, numerals, order and `n ↦ B^n`. The source
also allows homogeneous sign tests on three arguments, with arbitrary fixed
integer coefficients at each occurrence. Both languages admit unrestricted
Boolean combinations and quantification. The last theorem converts a decision
procedure for the target into a decision procedure for the source.
-/

namespace FixedQuery.Three

abbrev Env := ℕ → ℕ

/-- De Bruijn index zero denotes the innermost bound variable. -/
def bind (ρ : Env) (x : ℕ) : Env
  | 0 => x
  | i + 1 => ρ i

inductive Term where
  | var (i : ℕ)
  | num (k : ℕ)
  | add (x y : Term)
  | exp (x : Term)

def Term.val (B : ℕ) (ρ : Env) : Term → ℕ
  | .var i => ρ i
  | .num k => k
  | .add x y => x.val B ρ + y.val B ρ
  | .exp x => B ^ x.val B ρ

/-- Move a term through the two new gap quantifiers. -/
def Term.lift : Term → Term
  | .var i => .var (i + 2)
  | .num k => .num k
  | .add x y => .add x.lift y.lift
  | .exp x => .exp x.lift

private theorem lift_val (B : ℕ) (ρ : Env) (d e : ℕ) (x : Term) :
    x.lift.val B (bind (bind ρ d) e) = x.val B ρ := by
  induction x <;> simp_all [Term.lift, Term.val, bind]

/-- Fixed multiplication is repeated addition in the target syntax. -/
def Term.times (x : Term) : ℕ → Term
  | 0 => .num 0
  | n + 1 => .add (x.times n) x

private theorem times_val (B : ℕ) (ρ : Env) (x : Term) (n : ℕ) :
    (x.times n).val B ρ = n * x.val B ρ := by
  induction n with
  | zero => simp [Term.times, Term.val]
  | succ n ih => rw [Term.times, Term.val, ih, Nat.succ_mul]

/-- Formula syntax parameterized by the stock of additional atomic tests. -/
inductive Formula (E : Type) where
  | eq (x y : Term)
  | le (x y : Term)
  | test (p : E)
  | both (p q : Formula E)
  | either (p q : Formula E)
  | neg (p : Formula E)
  | ex (p : Formula E)

def Sat {E : Type} (B : ℕ) (rel : E → Env → Prop) (ρ : Env) : Formula E → Prop
  | .eq x y => x.val B ρ = y.val B ρ
  | .le x y => x.val B ρ ≤ y.val B ρ
  | .test p => rel p ρ
  | .both p q => Sat B rel ρ p ∧ Sat B rel ρ q
  | .either p q => Sat B rel ρ p ∨ Sat B rel ρ q
  | .neg p => ¬ Sat B rel ρ p
  | .ex p => ∃ x, Sat B rel (bind ρ x) p

/-- Three signed coefficients and three index terms. Missing arguments
can be given coefficient zero. -/
structure Triple where
  a : ℤ
  b : ℤ
  c : ℤ
  x : Term
  y : Term
  z : Term

def Triple.holds (B : ℕ) (p : Triple) (ρ : Env) : Prop :=
  0 ≤ row B p.a p.b p.c (p.x.val B ρ) (p.y.val B ρ) (p.z.val B ρ)

abbrev Base := Formula Empty
abbrev Source := Formula Triple

def baseSat (B : ℕ) (ρ : Env) (p : Base) : Prop :=
  Sat B (fun t => nomatch t) ρ p

def sourceSat (B : ℕ) (ρ : Env) (p : Source) : Prop :=
  Sat B (Triple.holds B) ρ p

/-- Positive part of the linear expression in a leaf. -/
def side (u v w : ℤ) (m g : Term) : Term :=
  .add (.add (m.times u.toNat) (g.times v.toNat)) (.num w.toNat)

private theorem side_sign (u v w : ℤ) (m g : ℕ) :
    ((-u).toNat * m + (-v).toNat * g + (-w).toNat ≤
      u.toNat * m + v.toNat * g + w.toNat) ↔
      0 ≤ u * m + v * g + w := by
  have split (t : ℤ) : (t.toNat : ℤ) = (-t).toNat + t := by omega
  rw [← Int.ofNat_le, Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
    Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
    split u, split v, split w, add_mul, add_mul]
  omega

private def gapTerm : Gap → Term
  | .lower => .var 1
  | .upper => .var 0

/-- Formulas below the two gap binders use variable 1 for the lower gap
and variable 0 for the upper gap. -/
def Code.formula (m : Term) : Code → Base
  | .leaf u v w =>
    .le (side (-u) (-v) (-w) m (.exp (.var 1))) (side u v w m (.exp (.var 1)))
  | .branch g k yes no =>
    let cond : Base := .eq (gapTerm g) (.num k)
    .either (.both cond (yes.formula m)) (.both (.neg cond) (no.formula m))

private theorem code_correct (B : ℕ) (ρ : Env) (m : Term) (d e : ℕ) (t : Code) :
    baseSat B (bind (bind ρ d) e) (t.formula m.lift) ↔
      0 ≤ t.eval B (m.val B ρ) d e := by
  unfold baseSat
  induction t with
  | leaf u v w =>
    simp only [Code.formula, Sat, side, Term.val, times_val, lift_val, bind, side_sign,
      Int.natCast_pow, Code.eval]
  | branch g k yes no ih₁ ih₂ =>
    have hg : (gapTerm g).val B (bind (bind ρ d) e) = g.get d e := by cases g <;> rfl
    simp only [Code.formula, Sat, ih₁, ih₂, hg, Term.val, Code.eval]
    split <;> simp_all

/-- A fixed ordering is expressed by the two gap equations. -/
def piece (B : ℕ) (a b c : ℤ) (x y z : Term) : Base :=
  .ex (.ex (.both (.eq (.add z.lift (.var 1)) y.lift)
    (.both (.eq (.add y.lift (.var 0)) x.lift) ((sorted B a b c).formula z.lift))))

variable {B : ℕ}

private theorem piece_correct (hB : 2 ≤ B) (ρ : Env) (a b c : ℤ) (x y z : Term) :
    baseSat B ρ (piece B a b c x y z) ↔
      z.val B ρ ≤ y.val B ρ ∧ y.val B ρ ≤ x.val B ρ ∧
      0 ≤ row B a b c (x.val B ρ) (y.val B ρ) (z.val B ρ) := by
  change (∃ d e, z.lift.val B (bind (bind ρ d) e) + d = y.lift.val B (bind (bind ρ d) e) ∧
    y.lift.val B (bind (bind ρ d) e) + e = x.lift.val B (bind (bind ρ d) e) ∧
    baseSat B (bind (bind ρ d) e) ((sorted B a b c).formula z.lift)) ↔ _
  simp only [lift_val, code_correct, sorted_correct hB]
  constructor
  · rintro ⟨d, e, hd, he, h⟩
    rw [hd, he] at h
    exact ⟨by omega, by omega, h⟩
  · rintro ⟨hy, hx, h⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hy
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hx
    exact ⟨d, e, hd.symm, he.symm, by rwa [← hd, ← he]⟩

/-- Try all orderings, permuting coefficients together with their indices. -/
def eliminate (B : ℕ) (p : Triple) : Base :=
  .either (piece B p.a p.b p.c p.x p.y p.z)
  (.either (piece B p.a p.c p.b p.x p.z p.y)
  (.either (piece B p.b p.a p.c p.y p.x p.z)
  (.either (piece B p.b p.c p.a p.y p.z p.x)
  (.either (piece B p.c p.a p.b p.z p.x p.y)
    (piece B p.c p.b p.a p.z p.y p.x)))))

private theorem sat_either (B : ℕ) (ρ : Env) (p q : Base) :
    baseSat B ρ (.either p q) ↔ baseSat B ρ p ∨ baseSat B ρ q := Iff.rfl

theorem eliminate_correct (hB : 2 ≤ B) (ρ : Env) (p : Triple) :
    baseSat B ρ (eliminate B p) ↔ p.holds B ρ := by
  rcases p with ⟨a, b, c, u, v, w⟩
  let x := u.val B ρ
  let y := v.val B ρ
  let z := w.val B ρ
  simp only [eliminate, sat_either, piece_correct hB, Triple.holds]
  rw [show row B a c b x z y = row B a b c x y z by unfold row; ring,
    show row B b a c y x z = row B a b c x y z by unfold row; ring,
    show row B b c a y z x = row B a b c x y z by unfold row; ring,
    show row B c a b z x y = row B a b c x y z by unfold row; ring,
    show row B c b a z y x = row B a b c x y z by unfold row; ring]
  unfold x y z
  simp only [← and_assoc, ← or_and_right]
  omega

/-- Replace all extra atoms in a first-order formula, including occurrences
inside arbitrary quantifier alternations. -/
def compile (B : ℕ) : Source → Base
  | .eq x y => .eq x y
  | .le x y => .le x y
  | .test p => eliminate B p
  | .both p q => .both (compile B p) (compile B q)
  | .either p q => .either (compile B p) (compile B q)
  | .neg p => .neg (compile B p)
  | .ex p => .ex (compile B p)

theorem compile_correct (hB : 2 ≤ B) (ρ : Env) (p : Source) :
    baseSat B ρ (compile B p) ↔ sourceSat B ρ p := by
  unfold baseSat sourceSat
  induction p generalizing ρ with
  | eq | le => rfl
  | test p => exact eliminate_correct hB ρ p
  | both p q hp hq => exact and_congr (hp ρ) (hq ρ)
  | either p q hp hq => exact or_congr (hp ρ) (hq ρ)
  | neg p hp => exact not_congr (hp ρ)
  | ex p hp => exact exists_congr fun n => hp (bind ρ n)

/-- Use the target decision procedure on the translated syntax. Sentences
are evaluated at the empty initial assignment, here the zero valuation. -/
def decideSource (B : ℕ) (decideBase : Base → Bool) (p : Source) : Bool :=
  decideBase (compile B p)

/-- The decision theorem for addition with the power function is the
external input to this transfer. -/
theorem decision_transfer (hB : 2 ≤ B) (decideBase : Base → Bool)
    (correct : ∀ q, decideBase q = true ↔ baseSat B (fun _ => 0) q) (p : Source) :
    decideSource B decideBase p = true ↔ sourceSat B (fun _ => 0) p :=
  (correct _).trans (compile_correct hB _ p)

/-- All three outcomes are expressible by nonnegativity tests. -/
inductive Sign where
  | negative
  | zero
  | positive

def Sign.matchesValue : Sign → ℤ → Prop
  | .negative, v => v < 0
  | .zero, v => v = 0
  | .positive, v => 0 < v

def Triple.opposite (p : Triple) : Triple :=
  { p with a := -p.a, b := -p.b, c := -p.c }

def signTest (p : Triple) : Sign → Source
  | .negative => .neg (.test p)
  | .zero => .both (.test p) (.test p.opposite)
  | .positive => .neg (.test p.opposite)

theorem sign_correct (hB : 2 ≤ B) (ρ : Env) (p : Triple) (s : Sign) :
    baseSat B ρ (compile B (signTest p s)) ↔
      s.matchesValue (row B p.a p.b p.c (p.x.val B ρ) (p.y.val B ρ) (p.z.val B ρ)) := by
  have hn (a b c : ℤ) (x y z : ℕ) :
      row B (-a) (-b) (-c) x y z = -row B a b c x y z := by
    unfold row
    ring
  rw [compile_correct hB]
  cases s <;>
    simp only [sourceSat, signTest, Sat, Triple.holds, Triple.opposite, hn,
      Sign.matchesValue] <;> omega

end FixedQuery.Three
