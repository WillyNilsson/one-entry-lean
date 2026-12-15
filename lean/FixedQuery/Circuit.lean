import FixedQuery.Anchor

/-!
# Single-fold evaluation of finite arithmetic circuits

A gate can read any previously computed wire. The simultaneous constraints
have one unique assignment of all computed wires and all local auxiliaries.
Products expand to three shifted guarded squares, and variable powers to
two fixed-base powers, products and linear equations. The inputs may still
be existentially quantified. The final results distinguish uniqueness of the
extension from uniqueness of the input tuple itself.
-/

namespace FixedQuery.Circuit

open FixedQuery.Anchor

variable {B x y r n k : ℕ}

/-- The exponent used in the variable-base power reduction. -/
def height (x y : ℕ) := (x+1)*(y+1)+2

/-- This bound also applies when either base or exponent is zero. -/
theorem power_bound (hB : 1 < B) (x y : ℕ) : x ^ y < B ^ height x y - x := by
  let a := B ^ (x+1)
  have ha : x+1 ≤ a := (Nat.lt_pow_self hB (n := x+1)).le
  have hp : 0 < a := by omega
  have hl : x ^ y ≤ a ^ (y+1) :=
    (Nat.pow_le_pow_left (show x ≤ a by omega) y).trans
      (Nat.pow_le_pow_right hp (Nat.le_succ _))
  have hx : x < a ^ (y+1) := by
    have := Nat.pow_le_pow_right hp (show 1 ≤ y+1 by omega)
    rw [Nat.pow_one] at this
    omega
  have hb : 4 ≤ B ^ 2 := Nat.pow_le_pow_left hB 2
  have hm := Nat.mul_le_mul_left (a ^ (y+1)) hb
  have he : B ^ height x y = a ^ (y+1) * B ^ 2 := by
    rw [height, Nat.pow_add, Nat.pow_mul]
  rw [he]
  omega

theorem power_remainder (hB : 1 < B) (x y : ℕ) :
    B ^ (height x y * y) % (B ^ height x y - x) = x ^ y := by
  have hb := power_bound hB x y
  have hpos := lt_of_le_of_lt (Nat.zero_le _) hb
  let M := B ^ height x y - x
  have he : B ^ height x y = M + x := by unfold M; omega
  have hr : B ^ height x y % M = x % M := by rw [he, Nat.add_mod_left]
  rw [Nat.pow_mul, Nat.pow_mod, hr, ← Nat.pow_mod, Nat.mod_eq_of_lt hb]

private theorem division_iff (hB : 1 < B) (x y r q s : ℕ) :
    (r + B ^ height x y * q = B ^ (height x y * y) + x*q ∧
      r+x+1+s = B ^ height x y) ↔
      r = x ^ y ∧ q = B ^ (height x y * y) / (B ^ height x y - x) ∧
      s = B ^ height x y - (r+x+1) := by
  let H := B ^ height x y
  let M := H - x
  let T := B ^ (height x y * y)
  have hb : x ^ y < M := power_bound hB x y
  have hm : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hb
  have hp : H*q = M*q + x*q := by
    rw [← Nat.add_mul, show M+x = H by unfold M; omega]
  have hu : r + M*q = T ∧ r < M ↔ T / M = q ∧ x ^ y = r := by
    rw [← power_remainder hB x y]
    exact (Nat.div_mod_unique hm).symm
  change (r + H*q = T + x*q ∧ r+x+1+s = H) ↔ r = x ^ y ∧ q = T / M ∧ s = H - (r+x+1)
  have hs : M + x = H := by unfold M; omega
  constructor
  · intro rows
    have := hu.mp (by omega)
    omega
  · intro out
    have := hu.mpr ⟨out.2.1.symm, out.1.symm⟩
    omega

/-- Each multiplication has its own output, square outputs and displacements. -/
structure PowerAux where
  scale : ℕ
  exponent : ℕ
  high : ℕ
  dividend : ℕ
  quotient : ℕ
  highPart : ℕ
  lowPart : ℕ
  slack : ℕ
  p₁ : ProductAux
  p₂ : ProductAux
  p₃ : ProductAux
  p₄ : ProductAux

/-- No variable power occurs in this conjunction. -/
structure PowerRows (B x y r : ℕ) (u : PowerAux) : Prop where
  scale : ProductRows B (x+1) (y+1) u.scale u.p₁
  exponent : ProductRows B (u.scale+2) y u.exponent u.p₂
  high : u.high = B ^ (u.scale+2)
  dividend : u.dividend = B ^ u.exponent
  highPart : ProductRows B u.high u.quotient u.highPart u.p₃
  lowPart : ProductRows B x u.quotient u.lowPart u.p₄
  divide : r + u.highPart = u.dividend + u.lowPart
  bound : r+x+1+u.slack = u.high

theorem PowerRows.decode (hB : 1 < B) {u : PowerAux} (a : PowerRows B x y r u) :
    r = x ^ y ∧ u.quotient = B ^ (height x y * y) / (B ^ height x y - x) ∧
    u.slack = B ^ height x y - (r+x+1) := by
  have hd := a.divide
  rw [← a.highPart.sound hB, ← a.lowPart.sound hB, a.high, a.dividend,
    ← a.exponent.sound hB, ← a.scale.sound hB] at hd
  have hs := a.bound
  rw [a.high, ← a.scale.sound hB] at hs
  exact (division_iff hB x y r _ _).mp ⟨hd, hs⟩


theorem power_complete (hB : 1 < B) (x y : ℕ) : ∃ u, PowerRows B x y (x ^ y) u := by
  let H := B ^ height x y
  let T := B ^ (height x y * y)
  let q := T / (H-x)
  let s := H - (x^y+x+1)
  obtain ⟨p, hp, _⟩ := (product_iff hB (x+1) (y+1) _).mpr rfl
  obtain ⟨t, ht, _⟩ := (product_iff hB (height x y) y _).mpr rfl
  obtain ⟨a, ha, _⟩ := (product_iff hB H q _).mpr rfl
  obtain ⟨b, hb, _⟩ := (product_iff hB x q _).mpr rfl
  have hd := (division_iff hB x y (x ^ y) q s).mpr ⟨rfl, rfl, rfl⟩
  exact ⟨⟨(x+1)*(y+1), height x y * y, H, T, q, H*q, x*q, s, p, t, a, b⟩,
    hp, ht, rfl, rfl, ha, hb, hd.1, hd.2⟩

private theorem product_unique (hB : 1 < B) {p q : ProductAux}
    (a : ProductRows B x y r p) (b : ProductRows B x y r q) : p = q :=
  ((product_iff hB x y r).mpr (a.sound hB)).unique a b

theorem PowerRows.unique (hB : 1 < B) {u v : PowerAux}
    (a : PowerRows B x y r u) (b : PowerRows B x y r v) : u = v := by
  have h₁ := (a.scale.sound hB).symm.trans (b.scale.sound hB)
  have h₂ : u.exponent = v.exponent := by
    rw [← a.exponent.sound hB, h₁, b.exponent.sound hB]
  have h₃ : u.high = v.high := by rw [a.high, h₁, b.high]
  have h₄ : u.dividend = v.dividend := by rw [a.dividend, h₂, b.dividend]
  have h₅ := (a.decode hB).2.1.trans (b.decode hB).2.1.symm
  have h₆ : u.highPart = v.highPart := by
    rw [← a.highPart.sound hB, h₃, h₅, b.highPart.sound hB]
  have h₇ : u.lowPart = v.lowPart := by rw [← a.lowPart.sound hB, h₅, b.lowPart.sound hB]
  have h₈ := (a.decode hB).2.2.trans (b.decode hB).2.2.symm
  have p := product_unique hB a.scale (by rw [h₁]; exact b.scale : ProductRows B _ _ _ v.p₁)
  have t := product_unique hB a.exponent
    (by rw [h₁, h₂]; exact b.exponent : ProductRows B _ _ _ v.p₂)
  have l := product_unique hB a.highPart
    (by rw [h₃, h₅, h₆]; exact b.highPart : ProductRows B _ _ _ v.p₃)
  have z := product_unique hB a.lowPart
    (by rw [h₅, h₇]; exact b.lowPart : ProductRows B _ _ _ v.p₄)
  cases u
  cases v
  exact PowerAux.mk.injEq .. |>.mpr ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, p, t, l, z⟩

theorem power_iff (hB : 1 < B) (x y r : ℕ) :
    (∃! u, PowerRows B x y r u) ↔ r = x ^ y := by
  constructor
  · rintro ⟨u, h, _⟩
    exact (h.decode hB).1
  · rintro rfl
    obtain ⟨u, hu⟩ := power_complete hB x y
    exact ⟨u, hu, fun _ h => h.unique hB hu⟩


/-! ## Simultaneous constraints for arbitrary acyclic straight-line programs -/

abbrev Values (n : ℕ) := Fin n → ℕ

inductive Gate (k : ℕ) where
  | const : ℕ → Gate k
  | add : Fin k → Fin k → Gate k
  | mul : Fin k → Fin k → Gate k
  | pow : Fin k → Fin k → Gate k

def Gate.eval (a : Values k) : Gate k → ℕ
  | .const c => c
  | .add i j => a i + a j
  | .mul i j => a i * a j
  | .pow i j => a i ^ a j

def Gate.Aux : Gate k → Type
  | .const _ | .add _ _ => Unit
  | .mul _ _ => ProductAux
  | .pow _ _ => PowerAux

def Gate.Rows (B : ℕ) (a : Values k) (v : ℕ) : (g : Gate k) → g.Aux → Prop
  | .const c, _ => v = c
  | .add i j, _ => v = a i + a j
  | .mul i j, u => ProductRows B (a i) (a j) v u
  | .pow i j, u => PowerRows B (a i) (a j) v u

theorem Gate.sound (hB : 1 < B) (a : Values k) (v : ℕ) (g : Gate k) (u : g.Aux)
    (h : g.Rows B a v u) : v = g.eval a := by
  cases g with
  | const | add => exact h
  | mul i j => exact (ProductRows.sound hB h).symm
  | pow i j => exact (PowerRows.decode hB h).1

theorem Gate.extend (hB : 1 < B) (a : Values k) (g : Gate k) :
    ∃! u, g.Rows B a (g.eval a) u := by
  cases g with
  | const | add => exact ⟨(), rfl, fun _ _ => rfl⟩
  | mul i j => exact (product_iff hB (a i) (a j) _).mpr rfl
  | pow i j => exact (power_iff hB (a i) (a j) _).mpr rfl

/-- A program with `n` input wires and `k` total wires. Appending a gate
adds one wire. Indices enforce acyclicity but impose no fan-out bound. -/
inductive Program (n : ℕ) : ℕ → Type where
  | start : Program n n
  | snoc {k : ℕ} : Program n k → Gate k → Program n (k+1)

def initial (a : Values (k+1)) : Values k := fun i => a i.castSucc

def push (a : Values k) (v : ℕ) : Values (k+1) := Fin.lastCases v a

theorem initial_push (a : Values k) (v : ℕ) : initial (push a v) = a := by
  funext i
  simp only [initial, push, Fin.lastCases_castSucc]

theorem push_last (a : Values k) (v : ℕ) : push a v (Fin.last k) = v :=
  Fin.lastCases_last

def Program.eval (a : Values n) : {k : ℕ} → Program n k → Values k
  | _, .start => a
  | _, .snoc p g => push (p.eval a) (g.eval (p.eval a))

def Program.Aux : {k : ℕ} → Program n k → Type
  | _, .start => Unit
  | _, .snoc p g => p.Aux × g.Aux

/-- One conjunction on a single candidate vector. The equations refer only
to the input and candidate wire values, never to the evaluator. -/
def Program.Rows (B : ℕ) (a : Values n) :
    {k : ℕ} → (p : Program n k) → Values k → p.Aux → Prop
  | _, .start, b, _ => b = a
  | _, .snoc p g, b, u =>
      p.Rows B a (initial b) u.1 ∧ g.Rows B (initial b) (b (Fin.last _)) u.2

theorem Program.sound (hB : 1 < B) (a : Values n) (p : Program n k)
    (b : Values k) (u : p.Aux) (rows : p.Rows B a b u) : b = p.eval a := by
  induction p with
  | start => exact rows
  | @snoc k p g ih =>
    have hp := ih (initial b) u.1 rows.1
    have hg := g.sound hB (initial b) (b (Fin.last k)) u.2 rows.2
    rw [Program.eval, ← hp]
    funext i
    induction i using Fin.lastCases with
    | last => rw [push_last]; exact hg
    | cast j => simp only [push, Fin.lastCases_castSucc, initial]

theorem Program.extend (hB : 1 < B) (a : Values n) (p : Program n k) :
    ∃! u, p.Rows B a (p.eval a) u := by
  induction p with
  | start => exact ⟨(), rfl, fun _ _ => rfl⟩
  | @snoc k p g ih =>
    obtain ⟨l, hl, ul⟩ := ih
    obtain ⟨r, hr, ur⟩ := g.extend hB (p.eval a)
    simp only [Program.eval, Program.Rows, initial_push, push_last]
    exact ⟨(l,r), ⟨hl,hr⟩, fun _ h => Prod.ext (ul _ h.1) (ur _ h.2)⟩


/-- The entire wire assignment, including wires never subsequently read,
and every local auxiliary are uniquely determined. -/
theorem Program.simultaneous (hB : 1 < B) (a : Values n) (p : Program n k) :
    ∃! q : Values k × p.Aux, p.Rows B a q.1 q.2 := by
  obtain ⟨u, hu, um⟩ := p.extend hB a
  refine ⟨(p.eval a, u), hu, ?_⟩
  rintro ⟨b,v⟩ hb
  have he : b = p.eval a := p.sound hB a b v hb
  subst b
  exact Prod.ext rfl (um v hb)

/-- Projection by an arbitrary set of final tests on the wires. -/
theorem Program.project (hB : 1 < B) (a : Values n) (p : Program n k)
    (test : Values k → Prop) :
    (∃ q : Values k × p.Aux, p.Rows B a q.1 q.2 ∧ test q.1) ↔ test (p.eval a) := by
  constructor
  · rintro ⟨⟨b,u⟩, h, ht⟩
    exact (p.sound hB a b u h) ▸ (show test b from ht)
  · intro ht
    obtain ⟨u, hu, _⟩ := p.extend hB a
    exact ⟨(p.eval a, u), hu, ht⟩

/-! ## Coupling the simultaneous assignment to the anchor -/

variable {K z : ℕ}

/-- The frame stores all input and computed wires. Local gate certificates
are kept separately here. A fresh working block checks the external row. -/
structure Mark (p : Program n k) where
  frame : Frame k
  localAux : p.Aux
  position : ℕ
  digits : Fin (k+2) → ℕ

def Mark.values {p : Program n k} (u : Mark p) : Values k := wires u.frame.x

structure Mark.Rows {p : Program n k} (B K z : ℕ) (i : Fin k)
    (a : Values n) (u : Mark p) : Prop where
  frame : Frame.Rows B K u.frame
  program : p.Rows B a u.values u.localAux
  work : Work B u.frame.N u.frame.x u.position u.digits
  move : B ^ u.frame.x i.succ.castSucc = B * B ^ u.digits i.castSucc.castSucc
  external : z * term B u.frame.N = mass B u.digits

variable {p : Program n k} {a : Values n} {u v : Mark p} {i : Fin k}

theorem Mark.Rows.sound (hB : 1 < B) (h : Mark.Rows B K z i a u) :
    u.values = p.eval a ∧ u.position = u.frame.N + p.eval a i ∧ z = B ^ p.eval a i := by
  have hw := p.sound hB a u.values u.localAux h.program
  have hr := (h.frame.external_iff hB h.work i z).mp ⟨h.move, h.external⟩
  rw [← hw]
  exact ⟨rfl, hr⟩

theorem Mark.Rows.unique (hB : 1 < B)
    (h : Mark.Rows B K z i a u) (h' : Mark.Rows B K z i a v) : u = v := by
  have hf : u.frame = v.frame := by
    have hu := h.frame.recover hB
    have hv := h'.frame.recover hB
    have he : wires u.frame.x = wires v.frame.x :=
      (h.sound hB).1.trans (h'.sound hB).1.symm
    exact hu.trans ((congrArg (encode B K) he).trans hv.symm)
  have hc : u.localAux = v.localAux := congrArg Prod.snd
    ((p.simultaneous hB a).unique (y₁ := (u.values, u.localAux))
      (y₂ := (v.values, v.localAux)) h.program h'.program)
  have hm : u.position = v.position := by
    rw [(h.sound hB).2.1, (h'.sound hB).2.1, hf]
  have hw := h.work
  rw [hf, hm] at hw
  obtain ⟨D,c,d⟩ := decode hB h'.frame.1
  have hy : u.digits = v.digits := ((d.work_iff hB).mp hw).2.2.trans
    ((d.work_iff hB).mp h'.work).2.2.symm
  cases u
  cases v
  exact Mark.mk.injEq .. |>.mpr ⟨hf, hc, hm, hy⟩

theorem Program.mark (hB : 1 < B) (hK : 0 < K) (p : Program n k)
    (i : Fin k) (a : Values n) : ∃! u : Mark p, Mark.Rows B K (B ^ p.eval a i) i a u := by
  obtain ⟨f, ⟨hf, he⟩, _⟩ := unique_frame hB hK (p.eval a)
  obtain ⟨c, hc, _⟩ := p.extend hB a
  have hz : B ^ p.eval a i = B ^ wires f.x i := by rw [he]
  obtain ⟨y, ⟨hw, hy⟩, _⟩ := (hf.coefficient hB i _).mpr hz
  have hm := ((hf.external_iff hB hw i _).mpr ⟨rfl, hz⟩).1
  have h : Mark.Rows B K (B ^ p.eval a i) i a
      (⟨f, c, f.N + wires f.x i, y⟩ : Mark p) := by
    refine ⟨hf, ?_, hw, hm, hy⟩
    change p.Rows B a (wires f.x) c
    rw [he]
    exact hc
  exact ⟨_, h, fun _ h' => h'.unique hB h⟩


/-- Any designated output is bounded by the raw anchor. The same bound on
the wire applies to the smaller index in each fresh working pair. -/
theorem Mark.Rows.growth (hB : 1 < B) (hK : 2 ≤ K)
    (h : Mark.Rows B K z i a u) (j : Fin k) :
    p.eval a j ≤ term B u.frame.N ∧ p.eval a j ≤ u.position - 1 ∧
    ∀ l, p.eval a j ≤ u.digits l - 1 := by
  obtain ⟨D,c,d⟩ := decode hB h.frame.1
  have he : u.values = wires c := by rw [Mark.values, d.digits, wires_shift]
  rw [← (h.sound hB).1, he]
  exact (d.growth hB hK h.work).2.2.2 j

/-! ## Passing single-foldness through the circuit -/

variable {α : Type}

/-- An original tuple of natural inputs (possibly containing parameters)
is supplied by `inputs`. The two sides of the exponential equation are
designated wires. The coefficient is checked on a third designated wire. -/
def Accept (p : Program n k) (B K z : ℕ) (i l r : Fin k)
    (inputs : α → Values n) (q : α × Mark p) : Prop :=
  Mark.Rows B K z i (inputs q.1) q.2 ∧ q.2.values l = q.2.values r

def Target (p : Program n k) (B z : ℕ) (i l r : Fin k)
    (inputs : α → Values n) (w : α) : Prop :=
  z = B ^ p.eval (inputs w) i ∧ p.eval (inputs w) l = p.eval (inputs w) r

variable {l r' : Fin k} {inputs : α → Values n}

theorem Accept.sound (hB : 1 < B) {q : α × Mark p}
    (h : Accept p B K z i l r' inputs q) : Target p B z i l r' inputs q.1 := by
  obtain ⟨hw, _, hz⟩ := h.1.sound hB
  exact ⟨hz, by rw [← hw]; exact h.2⟩

theorem Target.extend (hB : 1 < B) (hK : 0 < K) {w : α}
    (h : Target p B z i l r' inputs w) : ∃! u, Accept p B K z i l r' inputs (w,u) := by
  obtain ⟨hz, ht⟩ := h
  subst z
  obtain ⟨u, hu, um⟩ := p.mark hB hK i (inputs w)
  refine ⟨u, ⟨hu, ?_⟩, fun _ h' => um _ h'.1⟩
  change u.values l = u.values r'
  rw [(hu.sound hB).1, ht]

/-- Every solution of the original equation has exactly one lift, with no
spurious solutions. No assumption of uniqueness is needed here. -/
theorem projection_iff (hB : 1 < B) (hK : 0 < K) (w : α) :
    (∃ u, Accept p B K z i l r' inputs (w,u)) ↔ Target p B z i l r' inputs w :=
  ⟨fun ⟨_,h⟩ => h.sound hB, fun h => (h.extend hB hK).exists⟩

theorem single_fold_iff (hB : 1 < B) (hK : 0 < K) :
    (∃! q, Accept p B K z i l r' inputs q) ↔ ∃! w, Target p B z i l r' inputs w := by
  constructor
  · rintro ⟨⟨w,u⟩, ha, hm⟩
    refine ⟨w, ha.sound hB, fun w' ht => ?_⟩
    obtain ⟨v,hv,_⟩ := ht.extend hB hK
    exact congrArg Prod.fst (hm (w',v) hv)
  · rintro ⟨w, ht, hm⟩
    obtain ⟨u,ha,hu⟩ := ht.extend hB hK
    refine ⟨(w,u), ha, ?_⟩
    rintro ⟨w',v⟩ hv
    have e : w' = w := hm w' (hv.sound hB)
    subst w'
    exact Prod.ext rfl (hu v hv)

/-- This specializes to the exponent wire storing `e`. The represented
equation may be any pair of straight-line outputs on a finite tuple. -/
theorem fixed_input (hB : 1 < B) (hK : 0 < K) {e : ℕ}
    (he : ∀ w, p.eval (inputs w) i = e) :
    ((∃ q, Accept p B K z i l r' inputs q) ↔
      z = B ^ e ∧ ∃ w, p.eval (inputs w) l = p.eval (inputs w) r') ∧
    ((∃! q, Accept p B K z i l r' inputs q) ↔
      z = B ^ e ∧ ∃! w, p.eval (inputs w) l = p.eval (inputs w) r') := by
  constructor
  · constructor
    · rintro ⟨q,h⟩
      obtain ⟨hz,ht⟩ := h.sound hB
      exact ⟨by rwa [he] at hz, q.1, ht⟩
    · rintro ⟨hz,w,hw⟩
      have ht : Target p B z i l r' inputs w := ⟨by rw [he, hz], hw⟩
      obtain ⟨u,hu,_⟩ := ht.extend hB hK
      exact ⟨(w,u),hu⟩
  · rw [single_fold_iff hB hK]
    constructor
    · rintro ⟨w,⟨hz,ht⟩,hm⟩
      rw [he] at hz
      exact ⟨hz,w,ht,fun v hv => hm v ⟨by rw [he, hz],hv⟩⟩
    · rintro ⟨hz,w,hw,hm⟩
      exact ⟨w,⟨by rw [he, hz],hw⟩,fun v hv => hm v hv.2⟩

/-! ## Compiling pairs of exponential expressions -/

inductive Op where
  | add | mul | pow

def Op.eval (x y : ℕ) : Op → ℕ
  | .add => x + y
  | .mul => x * y
  | .pow => x ^ y

def Op.gate (i j : Fin k) : Op → Gate k
  | .add => .add i j
  | .mul => .mul i j
  | .pow => .pow i j

theorem Op.gate_eval (o : Op) (a : Values k) (i j : Fin k) :
    (o.gate i j).eval a = o.eval (a i) (a j) := by cases o <;> rfl

inductive Expr (n : ℕ) where
  | var : Fin n → Expr n
  | const : ℕ → Expr n
  | bin : Op → Expr n → Expr n → Expr n

def Expr.eval (a : Values n) : Expr n → ℕ
  | .var i => a i
  | .const c => c
  | .bin o e f => o.eval (e.eval a) (f.eval a)

theorem Program.old (p : Program n k) (a : Values n) (g : Gate k) (i : Fin k) :
    (p.snoc g).eval a i.castSucc = p.eval a i := by
  simp only [Program.eval, push, Fin.lastCases_castSucc]

theorem Program.last (p : Program n k) (a : Values n) (g : Gate k) :
    (p.snoc g).eval a (Fin.last k) = g.eval (p.eval a) := by
  rw [Program.eval, push_last]

/-- Extending an existing program preserves every earlier output while
designating one output for the new expression. -/
structure Extension (p : Program n k) (e : Expr n) where
  size : ℕ
  program : Program n size
  keep : Fin k → Fin size
  output : Fin size
  earlier : ∀ a j, program.eval a (keep j) = p.eval a j
  correct : ∀ a, program.eval a output = e.eval a

/-- The construction depends only on the expression and wiring, not the
values of any inputs. -/
def Expr.build (e : Expr n) {k : ℕ} (p : Program n k) (ρ : Fin n → Fin k)
    (env : ∀ a j, p.eval a (ρ j) = a j) : Extension p e :=
  match e with
  | .var j =>
    ⟨k, p, id, ρ j, fun _ _ => rfl, fun a => env a j⟩
  | .const c =>
    ⟨k+1, p.snoc (.const c), Fin.castSucc, Fin.last k,
      fun a j => p.old a _ j, fun a => p.last a _⟩
  | .bin o e f => by
    let l := e.build p ρ env
    let r := f.build l.program (l.keep ∘ ρ) (fun a j => (l.earlier a (ρ j)).trans (env a j))
    let g := o.gate (r.keep l.output) r.output
    refine ⟨r.size+1, r.program.snoc g, fun j => (r.keep (l.keep j)).castSucc,
      Fin.last r.size, ?_, ?_⟩
    · intro a j
      rw [Program.old, r.earlier, l.earlier]
    · intro a
      rw [Program.last]
      unfold g
      rw [Op.gate_eval, r.earlier, l.correct, r.correct, Expr.eval]

termination_by structural e

structure Equation (e f : Expr n) where
  size : ℕ
  program : Program n size
  input : Fin n → Fin size
  left : Fin size
  right : Fin size
  unchanged : ∀ a j, program.eval a (input j) = a j
  lhs : ∀ a, program.eval a left = e.eval a
  rhs : ∀ a, program.eval a right = f.eval a

def compile (e f : Expr n) : Equation e f :=
  let l := e.build .start id (fun _ _ => rfl)
  let r := f.build l.program l.keep l.earlier
  ⟨r.size, r.program, r.keep ∘ l.keep, r.keep l.output, r.output,
    fun a j => (r.earlier a _).trans (l.earlier a j),
    fun a => (r.earlier a _).trans (l.correct a), r.correct⟩

/-- The compiler introduces no solutions and no new choices over a
solution. The original witness type can be `Fin m → ℕ`, with parameters
inserted into the input vector. Only the designated input must be fixed. -/
theorem compile_iff (hB : 1 < B) (hK : 0 < K) (z : ℕ)
    (e f : Expr n) (inputs : α → Values n) (j : Fin n) (d : ℕ)
    (hj : ∀ w, inputs w j = d) :
    let q := compile e f
    let valid := Accept q.program B K z (q.input j) q.left q.right inputs
    ((∃ t, valid t) ↔ z = B ^ d ∧ ∃ w, e.eval (inputs w) = f.eval (inputs w)) ∧
    ((∃! t, valid t) ↔ z = B ^ d ∧ ∃! w, e.eval (inputs w) = f.eval (inputs w)) := by
  let q := compile e f
  have he : ∀ w, q.program.eval (inputs w) (q.input j) = d :=
    fun w => (q.unchanged _ _).trans (hj w)
  have ht := fixed_input (z := z) (l := q.left) (r' := q.right) hB hK he
  simp only [q.lhs, q.rhs] at ht
  exact ht

end FixedQuery.Circuit
