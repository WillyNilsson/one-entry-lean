import FixedQuery.Wiring

/-!
# Seven working blocks per network gate

All gates use the same seven slots. Every idle slot is tested against the
anchor. This keeps uniform arities without introducing a free witness.
The square gate reads the positions
`N+r, N+r+a, N+r+a+a, N+r+b, N+b, N+b+a, N+a`.
The first position is not prescribed by a move. Its displacement is fixed
by the square identity and the guard.
-/

namespace FixedQuery.Wiring
open Anchor

variable {h B K N D : ℕ} {x c : Fin (h+2) → ℕ} {X : Type}

private def step (B : ℕ) (u v : Stop h) (i : Fin h) : Prop :=
  B ^ u.2 i.succ.castSucc = B * B ^ v.2 i.castSucc.castSucc

private def idle (B : ℕ) (a : Stop h) (s : Fin 7 → Stop h) : Prop :=
  B ^ (s 2).1 = B ^ a.1 ∧ B ^ (s 3).1 = B ^ a.1 ∧ B ^ (s 4).1 = B ^ a.1 ∧
  B ^ (s 5).1 = B ^ a.1 ∧ B ^ (s 6).1 = B ^ a.1

/-- Linear row tests on the observations of seven slots. The working-block
conditions on the slots are imposed separately. -/
def GateTests (B : ℕ) (g : Atom (Fin h)) (a : Stop h) (s : Fin 7 → Stop h) : Prop :=
  match g with
  | .const i k =>
      step B a (s 0) i ∧ B ^ (s 0).1 = B ^ k * B ^ a.1 ∧
      B ^ (s 1).1 = B ^ a.1 ∧ idle B a s
  | .eq i j =>
      step B a (s 0) i ∧ step B a (s 0) j ∧
      B ^ (s 1).1 = B ^ a.1 ∧ idle B a s
  | .add i j k =>
      step B a (s 0) i ∧ step B (s 0) (s 1) j ∧ step B a (s 1) k ∧ idle B a s
  | .sq i j =>
      step B (s 0) (s 1) i ∧ step B (s 1) (s 2) i ∧ step B (s 0) (s 3) j ∧
      step B a (s 4) j ∧ step B (s 4) (s 5) i ∧ step B a (s 6) i ∧
      B * B * B ^ a.1 < B ^ (s 6).1 ∧
      remainder B (s 2).1 (s 2).2 + remainder B (s 0).1 (s 0).2 + B ^ (s 0).1 =
        2 * remainder B (s 1).1 (s 1).2 + B ^ (s 3).1 ∧
      remainder B (s 4).1 (s 4).2 < 3 * B ^ (s 5).1

private theorem step_checks {S : Set (X → ℕ)} {u v : X → Stop h}
    (hu : Readable S B u) (hv : Readable S B v) (i : Fin h) :
    Checks S (fun x => step B (u x) (v x) i) :=
  .eq (hu.digit _) (.scale B (hv.digit _))

theorem gate_checks {S : Set (X → ℕ)} {a : X → Stop h} {s : X → Fin 7 → Stop h}
    (g : Atom (Fin h)) (ha : Readable S B a)
    (hs : ∀ i, Readable S B (fun x => s x i)) :
    Checks S (fun x => GateTests B g (a x) (s x)) := by
  have home (i : Fin 7) : Checks S (fun x => B ^ (s x i).1 = B ^ (a x).1) :=
    .eq (hs i).power ha.power
  have rest : Checks S (fun x => idle B (a x) (s x)) :=
    .both (home 2) (.both (home 3) (.both (home 4) (.both (home 5) (home 6))))
  cases g with
  | const i k =>
    exact .both (step_checks ha (hs 0) i) (.both (.eq (hs 0).power (.scale (B^k) ha.power))
      (.both (home 1) rest))
  | eq i j =>
    exact .both (step_checks ha (hs 0) i) (.both (step_checks ha (hs 0) j)
      (.both (home 1) rest))
  | add i j k =>
    exact .both (step_checks ha (hs 0) i) (.both (step_checks (hs 0) (hs 1) j)
      (.both (step_checks ha (hs 1) k) rest))
  | sq i j =>
    exact .both (step_checks (hs 0) (hs 1) i) (.both (step_checks (hs 1) (hs 2) i)
      (.both (step_checks (hs 0) (hs 3) j) (.both (step_checks ha (hs 4) j)
      (.both (step_checks (hs 4) (hs 5) i) (.both (step_checks ha (hs 6) i)
      (.both (.lt (.scale (B * B) ha.power) (hs 6).power)
      (.both (.eq (.add (.add (hs 2).rem (hs 0).rem) (hs 0).power)
        (.add (.scale 2 (hs 1).rem) (hs 3).power))
        (.lt (hs 4).rem (.scale 3 (hs 5).power)))))))))

private def positions (N : ℕ) (v : Fin h → ℕ) (r : ℕ) : Atom (Fin h) → Fin 7 → ℕ
  | .const i _ | .eq i _ => ![N+v i, N, N, N, N, N, N]
  | .add i j _ => ![N+v i, N+v i+v j, N, N, N, N, N]
  | .sq i j => ![N+r, N+r+v i, N+r+v i+v i, N+r+v j, N+v j, N+v j+v i, N+v i]

private def admissible (B : ℕ) (v : Fin h → ℕ) (r : ℕ) : Atom (Fin h) → Prop
  | .const i k => r = 0 ∧ v i = k
  | .eq i j => r = 0 ∧ v i = v j
  | .add i j k => r = 0 ∧ v i + v j = v k
  | .sq i j => 3 ≤ v i ∧ Square.Guard B (v i) (v j) r

private theorem seven (P : Fin 7 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 := by
  refine ⟨fun f => ⟨f _, f _, f _, f _, f _, f _, f _⟩, ?_⟩
  rintro ⟨p0, p1, p2, p3, p4, p5, p6⟩ i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem square_finish (hB : 1 < B) (d : Decoded B K N D x c)
    {s : Fin 7 → Stop h} (hs : ∀ i, Work B N x (s i).1 (s i).2) {r a b : ℕ}
    (h0 : (s 0).1 = N+r) (h1 : (s 1).1 = N+r+a) (h2 : (s 2).1 = N+r+a+a)
    (h3 : (s 3).1 = N+r+b) (h4 : (s 4).1 = N+b) (h5 : (s 5).1 = N+b+a)
    (h6 : (s 6).1 = N+a) :
    (B * B * B ^ N < B ^ (s 6).1 ∧
      remainder B (s 2).1 (s 2).2 + remainder B (s 0).1 (s 0).2 + B ^ (s 0).1 =
        2 * remainder B (s 1).1 (s 1).2 + B ^ (s 3).1 ∧
      remainder B (s 4).1 (s 4).2 < 3 * B ^ (s 5).1) ↔
      3 ≤ a ∧ Square.Guard B a b r := by
  have w0 := hs 0
  have w1 := hs 1
  have w2 := hs 2
  have w4 := hs 4
  rw [h0] at w0
  rw [h1] at w1
  rw [h2] at w2
  rw [h4] at w4
  rw [h0, h1, h2, h3, h4, h5, h6, square_input hB, d.square_rows hB w0 w1 w2 w4]

private theorem gate_shape (hB : 1 < B) (d : Decoded B K N D x c)
    (hd : 0 < D) (g : Atom (Fin h)) {s : Fin 7 → Stop h}
    (hs : ∀ i, Work B N x (s i).1 (s i).2) :
    GateTests B g (N,x) s ↔
    ∃ r, admissible B (wires c) r g ∧ ∀ i, (s i).1 = positions N (wires c) r g i := by
  have wa : Work B N x N x :=
    (d.work_iff hB).mpr ⟨⟨le_rfl, Nat.le_add_right _ _⟩, hd, d.digits⟩
  have start (i j) : step B (N,x) (s i) j ↔ (s i).1 = N + wires c j :=
    d.wire_move hB wa (hs i) j
  have next (i j k) : step B (s i) (s j) k ↔ (s j).1 = (s i).1 + wires c k :=
    d.wire_move hB (hs i) (hs j) k
  cases g with
  | const i k =>
    simp only [GateTests, start, fixed_move hB, idle, Nat.pow_right_inj hB, admissible,
      seven, positions]
    constructor
    · rintro ⟨h0, hk, hr⟩
      exact ⟨0, ⟨rfl, Nat.add_left_cancel (h0.symm.trans hk)⟩, h0, hr⟩
    · rintro ⟨_, ⟨_, hk⟩, h0, hr⟩
      exact ⟨h0, h0.trans (congrArg (N + ·) hk), hr⟩
  | eq i j =>
    simp only [GateTests, start, idle, Nat.pow_right_inj hB, admissible, seven, positions]
    constructor
    · rintro ⟨h0, hj, hr⟩
      exact ⟨0, ⟨rfl, Nat.add_left_cancel (h0.symm.trans hj)⟩, h0, hr⟩
    · rintro ⟨_, ⟨_, hj⟩, h0, hr⟩
      exact ⟨h0, h0.trans (congrArg (N + ·) hj), hr⟩
  | add i j k =>
    simp only [GateTests, start, next, idle, Nat.pow_right_inj hB, admissible, seven, positions]
    constructor
    · rintro ⟨h0, h1, hk, hr⟩
      rw [h0] at h1
      exact ⟨0, ⟨rfl, by omega⟩, h0, h1, hr⟩
    · rintro ⟨_, ⟨_, hk⟩, h0, h1, hr⟩
      change (s 0).1 = N + wires c i at h0
      change (s 1).1 = N + wires c i + wires c j at h1
      exact ⟨h0, by omega, by omega, hr⟩
  | sq i j =>
    simp only [GateTests, start, next, admissible, seven, positions]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, ht⟩
      obtain ⟨r, hr⟩ := Nat.le.dest ((d.work_iff hB).mp (hs 0)).1.1
      have h0 := hr.symm
      rw [h0] at h1 h3
      rw [h1] at h2
      rw [h4] at h5
      exact ⟨r, (square_finish hB d hs h0 h1 h2 h3 h4 h5 h6).mp ht, h0, h1, h2, h3,
        h4, h5, h6⟩
    · rintro ⟨r, ht, h0, h1, h2, h3, h4, h5, h6⟩
      have fin := (square_finish hB d hs (r := r) (a := wires c i) (b := wires c j)
        h0 h1 h2 h3 h4 h5 h6).mpr ht
      exact ⟨by rw [h0]; exact h1, by rw [h1]; exact h2, by rw [h0]; exact h3,
        h4, by rw [h4]; exact h5, h6, fin⟩

private theorem admissible_iff (hB : 1 < B) (v : Fin h → ℕ) (g : Atom (Fin h)) :
    (∃ r, admissible B v r g) ↔ g.Holds v := by
  cases g with
  | sq i j =>
    constructor
    · rintro ⟨r, ha, hr⟩
      exact ⟨ha, (Square.guard_iff hB ha).mp ⟨r, hr⟩⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨r, hr⟩ := (Square.guard_iff hB ha).mpr hb
      exact ⟨r, ha, hr⟩
  | _ => simp [admissible, Atom.Holds]

private theorem admissible_unique (hB : 1 < B) (v : Fin h → ℕ) (g : Atom (Fin h))
    {r t : ℕ} (a : admissible B v r g) (b : admissible B v t g) : r = t := by
  cases g with
  | sq i j => exact Square.guard_unique hB a.1 a.2 b.2
  | _ => exact a.1.trans b.1.symm

private theorem positions_fit (hB : 1 < B) (d : Decoded B K N D x c)
    (hd : B ^ span c + 2 * (span c + 1) < D) (g : Atom (Fin h)) {r : ℕ} (a : admissible B (wires c) r g) :
    ∀ i, N ≤ positions N (wires c) r g i ∧ positions N (wires c) r g i ≤ N + D := by
  rw [seven]
  cases g with
  | sq i j =>
    have hi := d.toLayout.wire_lt i
    have hj := d.toLayout.wire_lt j
    have hr := d.toLayout.square_room hB a.1 j a.2
    simp [positions]
    omega
  | add i j k =>
    have hi := d.toLayout.wire_lt i
    have hj := d.toLayout.wire_lt j
    simp [positions]
    omega
  | const i _ | eq i _ =>
    have hi := d.toLayout.wire_lt i
    simp [positions]
    omega

/-- Soundness needs no assumption that the auxiliary blocks are unique. -/
theorem gate_sound_room (hB : 1 < B) (d : Decoded B K N D x c)
    (hd : 0 < D) (g : Atom (Fin h)) {s : Fin 7 → Stop h}
    (hs : ∀ i, Work B N x (s i).1 (s i).2) (test : GateTests B g (N,x) s) :
    g.Holds (wires c) := by
  obtain ⟨r, a, _⟩ := (gate_shape hB d hd g hs).mp test
  exact (admissible_iff hB _ _).mp ⟨r, a⟩

/-- A gate is true exactly when it has a unique array of full working blocks.
In particular the square displacement and all unused slots are forced. -/
theorem gate_iff_room (hB : 1 < B) (d : Decoded B K N D x c)
    (hd : B ^ span c + 2 * (span c + 1) < D) (g : Atom (Fin h)) :
    (∃! s : Fin 7 → Stop h, (∀ i, Work B N x (s i).1 (s i).2) ∧ GateTests B g (N,x) s) ↔
      g.Holds (wires c) := by
  have hpos : 0 < D := by omega
  constructor
  · rintro ⟨s, ⟨hs, test⟩, _⟩
    exact gate_sound_room hB d hpos g hs test
  · intro hg
    obtain ⟨r, a⟩ := (admissible_iff hB _ _).mpr hg
    let m := positions N (wires c) r g
    let s (i : Fin 7) : Stop h := (m i, shift (m i + D) c)
    have hs (i) : Work B N x (s i).1 (s i).2 :=
      (d.work_iff hB).mpr ⟨positions_fit hB d hd g a i, hpos, rfl⟩
    refine ⟨s, ⟨hs, (gate_shape hB d hpos g hs).mpr ⟨r, a, fun _ => rfl⟩⟩, ?_⟩
    rintro u ⟨hu, test⟩
    obtain ⟨t, b, he⟩ := (gate_shape hB d hpos g hu).mp test
    obtain rfl := admissible_unique hB _ _ a b
    funext i
    apply Prod.ext (he i)
    rw [((d.work_iff hB).mp (hu i)).2.2, he i]

theorem gate_sound (hB : 1 < B) (d : Decoded B K N D x c)
    (hd : D = pad B c) (g : Atom (Fin h)) {s : Fin 7 → Stop h}
    (hs : ∀ i, Work B N x (s i).1 (s i).2) (test : GateTests B g (N,x) s) :
    g.Holds (wires c) :=
  gate_sound_room hB d (hd ▸ pad_pos hB c) g hs test

theorem gate_iff (hB : 1 < B) (hK : 2 ≤ K) (hpow : 2 + 1 < B ^ K)
    (d : Decoded B K N D x c) (hd : D = pad B c) (g : Atom (Fin h)) :
    (∃! s : Fin 7 → Stop h, (∀ i, Work B N x (s i).1 (s i).2) ∧ GateTests B g (N,x) s) ↔
      g.Holds (wires c) := by
  apply gate_iff_room hB d _ g
  have ht : top c = span c + K := d.gap
  have hp : 0 < top c := by rw [ht]; exact Nat.add_pos_right _ (lt_of_lt_of_le (by decide : 0 < 2) hK)
  rw [hd, pad]
  exact (padding_bound hB hpow d.toLayout).1.trans (Nat.lt_add_of_pos_left hp)

end FixedQuery.Wiring
