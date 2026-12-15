import FixedQuery.Indexed
import FixedQuery.Mount
import FixedQuery.Single

/-!
# A single varying coefficient and a single raw witness

This is the marked representation theorem for arbitrary enumerable binary
relations. The output arity and the marked coordinate work simultaneously
for every base. The positive system and the decoding algorithm may depend
on the base. The final specialization uses the two universal emission sets.
-/

namespace FixedQuery.Wiring
open Raw Numerical Anchor

def pair (e t : ℕ) (i : Fin 2) := if i = 0 then e else t

@[simp] theorem pair_zero (e t : ℕ) : pair e t 0 = e := rfl
@[simp] theorem pair_one (e t : ℕ) : pair e t 1 = t := rfl

/-- All columns of a solution are actual recurrence values. In particular
the growth bound includes the predecessors used to read the powers. -/
structure Marker (S : Set (Fin 2 → ℕ)) (B n : ℕ) (a : Fin n) where
  form : ℕ → Form (Fin n)
  row : OneRow B a form
  label : Vec n → ℕ
  decode : Computable label
  accept : ℕ → Vec n → Bool
  test : Computable₂ accept
  spec : ∀ z x, accept z x = true ↔ (form z).holds (rangeB B) x
  support : ∀ z x, (form z).holds (rangeB B) x → ∃ e : ℕ, z = B ^ e
  hit : ∀ e t, pair e t ∈ S ↔ ∃ x, (form (B ^ e)).holds (rangeB B) x ∧ label x = t
  single : ∀ z x y, (form z).holds (rangeB B) x → (form z).holds (rangeB B) y →
    label x = label y → x = y
  anchor : ∀ z x y, (form z).holds (rangeB B) x → (form z).holds (rangeB B) y →
    x a = y a → label x = label y
  bounds : ∀ z x, (form z).holds (rangeB B) x →
    ∃ N : ℕ, x a = term B N ∧ ∀ i, ∃ k : ℕ, label x ≤ k ∧ k ≤ 3 * N ∧ x i = term B k

variable {B n m : ℕ} {S : Set (Fin 2 → ℕ)} {a : Fin n}

theorem Marker.anchor_bound (M : Marker S B n a) (hB : 1 < B)
    {z : ℕ} {x : Vec n} (hx : (M.form z).holds (rangeB B) x) :
    M.label x ≤ x a := by
  obtain ⟨_,_,h⟩ := M.bounds z x hx
  obtain ⟨k,hk,_,eq⟩ := h a
  exact eq.symm ▸ hk.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < B)))

theorem Marker.bijection (M : Marker S B n a) (e t : ℕ) :
    pair e t ∈ S ↔ ∃! x, (M.form (B ^ e)).holds (rangeB B) x ∧ M.label x = t := by
  rw [M.hit]
  exact ⟨fun ⟨x,hx,ht⟩ => ⟨x,⟨hx,ht⟩,fun y hy =>
    M.single _ y x hy.1 hx (hy.2.trans ht.symm)⟩, ExistsUnique.exists⟩

/-- The order of quantifiers fixes the number of columns before selecting a base. -/
theorem marker (S : Set (Fin 2 → ℕ)) (hS : REPred (fun a => a ∈ S)) :
    ∃ (n : ℕ) (a : Fin n), ∀ B : ℕ, 1 < B → Nonempty (Marker S B n a) := by
  obtain ⟨h,l,e,t,g,net⟩ := Synthesis.network S hS
  refine ⟨Fintype.card (Pin h l), pivot, fun B hB => ?_⟩
  obtain ⟨K,hK,hk⟩ := gap_exists hB 2
  obtain ⟨F,u,v,hf,hu,hv,he⟩ := board_rows hB hK e g
  obtain ⟨form,accept,label,ht,hd,spec,eq,hl,row⟩ :=
    indexed hB t (RunsAt B K e g) F u v hf hu hv he
  refine ⟨⟨form,row,label,hd,accept,ht,spec,?_,?_,?_,?_,?_⟩⟩
  · intro z x hx
    obtain ⟨b,_,r⟩ := (eq z x).mp hx
    exact ⟨_,(r.sound hB).1⟩
  · intro p r
    rw [(net (pair p r)).1,pair_zero,pair_one]
    constructor
    · rintro ⟨w,hw,hw',hg⟩
      obtain ⟨b,ok,eb⟩ := extend hB hK hk (z := B ^ p) (e := e) (by rw [hw]) hg
      exact ⟨_,(eq _ _).mpr ⟨b,rfl,ok⟩,by rw [hl,eb,hw']⟩
    · rintro ⟨x,hx,ex⟩
      obtain ⟨b,rfl,ok⟩ := (eq _ _).mp hx
      exact ⟨values b, (Nat.pow_right_inj hB).mp (ok.sound hB).1.symm,
        (hl b).symm.trans ex,(ok.sound hB).2⟩
  · intro z x y hx hy heq
    obtain ⟨b,rfl,hb⟩ := (eq _ _).mp hx
    obtain ⟨c,rfl,hc⟩ := (eq _ _).mp hy
    rw [hl,hl] at heq
    have ep := (Nat.pow_right_inj hB).mp ((hb.sound hB).1.symm.trans (hc.sound hB).1)
    have same := (net (pair (values c e) (values c t))).2 (values b) (values c)
      ⟨ep,heq,(hb.sound hB).2⟩ ⟨rfl,rfl,(hc.sound hB).2⟩
    exact congrArg (flat B) (hb.unique hB hK hk hc same)
  · intro z x y hx hy heq
    obtain ⟨b,rfl,hb⟩ := (eq _ _).mp hx
    obtain ⟨c,rfl,hc⟩ := (eq _ _).mp hy
    rw [flat_pivot,flat_pivot] at heq
    rw [hl,hl,hb.1.same hB hc.1 heq]
  · intro z x hx
    obtain ⟨b,rfl,hb⟩ := (eq _ _).mp hx
    rw [hl]
    exact ⟨_,flat_pivot B b,flat_bounds hB hK hb.1 t⟩

variable {j : Bool}

def Marker.tag (M : Marker (Tag.emittedSet j) B n a) : Tag B j n where
  form := M.form
  a := a
  label := M.label
  decode := M.decode
  accept := M.accept
  test := M.test
  spec := M.spec
  supported := M.support
  single := M.single
  anchor := M.anchor
  bounds := M.bounds
  hit p t := by
    rw [Interface.coefficient, ← M.hit]
    exact ⟨fun h => ⟨p,rfl,h⟩,fun ⟨q,hq,h⟩ =>
      (show q = p from Encodable.encode_injective hq) ▸ h⟩

theorem tags (j : Bool) : ∃ n, ∀ B : ℕ, 1 < B → ∃ T : Tag B j n, OneRow B T.a T.form := by
  obtain ⟨n,a,all⟩ := marker (Tag.emittedSet j) (Tag.emittedSet_re j)
  refine ⟨n,fun B hB => ?_⟩
  obtain ⟨M⟩ := all B hB
  exact ⟨M.tag,M.row⟩

/-- All consequences use these very same numerical systems. -/
theorem realization :
    ∃ n m, ∀ B : ℕ, 1 < B → ∃ M : Realization B n m,
      Slots.Covers M ∧ Jump.IndexWindow M := by
  obtain ⟨n,hn⟩ := tags false
  obtain ⟨m,hm⟩ := tags true
  refine ⟨n,m,fun B hB => ?_⟩
  obtain ⟨L,_⟩ := hn B hB
  obtain ⟨R,_⟩ := hm B hB
  exact ⟨Tag.realize hB L R,Tag.covers hB L R,Tag.window hB L R⟩

end FixedQuery.Wiring
