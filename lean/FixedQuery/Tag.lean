import FixedQuery.JumpGeometry

/-!
# From two one-sided systems to one numerical family

A tag carries one quantifier-free formula on a fixed vector, a designated
coordinate and a computable label. The index bounds refer to every slot of
that vector. The construction below retains the exact formulas and uses
the actual coordinates as the raw list.
-/

namespace FixedQuery

open Nat.Partrec (Code)
open Raw (Vec Form Event)
open Numerical (rangeB Realization)
open Emission (Emitted Request)
open Interface (coefficient coefficient_computable)
open Computable

structure Tag (B : ℕ) (j : Bool) (n : ℕ) where
  form : ℕ → Form (Fin n)
  a : Fin n
  label : Vec n → ℕ
  decode : Computable label
  accept : ℕ → Vec n → Bool
  test : Computable₂ accept
  spec : ∀ z x, accept z x = true ↔ (form z).holds (rangeB B) x
  supported : ∀ z x, (form z).holds (rangeB B) x → ∃ e : ℕ, z = B ^ e
  hit : ∀ (p : Code) t, Emitted p (j,t) ↔
    ∃ x, (form (coefficient B p)).holds (rangeB B) x ∧ label x = t
  single : ∀ z x y, (form z).holds (rangeB B) x → (form z).holds (rangeB B) y →
    label x = label y → x = y
  anchor : ∀ z x y, (form z).holds (rangeB B) x → (form z).holds (rangeB B) y →
    x a = y a → label x = label y
  bounds : ∀ z x, (form z).holds (rangeB B) x →
    ∃ N : ℕ, x a = N * B ^ N ∧ ∀ i, ∃ k : ℕ, label x ≤ k ∧ k ≤ 3 * N ∧ x i = k * B ^ k

namespace Tag

/-- The two free variables in the single-fold input are a program number
and a label. The tag is fixed before taking the representation. -/
def emittedSet (j : Bool) : Set (Fin 2 → ℕ) :=
  {a | ∃ p : Code, Encodable.encode p = a 0 ∧ Emitted p (j,a 1)}

theorem emittedSet_re (j : Bool) : REPred (fun a => a ∈ emittedSet j) := by
  let f (a : Fin 2 → ℕ) : Request := (Denumerable.ofNat Code (a 0), j, a 1)
  have hc : Computable f :=
    ((Primrec.ofNat Code).to_comp.comp (fin_app.comp Computable.id (const 0))).pair
      ((const j).pair (fin_app.comp Computable.id (const 1)))
  have he : REPred fun a => Emitted (f a).1 (f a).2 := Partrec.comp Emission.emitted_re hc
  apply he.of_eq
  intro a
  change Emitted (Denumerable.ofNat Code (a 0)) (j, a 1) ↔
    ∃ p : Code, Encodable.encode p = a 0 ∧ Emitted p (j, a 1)
  constructor
  · exact fun h => ⟨_, Denumerable.encode_ofNat _, h⟩
  · rintro ⟨p,hp,h⟩
    rw [← hp, Denumerable.ofNat_encode]
    exact h

variable {B n m : ℕ} {j : Bool}

private theorem lower (T : Tag B j n) (hB : 1 < B) (z : ℕ) (x : Vec n)
    (hx : (T.form z).holds (rangeB B) x) : T.label x ≤ x T.a := by
  obtain ⟨_,_,hi⟩ := T.bounds z x hx
  obtain ⟨k,hk,_,ha⟩ := hi T.a
  rw [ha]
  exact hk.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

private theorem support (T : Tag B j n) (z : ℕ) (x : Vec n)
    (hx : (T.form z).holds (rangeB B) x) : ∃ p, z = coefficient B p := by
  obtain ⟨e,he⟩ := T.supported z x hx
  exact ⟨Denumerable.ofNat Code e, by rw [he, coefficient, Denumerable.encode_ofNat]⟩

variable (L : Tag B false n) (R : Tag B true m)

def data (z : ℕ) : Raw.Input n m := ⟨L.form z, R.form z, L.a, R.a⟩

def family (z : ℕ) := Raw.sys (data L R z) (rangeB B)

def readLabel : Event n m → ℕ := Sum.elim L.label R.label

private theorem read_comp : Computable (readLabel L R) :=
  Computable.id.sumCasesOn (L.decode.comp snd).to₂ (R.decode.comp snd).to₂

private theorem anchor_comp : Computable₂ (fun p => (family L R (coefficient B p)).anchor) := by
  have ha : Computable (fun x : Vec n => x L.a) := fin_app.comp Computable.id (const L.a)
  have hd : Computable (fun x : Vec m => x R.a) := fin_app.comp Computable.id (const R.a)
  have h : Computable (Sum.elim (fun x : Vec n => x L.a) (fun x : Vec m => x R.a)) :=
    Computable.id.sumCasesOn (ha.comp snd).to₂ (hd.comp snd).to₂
  exact h.comp snd

def check (q : Request) (x : Event n m) : Bool :=
  Sum.elim (L.accept (coefficient B q.1)) (R.accept (coefficient B q.1)) x &&
  decide (((family L R (coefficient B q.1)).tag x, readLabel L R x) = q.2)

private theorem check_comp : Computable₂ (check L R) := by
  have h : Computable (fun p : Request × Event n m => coefficient B p.1.1) :=
    (coefficient_computable B).comp (fst.comp fst)
  have ht : Computable (Sum.elim (fun _ : Vec n => false) (fun _ : Vec m => true)) :=
    Computable.id.sumCasesOn (const false).to₂ (const true).to₂
  have ha : Computable (fun p : Request × Event n m =>
      Sum.elim (L.accept (coefficient B p.1.1)) (R.accept (coefficient B p.1.1)) p.2) :=
    snd.sumCasesOn (L.test.comp (h.comp fst) snd).to₂ (R.test.comp (h.comp fst) snd).to₂
  exact Primrec.and.to_comp.comp ha (Primrec.eq.decide.to_comp.comp
    ((ht.comp snd).pair ((read_comp L R).comp snd)) (snd.comp fst))

theorem check_iff (p : Code) (v : Emission.Event) (x : Event n m) :
    check L R (p,v) x = true ↔ (family L R (coefficient B p)).valid x ∧
      ((family L R (coefficient B p)).tag x, readLabel L R x) = v := by
  rw [check, Bool.and_eq_true, decide_eq_true_iff]
  exact and_congr_left fun _ => by
    cases x with
    | inl x => exact L.spec _ x
    | inr y => exact R.spec _ y

private theorem exact_emission (p : Code) (v : Emission.Event) :
    Emitted p v ↔ ∃ x, check L R (p,v) x = true := by
  rcases v with ⟨j,t⟩
  cases j
  · rw [L.hit p t]
    constructor
    · rintro ⟨x,hx,ht⟩
      exact ⟨.inl x,(check_iff L R _ _ _).mpr ⟨hx,Prod.ext rfl ht⟩⟩
    · rintro ⟨x,hx⟩
      obtain ⟨hv,he⟩ := (check_iff L R _ _ _).mp hx
      cases x with
      | inl x => exact ⟨x,hv,congrArg Prod.snd he⟩
      | inr y => exact Bool.noConfusion (show true = false from congrArg Prod.fst he)
  · rw [R.hit p t]
    constructor
    · rintro ⟨y,hy,ht⟩
      exact ⟨.inr y,(check_iff L R _ _ _).mpr ⟨hy,Prod.ext rfl ht⟩⟩
    · rintro ⟨x,hx⟩
      obtain ⟨hv,he⟩ := (check_iff L R _ _ _).mp hx
      cases x with
      | inl x => exact Bool.noConfusion (show false = true from congrArg Prod.fst he)
      | inr y => exact ⟨y,hv,congrArg Prod.snd he⟩

private theorem check_unique (q : Request) (x y : Event n m)
    (hx : check L R q x = true) (hy : check L R q y = true) : x = y := by
  obtain ⟨vx,ex⟩ := (check_iff L R _ _ _).mp hx
  obtain ⟨vy,ey⟩ := (check_iff L R _ _ _).mp hy
  have ht := congrArg Prod.fst (ex.trans ey.symm)
  have hl := congrArg Prod.snd (ex.trans ey.symm)
  cases x <;> cases y
  · exact congrArg Sum.inl (L.single _ _ _ vx vy hl)
  · exact Bool.noConfusion (show false = true from ht)
  · exact Bool.noConfusion (show true = false from ht)
  · exact congrArg Sum.inr (R.single _ _ _ vx vy hl)

theorem coordinates (z : ℕ) (x : Event n m) (hx : (family L R z).valid x) :
    ∃ N : ℕ, (family L R z).anchor x = N * B ^ N ∧
      ∀ v ∈ Slots.values x, ∃ k : ℕ, readLabel L R x ≤ k ∧ k ≤ 3 * N ∧ v = k * B ^ k := by
  cases x with
  | inl x =>
    obtain ⟨N,hn,hi⟩ := L.bounds z x hx
    exact ⟨N,hn,(Slots.all_left x _).mpr hi⟩
  | inr y =>
    obtain ⟨N,hn,hi⟩ := R.bounds z y hx
    exact ⟨N,hn,(Slots.all_right y _).mpr hi⟩


/-- No padding coordinates in the disjoint union. The cutoff for growth
is the requested index itself, uniformly in the program. -/
def realize (hB : 1 < B) (L : Tag B false n) (R : Tag B true m) : Realization B n m where
  system p := family L R (coefficient B p)
  label _ := readLabel L R
  test := check L R
  test_comp := check_comp L R
  anchor_comp := anchor_comp L R
  spec := check_iff L R
  hit := exact_emission L R
  single := check_unique L R
  floor := by
    intro q x hx
    obtain ⟨hv,he⟩ := (check_iff L R _ _ _).mp hx
    have hl : readLabel L R x = q.2.2 := congrArg Prod.snd he
    rw [← hl]
    cases x with
    | inl x => exact lower L hB _ _ hv
    | inr y => exact lower R hB _ _ hv
  base := hB
  F := family L R
  at_power _ := rfl
  supported := by
    intro z x hx
    cases x with
    | inl x => exact support L _ _ hx
    | inr y => exact support R _ _ hx
  decode := (read_comp L R).comp snd
  anchor_label := by
    intro p x y hx hy ht ha
    cases x <;> cases y
    · exact L.anchor _ _ _ hx hy ha
    · exact Bool.noConfusion (show false = true from ht)
    · exact Bool.noConfusion (show true = false from ht)
    · exact R.anchor _ _ _ hx hy ha
  raw := Slots.values
  restricted := by
    intro p x hx v hv
    obtain ⟨_,_,hi⟩ := coordinates L R _ x hx
    obtain ⟨k,_,_,hk⟩ := hi v hv
    exact ⟨k,hk⟩
  contains_anchor := by
    intro p x _
    cases x with
    | inl x => exact (Slots.mem_left x _).mpr ⟨L.a,rfl⟩
    | inr y => exact (Slots.mem_right y _).mpr ⟨R.a,rfl⟩
  growth := by
    intro p k
    refine ⟨k,?_⟩
    intro x hx ht v hv
    obtain ⟨_,_,hi⟩ := coordinates L R _ x hx
    obtain ⟨i,hl,_,he⟩ := hi v hv
    exact ⟨i,ht.trans hl,he⟩
  data := data L R
  link _ := rfl

theorem covers (hB : 1 < B) (L : Tag B false n) (R : Tag B true m) :
    Slots.Covers (realize hB L R) :=
  Slots.covers_of_eq _ rfl

theorem window (hB : 1 < B) (L : Tag B false n) (R : Tag B true m) :
    Jump.IndexWindow (realize hB L R) := by
  intro p x hx
  obtain ⟨N,hn,hi⟩ := coordinates L R (coefficient B p) x hx
  refine ⟨N,hn,?_⟩
  intro v hv
  obtain ⟨k,_,hk,he⟩ := hi v hv
  exact ⟨k,hk,he⟩

end Tag
end FixedQuery
