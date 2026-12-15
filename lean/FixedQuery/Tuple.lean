import FixedQuery.TupleSearch
import FixedQuery.One

/-!
# Compiling the full winning tuple

For a fixed family, a computable transformation turns a cutoff decider
into a program returning the bit and every entry of both leading records.
The transformation uses the exact-key lookup only. In particular it need
not know how a coefficient was obtained, or whether the system is empty.
-/

namespace FixedQuery.Tuple
open Nat.Partrec (Code)
open Computable
open Raw (Vec Event Fields)
open Numerical (Realization)

variable {B n m : ℕ}

abbrev Flat (n m : ℕ) := ℕ × ℕ × Vec n × Vec m × ℕ

def flatten (w : Fields n m) : Flat n m := (w.p,w.t,w.l,w.r,w.k)

private def code (a b : Flat n m) : ℕ :=
  @Encodable.encode _ (inferInstance : Primcodable (Flat n m × Flat n m)).toEncodable (a,b)

/-- The first coordinate of the pairing is the answer bit. The second
encodes all 2(n+m+3) numbers, including the inactive slots. -/
def number (j : Bool) (w : Bool → Fields n m) : ℕ :=
  Nat.pair j.toNat (code (flatten (w false)) (flatten (w true)))

theorem number_inj {i j : Bool} {v w : Bool → Fields n m}
    (h : number i v = number j w) : i = j ∧ v = w := by
  have eq := congrArg Nat.unpair h
  simp only [number, Nat.unpair_pair, Prod.mk.injEq] at eq
  have hflat : Function.Injective (@Encodable.encode _
      (inferInstance : Primcodable (Flat n m × Flat n m)).toEncodable) :=
    @Encodable.encode_injective _ (inferInstance : Primcodable (Flat n m × Flat n m)).toEncodable
  have hp := hflat (show code (flatten (v false)) (flatten (v true)) =
      code (flatten (w false)) (flatten (w true)) from eq.2)
  have he : Function.Injective (flatten (n := n) (m := m)) := by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h
    simpa [flatten] using h
  refine ⟨?_,funext fun b => ?_⟩
  · have := eq.1
    cases i <;> cases j <;> simp_all only [Bool.toNat_false, Bool.toNat_true, Nat.zero_ne_one, Nat.one_ne_zero]
  · cases b
    · exact he (congrArg Prod.fst hp)
    · exact he (congrArg Prod.snd hp)

def line (u : Found n m) : Flat n m :=
  Option.casesOn u (0,0,fun _ => 0,fun _ => 0,0) fun p =>
    Sum.elim (fun x => (1,0,x,fun _ => 0,p.1)) (fun y => (1,1,fun _ => 0,y,p.1)) p.2

private theorem line_comp : Computable (line (n := n) (m := m)) := by
  have hs : Computable (fun p : ℕ × Event n m =>
      Sum.elim (fun x => (1,0,x,fun _ : Fin m => 0,p.1))
        (fun y => (1,1,fun _ : Fin n => 0,y,p.1)) p.2 : ℕ × Event n m → Flat n m) :=
    snd.sumCasesOn
      ((const 1).pair ((const 0).pair
        (snd.pair ((const (fun _ => 0)).pair (fst.comp fst))))).to₂
      ((const 1).pair ((const 1).pair
        ((const (fun _ => 0)).pair (snd.pair (fst.comp fst))))).to₂
  exact Computable.id.option_casesOn (const _) (hs.comp snd).to₂

def write (a b : Found n m) : ℕ :=
  Nat.pair (line a).2.1 (code (line a) (line b))

private theorem write_comp : Computable₂ (write (n := n) (m := m)) := by
  have hc : Computable₂ (code (n := n) (m := m)) := Computable.encode
  exact Primrec₂.natPair.to_comp.comp (fst.comp (snd.comp (line_comp.comp fst)))
    (hc.comp (line_comp.comp fst) (line_comp.comp snd))

variable (M : Realization B n m)

/-- The ordinary program must halt on every input and return the entire
winning record, with its tag. -/
def Prints (z : ℕ) (d : Code) : Prop :=
  ∀ b, ∃ j w, M.win z j b w ∧ d.eval b = Part.some (number j w)

private theorem line_entry (z : ℕ) (u : Option (Event n m)) :
    line (entry M z u) = flatten (Raw.pack (M.data z) u) := by
  rw [entry,M.link z]
  rcases u with _|x|y <;> rfl

private theorem write_entry (z : ℕ) (u v : Option (Event n m)) :
    write (entry M z u) (entry M z v) =
    number ((M.F z).result (u,v)) (Raw.encode (M.data z) (u,v)) := by
  rw [write,line_entry,line_entry,M.link]
  rcases u with _|x|y <;> rfl

private def following (b : ℕ) (u : Found n m) : ℕ :=
  Option.casesOn u (2*b) fun p => p.1 + 1

private theorem following_comp : Computable₂ (following (n := n) (m := m)) :=
  snd.option_casesOn (Primrec.nat_mul.to_comp.comp (const 2) fst)
    (Primrec.nat_add.to_comp.comp (fst.comp snd) (const 1)).to₂

variable (f : ℕ × ℕ → Option (Event n m))

private def run (q : ℕ × Code) (b : ℕ) : Part ℕ :=
  (choose f q (2*b)).bind fun u => (choose f q (following b u)).map (write u)

private theorem run_comp (hf : Computable f) : Partrec₂ (run f) := by
  have h := choose_comp f hf
  have first : Partrec (fun v : (ℕ × Code) × ℕ => choose f v.1 (2 * v.2)) :=
    h.comp fst (Primrec.nat_mul.to_comp.comp (const 2) snd)
  have second : Partrec (fun v : ((ℕ × Code) × ℕ) × Found n m =>
      choose f v.1.1 (following v.1.2 v.2)) :=
    h.comp (fst.comp fst) (following_comp.comp (snd.comp fst) snd)
  exact first.bind (second.map (write_comp.comp (snd.comp fst) snd).to₂).to₂

theorem factory (ht : Jump.KeyTest M) :
    ∃ make : ℕ × Code → Code, Computable make ∧
      ∀ z d, Compiler.Decides d (Compiler.Line (M.F z)) → Prints M z (make (z,d)) := by
  obtain ⟨g,hg,hl⟩ := lookup_exists M ht
  obtain ⟨make,hm,he⟩ := Runs.specialize_program (run_comp g hg)
  refine ⟨make,hm,fun z d hd b => ?_⟩
  obtain ⟨⟨u,v⟩,hp,_⟩ := (M.F z).keyed.pair_unique ((M.F z).keyed_sep (M.perTag z)) (2*b)
  refine ⟨(M.F z).result (u,v),Raw.encode (M.data z) (u,v),?_,?_⟩
  · apply (Raw.on_codes _ _ _ _ _).mpr
    rw [← M.link]
    exact ((M.F z).matrix_iff _ _ _).mpr ⟨rfl,hp⟩
  · have hn : (M.F z).keyed.Pick (following b (entry M z u)) v := by
      cases u with
      | none =>
        have hv : v = none := hp.2
        rw [hv]
        exact hp.1
      | some x => exact hp.2
    rw [he,run,choose_eq M g hl z d hd (2*b) u hp.1,Part.bind_some,
      choose_eq M g hl z d hd _ v hn,← write_entry]
    rfl

/-- The transformation for reading the decision bit is uniform even in
the family. It accepts a program for both records in the stated encoding. -/
theorem reader :
    ∃ read : Code → Code, Computable read ∧
      ∀ z d, Prints M z d → Compiler.Decides (read d) (M.yes z) := by
  let bit (d : Code) (b : ℕ) := (d.eval b).map (fun n => n.unpair.1)
  have hc : Partrec₂ bit := Code.eval_part.map (fst.comp (unpair.comp snd)).to₂
  obtain ⟨read,hr,he⟩ := Runs.specialize_program hc
  refine ⟨read,hr,fun z d hd => ?_⟩
  have hh (b : ℕ) : ∃ j : Bool, (M.yes z b ↔ j = true) ∧
      (read d).eval b = Part.some j.toNat := by
    obtain ⟨j,w,hw,hv⟩ := hd b
    refine ⟨j,?_,?_⟩
    · constructor
      · rintro ⟨v,hv⟩
        obtain ⟨q,_,hu⟩ := (M.every_coefficient z b).1
        exact congrArg Prod.fst ((hu (j,w) hw).trans (hu (true,v) hv).symm)
      · rintro rfl
        exact ⟨w,hw⟩
    · rw [he]
      unfold bit
      rw [hv]
      simp [number]
  constructor
  · intro b
    obtain ⟨_,_,eq⟩ := hh b
    rw [eq]
    exact trivial
  · intro b
    obtain ⟨j,hj,eq⟩ := hh b
    rw [eq,hj]
    cases j <;> simp

/-- A single request for a witness program suffices, even if the program
index is chosen adversarially among all correct replies. -/
theorem one :
    ∃ q : Code → ℕ, Computable q ∧ ∃ post : Code × Code →. ℕ, Partrec post ∧
      ∀ e d, Prints M (q e) d →
        (post (e,d)).Dom ∧ (0 ∈ post (e,d) ↔ Runs.InfDomain e) := by
  obtain ⟨read,hr,he⟩ := reader M
  obtain ⟨q,hq,post,hp,h⟩ := One.one_witness M
  exact ⟨q,hq,fun p => post (p.1,read p.2),hp.comp (fst.pair (hr.comp snd)),
    fun e d hd => h e _ (he _ d hd)⟩

def Compiles (O : Set (ℕ →. ℕ)) (M : Realization B n m) : Prop :=
  ∃ compiler : ℕ → Code,
    Nat.RecursiveIn O (fun z => Part.some (Encodable.encode (compiler z))) ∧
    ∀ z, Prints M z (compiler z)

private theorem postprocess {O : Set (ℕ →. ℕ)}
    {d : ℕ → Code} (hd : Nat.RecursiveIn O (fun x => Part.some (Encodable.encode (d x))))
    {make : ℕ × Code → Code} (hm : Computable make) :
    Nat.RecursiveIn O (fun x => Part.some (Encodable.encode (make (x,d x)))) := by
  have post : Computable (fun x : ℕ =>
      Encodable.encode (make (x.unpair.1, Jump.decodeCode x.unpair.2))) :=
    Computable.encode.comp (hm.comp
      ((fst.comp unpair).pair (Jump.decodeCode_computable.comp (snd.comp unpair))))
  have e : Nat.RecursiveIn O (fun x => Part.some
      (Encodable.encode (make (x.unpair.1, Jump.decodeCode x.unpair.2)))) :=
    RecursiveIn.iff_nat.mp post.computableIn
  have self : Nat.RecursiveIn O (fun x => Part.some x) :=
    RecursiveIn.iff_nat.mp Computable.id.computableIn
  have duo : Nat.RecursiveIn O (fun x => Part.some (Nat.pair x (Encodable.encode (d x)))) :=
    (self.pair hd).of_eq (fun _ => by simp [Seq.seq])
  exact (e.comp duo).of_eq (fun _ => by simp)

/-- The oracle is used to compile. The returned program itself requires
no oracle. Necessity uses only the winning bit. -/
theorem degree (hw : Jump.IndexWindow M) (O : Set (ℕ →. ℕ)) :
    Compiles O M ↔ Nat.RecursiveIn O Jump.infOracle := by
  constructor
  · rintro ⟨d,hd,h⟩
    obtain ⟨read,hr,he⟩ := reader M
    apply Jump.witness_lower M
    exact ⟨fun z => read (d z),postprocess hd (make := fun t => read t.2) (hr.comp snd),
      fun z => he _ _ (h z)⟩
  · intro ho
    obtain ⟨d,hd,h⟩ := (Jump.line_degree M).mpr ho
    obtain ⟨make,hm,he⟩ := factory M (Jump.key_of_window M hw)
    exact ⟨fun z => make (z,d z),postprocess hd hm,fun z => he _ _ (h z)⟩

end FixedQuery.Tuple
