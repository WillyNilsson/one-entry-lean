import FixedQuery.Jump
import FixedQuery.JumpSearch

/-!
A compiler for the full, two-record query under one extra local condition.
The ability to recognize occurrence at an exact key permits an ordinary
program to find the first event once it knows whether the tail is empty.
-/

namespace FixedQuery.Jump
open Nat.Partrec (Code)
open Computable
open Encodable (encode)
open First

variable {B n m : ℕ} (M : Numerical.Realization B n m)
variable {O : Set (ℕ →. ℕ)}

/-- This concerns one key at a time, independently of deciding whether
any event occurs above a threshold. -/
def KeyTest : Prop :=
  ∃ hit : ℕ → ℕ → Bool, Computable₂ hit ∧
    ∀ z k, hit z k = true ↔ ∃ x, (M.F z).valid x ∧ (M.F z).keyed.anchor x = k

theorem read_key {α : Type} [Nonempty α] (S : System α)
    (hs : S.PerTag) (b : ℕ) {d : Code} (hd : Compiler.Decides d (Compiler.Line S))
    {hit : ℕ → Bool} (hh : ∀ k, hit k = true ↔ ∃ x, S.valid x ∧ S.keyed.anchor x = k) :
    ∃ k : ℕ, (0 ∈ d.eval b ∧ k = 0 ∨
      (∃ i, i ∈ d.eval b ∧ i ≠ 0) ∧ 2*b ≤ k ∧ hit k = true ∧
      (∀ t, 2*b ≤ t → hit t = true → k ≤ t)) ∧ (k % 2 = 0 ↔ ¬ S.answer true b) := by
  obtain ⟨p,hp,hu⟩ := S.keyed.pair_unique (S.keyed_sep hs) (2*b)
  have he : S.answer true b ↔ S.result p = true := by
    constructor
    · rintro ⟨q,hq⟩
      have h := (S.matrix_iff _ _ _).mp hq
      rw [← hu q h.2]
      exact h.1
    · exact fun h => ⟨p,(S.matrix_iff _ _ _).mpr ⟨h,hp⟩⟩
  rcases p with ⟨_|x,y⟩
  · have hn : ¬ Compiler.Line S b := by
      rintro ⟨w, hw⟩
      exact hp.1 w (S.eligible_key.mpr hw)
    exact ⟨0, Or.inl ⟨(hd.spec b).mpr hn,rfl⟩, by simp [he, System.result]⟩
  · have hl : S.keyed.Least (2*b) x := hp.1
    have yes : Compiler.Line S b := ⟨x, S.eligible_key.mp hl.1⟩
    obtain ⟨i,hi⟩ := Part.dom_iff_mem.mp (hd.total b)
    have nz : i ≠ 0 := by
      rintro rfl
      exact ((hd.spec b).mp hi) yes
    refine ⟨S.keyed.anchor x, Or.inr ⟨⟨i,hi,nz⟩, hl.1.2,
      (hh _).mpr ⟨x,hl.1.1,rfl⟩, ?_⟩, ?_⟩
    · intro t ht hv
      obtain ⟨w, hw, rfl⟩ := (hh t).mp hv
      exact hl.2 w ⟨hw,ht⟩
    · rw [he]
      cases htag : S.tag x <;> simp [System.keyed, System.result, htag, Nat.add_mod]


/-- The arithmetic realization alone suffices for the necessity direction.
For sufficiency we also require a computable test of a specified key. -/
theorem witness_degree (test : KeyTest M) :
    Compiles O M.yes ↔ Nat.RecursiveIn O infOracle := by
  refine ⟨witness_lower M, fun ho => ?_⟩
  obtain ⟨hit, hc, hh⟩ := test
  obtain ⟨d, hd, he⟩ := (line_degree M).mpr ho
  obtain ⟨make, hm, hs⟩ := key_factory hit hc
  refine ⟨fun z => make (z, d z), ?_, fun z => ?_⟩
  · have post : Computable (fun x : ℕ => encode (make (x.unpair.1, decodeCode x.unpair.2))) :=
      Computable.encode.comp (hm.comp
        ((fst.comp unpair).pair (decodeCode_computable.comp (snd.comp unpair))))
    have e : Nat.RecursiveIn O (fun x => Part.some
        (encode (make (x.unpair.1, decodeCode x.unpair.2)))) :=
      RecursiveIn.iff_nat.mp post.computableIn
    have self : Nat.RecursiveIn O (fun x => Part.some x) :=
      RecursiveIn.iff_nat.mp Computable.id.computableIn
    have duo : Nat.RecursiveIn O (fun x => Part.some (Nat.pair x (encode (d x)))) :=
      (self.pair hd).of_eq (fun _ => by simp [Seq.seq])
    apply (e.comp duo).of_eq
    intro x
    simp [Nat.unpair_pair]
  · have out (b : ℕ) : ∃ k, (make (z,d z)).eval b = Part.some (k % 2) ∧
        (k % 2 = 0 ↔ ¬ M.yes z b) := by
      obtain ⟨k, hr, hbit⟩ := read_key _ (M.perTag z) b (he z) (hh z)
      rw [M.agrees]
      exact ⟨k,hs _ _ _ _ hr,hbit⟩
    constructor
    · intro b
      obtain ⟨k,hk,_⟩ := out b
      rw [hk]
      trivial
    · intro b
      obtain ⟨k,hk,hbit⟩ := out b
      rw [hk, Part.mem_some_iff, eq_comm, hbit]

end FixedQuery.Jump
