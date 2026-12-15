import FixedQuery.Board
import FixedQuery.View
import FixedQuery.Gates

/-!
# Reading a program number directly as one matrix entry

Write X for the last offset after the h wire gaps. Reserve one more digit,
at an initially unknown exponent d. The main index is M = B^d + N, where
N is the sum of the lower digits. The boundary rows fix D = X + 4 B^X.
Requiring the single new recurrence variable q to equal the power at
M + e forces d = N + e. Now q = B^(M+e) and z q = R(M+e) force z = e.
-/

namespace FixedQuery.Direct
open Anchor Wiring

variable {B K z q h l : ℕ} {b : Board h l}

/-- All blocks read the same anchor. The reserved gap at the top is free. -/
def Base (B : ℕ) (b : Board h l) : Prop :=
  (∀ p, Work B (b root).1 (b root).2 (b p).1 (b p).2) ∧
  mass B (b root).2 = term B (b root).1 ∧
  B ^ (b right).1 = B ^ (b root).2 0 ∧
  B ^ (b left).2 (Fin.last h).castSucc = B ^ (b right).2 0 ∧
  mass B (b left).2 + 4 * B ^ (b right).1 = term B (b left).1

def Test (B : ℕ) (e : Fin h) (g : Fin l → Atom (Fin h)) (b : Board h l) : Prop :=
  move B e b ∧ ∀ i, GateTests B (g i) (b root) (fun j => b (port i j))

/-- The extra raw coordinate is in the same recurrence range as all others. -/
def Coeff (B z q : ℕ) (b : Board h l) : Prop :=
  (∃ i, q = term B i) ∧ q = B ^ (b mark).1 ∧
    z * q = remainder B (b mark).1 (b mark).2

theorem Base.work (a : Base B b) (p : Place l) :
    Work B (b root).1 (b root).2 (b p).1 (b p).2 := a.1 p

private theorem check_all {X I : Type} [Fintype I] {S : Set (X → ℕ)} {P : I → X → Prop}
    (a : ∀ i, Checks S (P i)) : Checks S (fun x => ∀ i, P i x) := by
  let e := Fintype.equivFin I
  apply Checks.iff (Checks.all (P := fun i => P (e.symm i)) (fun i => a _))
  exact fun x => (e.symm.surjective.forall (p := fun i => P i x)).symm

theorem base_checks (_hB : 1 < B) :
    Checks (Basic B address) (Base (h := h) (l := l) B) := by
  have v (p : Place l) := seen (h := h) B p
  refine .both (check_all (P := fun p (b : Board h l) =>
    Work B (b root).1 (b root).2 (b p).1 (b p).2) (fun p => work_checks (v root) (v p))) ?_
  exact .both (.eq (v root).mass_span (v root).main)
    (.both (.eq (v right).power ((v root).digit 0))
    (.both (.eq ((v left).digit _) ((v right).digit 0))
    (.eq ((v left).mass_span.add ((v right).power.scale 4)) (v left).main)))

theorem test_checks (hB : 1 < B) (e : Fin h) (g : Fin l → Atom (Fin h)) :
    Checks (Extra (Basic B address) (Base B)) (Test B e g) := by
  have v (p : Place l) := readable (P := Base B) hB (seen (h := h) B p)
    (fun _ a => (a.work p).read)
  refine .both (.eq ((v root).digit _) ((v mark).digit _ |>.scale B)) ?_
  exact .all (P := fun i (b : Board h l) => GateTests B (g i) (b root) (fun j => b (port i j)))
    (fun i => gate_checks (s := fun (b : Board h l) j => b (port i j)) (g i) (v root) (fun j => v _))

end FixedQuery.Direct
