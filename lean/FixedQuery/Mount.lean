import FixedQuery.Board
import FixedQuery.Gates
import FixedQuery.View
import FixedQuery.Rows

/-! # Simultaneous realization of all gates, without unused columns

A network solution fixes the entire board including the coefficient block.
The column in the single variable-coefficient equation is the anchor itself.
-/
namespace FixedQuery.Wiring
open Anchor

variable {B K z h l : ℕ} {e : Fin h} {g : Fin l → Atom (Fin h)}
  {b b' : Board h l}

def ports (b : Board h l) (i : Fin l) : Fin 7 → Stop h := fun j => b (port i j)

def Tests (B : ℕ) (e : Fin h) (g : Fin l → Atom (Fin h)) (b : Board h l) :=
  move B e b ∧ ∀ i, GateTests B (g i) (b root) (ports b i)

def RunsAt (B K : ℕ) (e : Fin h) (g : Fin l → Atom (Fin h)) (z : ℕ) (b : Board h l) :=
  Base B K b ∧ Tests B e g b ∧ Match B z b

theorem base_checks (hB : 1 < B) (K : ℕ) :
    Checks (Basic B address) (Base (h := h) (l := l) B K) := by
  have s (p : Place l) := seen (h := h) B p
  apply Checks.both (frame_checks hB K (s root) (s left) (s right))
  apply Checks.both (work_checks (s root) (s mark))
  exact Checks.all (P := fun (i : Fin l) (b : Board h l) => ∀ j, Work B (b root).1 (b root).2
    (b (port i j)).1 (b (port i j)).2) fun i =>
      Checks.all (P := fun (j : Fin 7) (b : Board h l) => Work B (b root).1 (b root).2
        (b (port i j)).1 (b (port i j)).2) fun j => work_checks (s root) (s (port i j))

theorem test_checks (hB : 1 < B) (K : ℕ) (e : Fin h) (g : Fin l → Atom (Fin h)) :
    Checks (Extra (Basic B address) (Base B K)) (Tests B e g) := by
  have r (p : Place l) := readable (P := Base B K) hB (seen (h := h) B p)
    (fun _ a => (a.work p).read)
  exact .both (.eq ((r root).digit e.succ.castSucc)
      (.scale B ((r mark).digit e.castSucc.castSucc)))
    (.all (P := fun (i : Fin l) (b : Board h l) => GateTests B (g i) (b root) (ports b i))
      fun i => gate_checks (a := fun b : Board h l => b root) (s := fun b => ports b i) (g i) (r root) (fun j => r (port i j)))

theorem board_rows (hB : 1 < B) (hK : 2 ≤ K) (e : Fin h) (g : Fin l → Atom (Fin h)) :
    ∃ (F : Raw.Form (Pin h l)) (u v : Raw.Term (Pin h l)), Positive F ∧ Hom u ∧ Hom v ∧
      ∀ z y, (F.holds (fun t => ∃ k, t = term B k) y ∧
        z * y ((root,none),true) + u.val y = v.val y) ↔
      ∃ b, y = packed B address b ∧ RunsAt B K e g z b := by
  obtain ⟨F,u,v,hf,hu,hv,hr⟩ := rows_positive hB address onto
    (base_checks hB K) (test_checks hB K e g) (root,none) (seen B mark).mass_span
  refine ⟨F,u,v,hf,hu,hv,fun z y => (hr z y).trans ?_⟩
  exact ⟨fun ⟨b,he,_,a⟩ => ⟨b,he,a⟩,
    fun ⟨b,he,a⟩ => ⟨b,he,fun j => (a.1.bounds hB hK e j).1,a⟩⟩

theorem RunsAt.sound (hB : 1 < B) (a : RunsAt B K e g z b) :
    z = B ^ values b e ∧ ∀ i, (g i).Holds (values b) := by
  obtain ⟨D,c,d⟩ := decode hB (show AnchorRows B K (b root).1 (b root).2 from a.1.1.1)
  have hd := ((d.boundary_iff hB).mp a.1.1.2.2.2).1
  refine ⟨a.1.code hB a.2.1.1 a.2.2, fun i => ?_⟩
  rw [values, d.digits, wires_shift]
  exact gate_sound hB d hd (g i) (s := ports b i) (a.1.2.2 i) (a.2.1.2 i)

private def join (f : Frame h) (m : Stop h) (s : Fin l → Fin 7 → Stop h) : Board h l :=
  Sum.elim (fun p => if p.1 then (if p.2 then m else (f.w,f.v))
    else (if p.2 then (f.p,f.u) else (f.N,f.x))) (fun p => s p.1 p.2)

private theorem local_iff (hB : 1 < B) (hK : 2 ≤ K) (hk : 2+1 < B ^ K)
    {f : Frame h} (a : f.Rows B K) (q : Atom (Fin h)) :
    (∃! s : Fin 7 → Stop h, (∀ i, Work B f.N f.x (s i).1 (s i).2) ∧
      GateTests B q (f.N,f.x) s) ↔ q.Holds (wires f.x) := by
  obtain ⟨D,c,d⟩ := decode hB a.1
  have hd := ((d.boundary_iff hB).mp a.2.2.2).1
  rw [gate_iff hB hK hk d hd, d.digits, wires_shift]

theorem extend (hB : 1 < B) (hK : 2 ≤ K) (hk : 2+1 < B ^ K)
    {v : Fin h → ℕ} (he : z = B ^ v e) (hg : ∀ i, (g i).Holds v) :
    ∃ b, RunsAt B K e g z b ∧ values b = v := by
  let f := encode B K v
  have a : f.Rows B K := fromOffsets_rows hB (offsets_layout (by omega) v)
  have hv : wires f.x = v := wires_encode B K v
  have hm : z = B ^ wires f.x e := by rw [hv,he]
  obtain ⟨y,⟨w,hy⟩,_⟩ := (a.coefficient hB e z).mpr hm
  have gate (i : Fin l) := ((local_iff hB hK hk a (g i)).mpr (by rw [hv]; exact hg i)).exists
  choose s hs using gate
  refine ⟨join f (f.N + wires f.x e,y) s,
    ⟨⟨a,w,fun i => (hs i).1⟩,⟨?_,fun i => (hs i).2⟩,hy⟩,hv⟩
  exact ((a.external_iff hB w e z).mpr ⟨rfl,hm⟩).1

private theorem mark_unique (hB : 1 < B) {f : Frame h} (a : f.Rows B K)
    {u v : Stop h} (w : Work B f.N f.x u.1 u.2) (w' : Work B f.N f.x v.1 v.2)
    (hm : B ^ f.x e.succ.castSucc = B * B ^ u.2 e.castSucc.castSucc)
    (hm' : B ^ f.x e.succ.castSucc = B * B ^ v.2 e.castSucc.castSucc)
    (hz : z * term B f.N = mass B u.2) (hz' : z * term B f.N = mass B v.2) : u = v := by
  have eu := ((a.external_iff hB w e z).mp ⟨hm,hz⟩).1
  have ev := ((a.external_iff hB w' e z).mp ⟨hm',hz'⟩).1
  have main := eu.trans ev.symm
  obtain ⟨D,c,d⟩ := decode hB a.1
  exact Prod.ext main (by rw [((d.work_iff hB).mp w).2.2, ((d.work_iff hB).mp w').2.2, main])

theorem RunsAt.unique (hB : 1 < B) (hK : 2 ≤ K) (hk : 2+1 < B ^ K)
    (a : RunsAt B K e g z b) (a' : RunsAt B K e g z b') (hv : values b = values b') :
    b = b' := by
  have hf : frame b = frame b' := (a.1.1.recover hB).trans
    ((congrArg (encode B K) hv).trans (a'.1.1.recover hB).symm)
  have hr : b root = b' root := Prod.ext (congrArg Frame.N hf) (congrArg Frame.x hf)
  funext p
  rcases p with ⟨_ | _, _ | _⟩ | ⟨i,j⟩
  · exact hr
  · exact Prod.ext (congrArg Frame.p hf) (congrArg Frame.u hf)
  · exact Prod.ext (congrArg Frame.w hf) (congrArg Frame.v hf)
  · have w := a'.1.2.1
    have m := a'.2.1.1
    have r := a'.2.2
    unfold move at m
    unfold Match at r
    rw [← hr] at w m r
    exact mark_unique hB a.1.1 (e := e) a.1.2.1 w a.2.1.1 m a.2.2 r
  · have test := a'.2.1.2 i
    have w := a'.1.2.2 i
    rw [← hr] at test w
    have gates := (local_iff hB hK hk a.1.1 (g i)).mpr ((a.sound hB).2 i)
    exact congrFun (gates.unique (y₁ := ports b i) (y₂ := ports b' i)
      ⟨a.1.2.2 i,a.2.1.2 i⟩ ⟨w,test⟩) j

end FixedQuery.Wiring
