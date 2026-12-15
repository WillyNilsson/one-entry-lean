import FixedQuery.Family
import FixedQuery.Limit

/-! Even bounded vacillation among correct solver codes is impossible.
The finite set may depend on the input. We assume no supplied bound on
indices, number of guesses, convergence times, or running times. -/
namespace FixedQuery.Learning
open Nat.Partrec
open Computable

def Eventually (p : ℕ → Prop) := ∃ n, ∀ s ≥ n, p s

/-- All sufficiently late guesses lie in some finite list of correct
deciders. The list itself need not be computable from the parameter. -/
def Learns {X : Type} (P : X → ℕ → Prop) (a : X → ℕ → Code) : Prop :=
  ∀ x, ∃ L : List Code, (∀ c ∈ L, Compiler.Decides c (P x)) ∧
    Eventually (fun s => a x s ∈ L)

theorem eventually_all (L : List Code) (P : Code → ℕ → Prop)
    (h : ∀ c ∈ L, Eventually (P c)) : Eventually (fun s => ∀ c ∈ L, P c s) := by
  induction L with
  | nil => exact ⟨0,fun _ _ c hc => by simp at hc⟩
  | cons c cs ih =>
    obtain ⟨n,hn⟩ := h c (by simp)
    obtain ⟨m,hm⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    refine ⟨max n m,fun s hs d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl|ht
    · exact hn s (by omega)
    · exact hm s (by omega) d ht

theorem transfer {X : Type} {P : X → ℕ → Prop} {a : X → ℕ → Code} (h : Learns P a)
    (x : X) (F : Code → ℕ → Prop)
    (step : ∀ c, Compiler.Decides c (P x) → Eventually (F c)) :
    Eventually (fun s => F (a x s) s) := by
  obtain ⟨L,ok,n,hn⟩ := h x
  obtain ⟨m,hm⟩ := eventually_all L F (fun c hc => step c (ok c hc))
  exact ⟨max n m,fun s hs => hm s (by omega) _ (hn s (by omega))⟩

def guess (a : Code → ℕ → Code) (e : Code) (s : ℕ) :=
  decide (Code.evaln s (a (Compiler.reject (a e s)) s) 0 = some 0)

theorem guess_computable {a : Code → ℕ → Code} (h : Computable₂ a) :
    Computable₂ (guess a) := by
  apply Computable₂.mk
  have hc : Computable fun t : Code × ℕ => a (Compiler.reject (a t.1 t.2)) t.2 :=
    h.comp (Compiler.primitive_reject.to_comp.comp h) snd
  exact Primrec.eq.decide.to_comp.comp
    (Code.primrec_evaln.to_comp.comp ((snd.pair hc).pair (const 0))) (const (some 0))

theorem eventually_reject (c : Code) :
    Eventually fun s => Code.evaln s c 0 = some 0 ↔ 0 ∈ Code.eval c 0 := by
  by_cases h : 0 ∈ Code.eval c 0
  · obtain ⟨n,hn⟩ := Code.evaln_complete.mp h
    exact ⟨n,fun s hs => ⟨fun _ => h,fun _ => Code.evaln_mono hs hn⟩⟩
  · exact ⟨0,fun _ _ => ⟨fun h' => Code.evaln_sound h',fun hp => (h hp).elim⟩⟩

theorem eventually_inf {α : Type} (F : Code → First.System α)
    (marks : ∀ e, Compiler.Marked e (F e))
    {a : Code → ℕ → Code} (h : Learns (fun c => Compiler.Line (F c)) a) (e : Code) :
    Eventually fun s => guess a e s = true ↔ Runs.InfDomain e := by
  unfold guess
  apply transfer h e (fun c s =>
    decide (Code.evaln s (a (Compiler.reject c) s) 0 = some 0) = true ↔ Runs.InfDomain e)
  intro c hc
  apply transfer h (Compiler.reject c) (fun d s =>
    decide (Code.evaln s d 0 = some 0) = true ↔ Runs.InfDomain e)
  intro d hd
  obtain ⟨n,hn⟩ := eventually_reject d
  refine ⟨n,fun s hs => ?_⟩
  dsimp only at hn ⊢
  rw [decide_eq_true_iff,hn s hs,hd.spec,Compiler.at_zero (marks _)]
  change (¬∃ t, ((Compiler.reject c).eval t).Dom) ↔ Compiler.INF e
  rw [← Compiler.all_iff (marks e)]
  simp [Compiler.reject_iff hc]

/-- No algorithm for a marked family can eventually confine its suggestions
to finitely many correct ordinary solvers, even with no uniform bound. -/
theorem impossible {α : Type} (F : Code → First.System α)
    (marks : ∀ e, Compiler.Marked e (F e))
    {a : Code → ℕ → Code} (h : Computable₂ a) :
    ¬Learns (fun c => Compiler.Line (F c)) a := fun good =>
  Limit.inf_no_limit ⟨guess a,guess_computable h,eventually_inf F marks good⟩

theorem family_impossible {α : Type} [Nonempty α]
    (F : ℕ → First.System α) (key : Code → ℕ) (hk : Computable key)
    (hs : ∀ z, (F z).PerTag)
    (marks : ∀ c, Compiler.Marked c (F (key c)))
    (pos : ∀ c x, (F (key c)).valid x → (F (key c)).tag x = true)
    {a : ℕ → ℕ → Code} (ha : Computable₂ a) :
    ¬Learns (fun z => (F z).answer true) a := by
  intro good
  have hc : Computable₂ (fun e => a (key e)) := ha.comp (hk.comp fst) snd
  apply impossible (fun c => F (key c)) marks hc
  intro e
  obtain ⟨L,ok,hL⟩ := good (key e)
  refine ⟨L,fun c h => ⟨(ok c h).total,fun n => ?_⟩,hL⟩
  exact ((ok c h).spec n).trans (not_congr ((F _).only_positive (hs _) (pos e) n))

/-- Ordinary limiting compilation is a special case, with singleton lists. -/
theorem singleton {X : Type} {P : X → ℕ → Prop} {a : X → ℕ → Code}
    (h : ∀ x, ∃ c, Compiler.Decides c (P x) ∧ Eventually (fun s => a x s = c)) :
    Learns P a := by
  intro x
  obtain ⟨c,hc,n,hn⟩ := h x
  exact ⟨[c],by simpa using hc,n,fun s hs => List.mem_singleton.mpr (hn s hs)⟩

end FixedQuery.Learning
