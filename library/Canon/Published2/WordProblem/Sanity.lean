import Canon.Lemmas.Braid.Dehornoy.SignFunction
import Canon.Published2.WordProblem
import Mathlib.Computability.Halting
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Tests for solutions of the word problem

Free reduction solves the word problem for all free groups of finite rank. A solution also decides
whether two words represent the same element. No algorithm solves the word problem for a class of
groups in which a generator is trivial exactly when a program does not halt.
-/

namespace Published2.WordProblemTests

open FreeGroup

/-- Free reduction solves the word problem for the free groups of finite rank. -/
theorem solvesWordProblem_freeGroup :
    SolvesWordProblem (fun n : ℕ => (FreeGroup.of : Fin n → FreeGroup (Fin n)))
      fun _ w => decide (reduce w = []) := by
  have h1 : ∀ {α : Type} [DecidableEq α] (w : List (α × Bool)), reduce w = [] ↔ mk w = 1 :=
    fun w => by rw [← toWord_mk, toWord_eq_nil_iff]
  refine ⟨((Primrec.eq.decide.comp Braid.primrec_reduce (.const [])).comp .snd).to_comp,
    fun n w => ?_⟩
  rw [decide_eq_true_iff, h1, lift_of_eq_id, MonoidHom.id_apply, ← map.mk]
  exact map_eq_one_iff _ (map_injective Fin.val_injective)

section General

variable {α : Type*} [Primcodable α] {G : α → Type*} [∀ a, Group (G a)] {n : α → ℕ}
  {s : ∀ a, Fin (n a) → G a} {A : α → List (ℕ × Bool) → Bool}

/-- A solution decides whether two words represent the same element. -/
theorem eq_true_iff_eq (h : SolvesWordProblem s A) (a : α) (u v : List (Fin (n a) × Bool)) :
    A a ((u ++ invRev v).map fun p => (↑p.1, p.2)) = true ↔
      FreeGroup.lift (s a) (mk u) = FreeGroup.lift (s a) (mk v) := by
  rw [h.eq_true_iff, ← mul_mk, _root_.map_mul, ← inv_mk, _root_.map_inv,
    mul_inv_eq_one]

/-- A solution for a class of groups is one for each of its groups. -/
theorem single (h : SolvesWordProblem s A) (a : α) :
    SolvesWordProblem (fun _ : Unit => s a) fun _ => A a :=
  ⟨(h.computable.comp (.const a) .snd), fun _ => h.eq_true_iff a⟩

end General

open Classical in
/-- No algorithm solves the word problem for the class of all programs `c` when the generator is one
of the infinite cyclic group for a program that halts, and trivial for the other programs. -/
theorem not_solvesWordProblem_halting (A : Nat.Partrec.Code → List (ℕ × Bool) → Bool) :
    ¬ SolvesWordProblem (n := fun _ => 1) (fun (c : Nat.Partrec.Code) _ =>
      if (c.eval 0).Dom then Multiplicative.ofAdd (1 : ℤ) else 1) A := fun h => by
  refine ComputablePred.halting_problem 0 (ComputablePred.computable_iff.2
    ⟨fun c => !A c [(0, true)], Primrec.not.to_comp.comp (h.computable.comp .id (.const _)), ?_⟩)
  ext c
  have := h.eq_true_iff c [(0, true)]
  rw [show (mk [(0, true)] : FreeGroup (Fin 1)) = FreeGroup.of 0 from rfl, lift_apply_of] at this
  by_cases hc : (c.eval 0).Dom
  · rw [if_pos hc] at this
    simpa [hc] using this
  · rw [if_neg hc] at this
    simpa [hc] using this

end Published2.WordProblemTests
