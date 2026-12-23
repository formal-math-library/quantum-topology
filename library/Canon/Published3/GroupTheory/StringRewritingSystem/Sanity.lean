/-
Tests for string rewriting systems.
-/
import Canon.Published3.GroupTheory.StringRewritingSystem
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Logic.Relation

namespace Published3

namespace StringRewritingSanity

open StringRewritingSystem

variable {α : Type*}

/-! ### The reduction relation and the monoid of a system -/

/-- Reductions may be done inside a longer word. -/
theorem step_append {R : StringRewritingSystem α} {u v : List α} (h : R.Step u v)
    (x y : List α) : R.Step (x ++ u ++ y) (x ++ v ++ y) := by
  obtain ⟨s, hs, a, b, rfl, rfl⟩ := h
  exact ⟨s, hs, x ++ a, b ++ y, by simp, by simp⟩

theorem step_of_mem {R : StringRewritingSystem α} {s : List α × List α} (h : s ∈ R) :
    R.Step s.1 s.2 := ⟨s, h, [], [], by simp, by simp⟩

theorem eqvGen_append {R : StringRewritingSystem α} {u v : List α}
    (h : Relation.EqvGen R.Step u v) (x y : List α) :
    Relation.EqvGen R.Step (x ++ u ++ y) (x ++ v ++ y) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (step_append h x y)
  | refl => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans _ _ _ h'

/-- The congruence of words that a string rewriting system generates. -/
def thue (R : StringRewritingSystem α) : Con (FreeMonoid α) where
  r u v := Relation.EqvGen R.Step u.toList v.toList
  iseqv := ⟨fun _ => .refl _, .symm _ _, .trans _ _ _⟩
  mul' {u v x y} h h' := by
    have h₁ := eqvGen_append h [] x.toList
    have h₂ := eqvGen_append h' v.toList []
    simp only [List.nil_append, List.append_nil] at h₁ h₂
    exact h₁.trans _ _ _ h₂

/-- Two words are joined by a sequence of reductions and inverse reductions exactly when they
represent one element of the monoid presented by the rules. -/
theorem thue_eq_conGen (R : StringRewritingSystem α) :
    thue R = conGen fun u v => (u.toList, v.toList) ∈ R := by
  refine le_antisymm (fun u v h => ?_) (Con.conGen_le.2 fun u v h => .rel _ _ (step_of_mem h))
  change Relation.EqvGen R.Step u v at h
  induction h with
  | rel u v h =>
    obtain ⟨s, hs, x, y, rfl, rfl⟩ := h
    exact (conGen _).mul ((conGen _).mul ((conGen _).refl (FreeMonoid.ofList x))
      (ConGen.Rel.of (FreeMonoid.ofList s.1) (FreeMonoid.ofList s.2) hs)) ((conGen _).refl _)
  | refl u => exact (conGen _).refl u
  | symm u v _ h => exact (conGen _).symm h
  | trans u v w _ _ h h' => exact (conGen _).trans h h'

/-- The system that sorts words in three letters. -/
def sorting : StringRewritingSystem (Fin 3) :=
  [([1, 0], [0, 1]), ([2, 0], [0, 2]), ([2, 1], [1, 2])]

/-- A rule may be used inside a word. -/
theorem step_middle : Step [([1, 0], [0, 1])] [1, 0, 2] ([0, 1, 2] : List ℕ) :=
  ⟨_, List.mem_singleton_self _, [], [2], rfl, rfl⟩

/-- A rule may make a word longer. -/
theorem exists_step_longer : ∃ R : StringRewritingSystem ℕ, R.Step [0] [1, 2] :=
  ⟨[([0], [1, 2])], step_of_mem (List.mem_singleton_self _)⟩

theorem step_sorting : sorting.Step [2, 1, 0] [2, 0, 1] :=
  ⟨([1, 0], [0, 1]), by decide, [2], [], rfl, rfl⟩

/-- A word in increasing order cannot be reduced. -/
theorem not_step_sorting (v : List (Fin 3)) : ¬ sorting.Step [0, 0, 1, 2] v := by
  rintro ⟨s, hs, x, y, h, -⟩
  exact (show ∀ s ∈ sorting, ¬ s.1 <:+: [0, 0, 1, 2] by decide) s hs ⟨x, y, h.symm⟩

end StringRewritingSanity

end Published3
