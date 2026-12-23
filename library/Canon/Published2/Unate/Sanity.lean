/-
Tests for unate functions.
-/
import Canon.Published2.Unate
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Tests for unate functions

* Truth functions of two and of three variables that are unate, and some that are not.
* A truth function is unate exactly when it becomes monotone once some of its variables are negated.
* Monotone functions are unate.
-/

namespace Published2.Unate.Sanity

/-- Example. The conjunction of three variables is unate. -/
theorem isUnate_and : IsUnate fun x : Fin 3 → Bool => x 0 && x 1 && x 2 := by
  unfold IsUnate; decide

/-- Example. An implication is unate: it is antitone in the first variable and monotone in the
second. -/
theorem isUnate_imp : IsUnate fun x : Fin 2 → Bool => !x 0 || x 1 := by
  unfold IsUnate; decide

/-- Example. The majority of three variables is unate. -/
theorem isUnate_majority :
    IsUnate fun x : Fin 3 → Bool => x 0 && x 1 || x 1 && x 2 || x 2 && x 0 := by
  unfold IsUnate; decide

/-- Non-example. The exclusive disjunction is not unate. -/
theorem not_isUnate_xor : ¬ IsUnate fun x : Fin 2 → Bool => xor (x 0) (x 1) := by
  unfold IsUnate; decide

/-- Non-example. The function that has the value of the second or of the third variable, as the
first variable says, is monotone in two variables and not unate. -/
theorem not_isUnate_choice : ¬ IsUnate fun x : Fin 3 → Bool => if x 0 then x 1 else x 2 := by
  unfold IsUnate; decide

/-- Non-example. Eight unit cubes meet at a lattice point, and three variables say on which side of
the point a cube lies. The function that is true for two opposite cubes only is not unate, and
neither is the one that is true for two cubes that have just an edge in common. -/
theorem not_isUnate_opposite :
    (¬ IsUnate fun x : Fin 3 → Bool => x 0 && x 1 && x 2 || !x 0 && !x 1 && !x 2) ∧
      ¬ IsUnate fun x : Fin 3 → Bool => x 0 && x 1 && x 2 || !x 0 && !x 1 && x 2 := by
  unfold IsUnate; decide

/-- Property. A monotone function is unate. -/
theorem isUnate_of_monotone {ι α β : Type*} [Preorder α] [Preorder β] {f : (ι → α) → β}
    (hf : Monotone f) : IsUnate f := fun i => .inl fun x y h hi => hf fun j => by
  by_cases hj : j = i
  · exact hj ▸ hi
  · exact (h j hj).le

/-- Characterization. A truth function of finitely many variables is unate exactly when it becomes
monotone once some of the variables are negated. -/
theorem isUnate_iff_exists_monotone {ι β : Type*} [Finite ι] [Preorder β] {f : (ι → Bool) → β} :
    IsUnate f ↔ ∃ s : ι → Bool, Monotone fun x : ι → Bool => f fun i => xor (s i) (x i) := by
  classical
  have hneg : ∀ u v : Bool, u ≤ v → xor true v ≤ xor true u := by decide
  constructor
  · intro h
    have := Fintype.ofFinite ι
    have h' : ∀ i, ∃ b : Bool, ∀ x y : ι → Bool, (∀ j, j ≠ i → x j = y j) →
        xor b (x i) ≤ xor b (y i) → f x ≤ f y := fun i => by
      rcases h i with h | h
      · exact ⟨false, fun x y hxy hi => h x y hxy (by simpa using hi)⟩
      · refine ⟨true, fun x y hxy hi => h y x (fun j hj => (hxy j hj).symm) ?_⟩
        simpa using hneg _ _ hi
    choose s hs using h'
    refine ⟨s, fun x y hxy => ?_⟩
    have key : ∀ t : Finset ι, f (fun i => xor (s i) (x i)) ≤
        f fun i => xor (s i) (if i ∈ t then y i else x i) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        refine ih.trans (hs a _ _ (fun j hj => by simp [hj]) ?_)
        simpa [ha] using hxy a
    simpa using key Finset.univ
  · rintro ⟨s, hs⟩ i
    have h : ∀ x, f x = f fun i => xor (s i) (xor (s i) (x i)) := fun x => by
      simp
    cases hi : s i
    · refine .inl fun x y hxy hxi => ?_
      rw [h x, h y]
      refine hs fun j => ?_
      by_cases hj : j = i
      · subst hj
        simpa [hi] using hxi
      · exact (congrArg _ (hxy j hj)).le
    · refine .inr fun x y hxy hxi => ?_
      rw [h x, h y]
      refine hs fun j => ?_
      by_cases hj : j = i
      · subst hj
        rw [hi]
        exact hneg _ _ hxi
      · exact (congrArg _ (hxy j hj)).ge

end Published2.Unate.Sanity
