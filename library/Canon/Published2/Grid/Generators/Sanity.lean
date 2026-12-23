/-
Tests for the generators of the Heegaard diagram of a grid diagram.
-/
import Canon.Published2.Grid.Generators

/-!
# Tests for the generators of the Heegaard diagram of a grid diagram

* An unordered tuple of points is the generator of the state `x` if its points lie on the vertical
  circles and on the horizontal circles that `x` matches with them.
* There are `n!` generators.
* The points of the two generators of grid number two.
-/

namespace Published2.ToroidalGrid.GeneratorsSanity

open FloerAnalysis HeegaardFloer

variable {n : ℕ} [NeZero n] (G : Grid.Diagram n)

/-- The generator of a state consists of the crossing points of the circles that the state
matches. -/
theorem mk_eq_stateGenerator (x : Grid.State n) {p : Fin n → AngleTorus}
    (h₁ : ∀ i, p i ∈ Set.range (vertical n i)) (h₂ : ∀ i, p i ∈ Set.range (horizontal n (x i))) :
    SymmetricProductSpace.mk p = (stateGenerator G x).1 := by
  refine congrArg SymmetricProductSpace.mk (funext fun i => ?_)
  obtain ⟨u, hu⟩ := h₁ i
  obtain ⟨v, hv⟩ := h₂ i
  exact Prod.ext (congrArg Prod.fst hu).symm (congrArg Prod.snd hv).symm

/-- The number of generators is the number of permutations. -/
theorem card_generator : Nat.card (torusDiagram G).Generator = n.factorial := by
  rw [← Nat.card_congr (stateGenerator G), Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]

/-- Example. With grid number two the state that matches the circles in their order has the points
`(1, 1)` and `(-1, -1)`, and the other state has the points `(1, -1)` and `(-1, 1)`. -/
theorem stateGenerator_two (G : Grid.Diagram 2) :
    (stateGenerator G (Equiv.refl _)).1 =
        SymmetricProductSpace.mk ![AngleTorus.mk 1 1, AngleTorus.mk (-1) (-1)] ∧
      (stateGenerator G (Equiv.swap 0 1)).1 =
        SymmetricProductSpace.mk ![AngleTorus.mk 1 (-1), AngleTorus.mk (-1) 1] := by
  have h₀ : Circle.exp (2 * Real.pi * ((0 : Fin 2) : ℕ) / (2 : ℕ)) = 1 := by simp
  have h₁ : Circle.exp (2 * Real.pi * ((1 : Fin 2) : ℕ) / (2 : ℕ)) = -1 :=
    Circle.ext (by simp [Circle.coe_exp])
  constructor <;> refine (mk_eq_stateGenerator G _ (fun i => ?_) fun i => ?_).symm <;> fin_cases i
  · exact ⟨1, congrArg (AngleTorus.mk · 1) h₀⟩
  · exact ⟨-1, congrArg (AngleTorus.mk · (-1)) h₁⟩
  · exact ⟨1, congrArg (AngleTorus.mk 1) h₀⟩
  · exact ⟨-1, congrArg (AngleTorus.mk (-1)) h₁⟩
  · exact ⟨-1, congrArg (AngleTorus.mk · (-1)) h₀⟩
  · exact ⟨1, congrArg (AngleTorus.mk · 1) h₁⟩
  · exact ⟨1, congrArg (AngleTorus.mk 1) h₁⟩
  · exact ⟨-1, congrArg (AngleTorus.mk (-1)) h₀⟩

end Published2.ToroidalGrid.GeneratorsSanity
