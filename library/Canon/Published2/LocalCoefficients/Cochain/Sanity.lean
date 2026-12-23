import Canon.Published2.LocalCoefficients.Cochain
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the module of singular cochains with local coefficients

On a point a cochain is an element of the fibre.  On an infinite discrete space a cochain may be
nonzero on infinitely many simplices.
-/

namespace Published2.LocalCoefficients.CochainModuleTests

/-- Value. A point has one singular simplex in each dimension, and so as many cochains as there are
elements in the fibre. -/
theorem card_unit (n : ℕ) :
    Nat.card (Cochain (constant Unit (ModuleCat.of (ZMod 2) (ZMod 2))) n) = 2 := by
  have : Unique C(stdSimplex ℝ (Fin (n + 1)), Unit) :=
    { default := .const _ (), uniq := fun _ => ContinuousMap.ext fun _ => rfl }
  exact (Nat.card_congr (Equiv.funUnique C(stdSimplex ℝ (Fin (n + 1)), Unit) (ZMod 2))).trans
    (Nat.card_zmod 2)

/-- Example. The natural numbers, as a discrete space, have uncountably many cochains: the values on
the constant simplices are arbitrary. -/
theorem uncountable_nat :
    ∀ n, Uncountable (Cochain (constant ℕ (ModuleCat.of (ZMod 2) (ZMod 2))) n) := by
  classical
  refine fun n => ⟨fun ⟨e, he⟩ => Function.cantor_injective (fun S : Set ℕ =>
    e fun σ => if σ (stdSimplex.vertex 0) ∈ S then (1 : ZMod 2) else 0) fun S T h => ?_⟩
  ext k
  have h2 : (if k ∈ S then 1 else 0 : ZMod 2) = if k ∈ T then 1 else 0 :=
    congrFun (he h) (.const _ k)
  by_cases hS : k ∈ S <;> by_cases hT : k ∈ T <;> simp [hS, hT] at h2 ⊢

end Published2.LocalCoefficients.CochainModuleTests
