import Canon.Published2.LocalCoefficients.Chain
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.DFinsupp.Encodable

/-!
# Tests for the module of singular chains with local coefficients

On a point a chain is an element of the fibre.  On an infinite discrete space there are only
countably many chains, since a chain is a finite sum.
-/

namespace Published2.LocalCoefficients.ChainModuleTests

/-- Value. A point has one singular simplex in each dimension, and so as many chains as there are
elements in the fibre. -/
theorem card_unit (n : ℕ) :
    Nat.card (Chain (constant Unit (ModuleCat.of (ZMod 2) (ZMod 2))) n) = 2 := by
  have : Unique C(stdSimplex ℝ (Fin (n + 1)), Unit) :=
    { default := .const _ (), uniq := fun _ => ContinuousMap.ext fun _ => rfl }
  have e : (Π₀ _ : C(stdSimplex ℝ (Fin (n + 1)), Unit), ZMod 2) ≃ ZMod 2 :=
    DFinsupp.equivFunOnFintype.trans (Equiv.funUnique _ _)
  exact (Nat.card_congr e).trans (Nat.card_zmod 2)

/-- Example. The natural numbers, as a discrete space, have countably many chains with two elements
in each fibre: the singular simplices are constant, and a chain is a finite sum of them. -/
theorem countable_nat :
    ∀ n, Countable (Chain (constant ℕ (ModuleCat.of (ZMod 2) (ZMod 2))) n) := by
  intro n
  have hc (σ : C(stdSimplex ℝ (Fin (n + 1)), ℕ)) (p : stdSimplex ℝ (Fin (n + 1))) :
      σ p = σ (stdSimplex.vertex 0) := PreconnectedSpace.constant inferInstance σ.continuous
  have : Countable C(stdSimplex ℝ (Fin (n + 1)), ℕ) :=
    Function.Injective.countable (f := fun σ : C(stdSimplex ℝ (Fin (n + 1)), ℕ) =>
      σ (stdSimplex.vertex 0)) fun σ τ h => ContinuousMap.ext fun p =>
        (hc σ p).trans (h.trans (hc τ p).symm)
  exact inferInstanceAs (Countable (Π₀ _ : C(stdSimplex ℝ (Fin (n + 1)), ℕ), ZMod 2))

end Published2.LocalCoefficients.ChainModuleTests
