/-
The anomaly of a modular category is not zero.
-/
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.TensorCat.GaussSum
import Canon.TensorCat.GaussSum

/-!
# The anomaly of a modular category

A square root `r` of the dimension of a modular category over `ℂ` is not zero, and neither is the
quotient `r / τ⁻` by which the weight acts.

## Main results

* `BordismPresentation.ModularFunctor.root_ne_zero`.
* `BordismPresentation.ModularFunctor.anomaly_ne_zero`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ}

/-- A square root of the dimension of a modular category is not zero. -/
theorem root_ne_zero (h : IsModular ℂ θ) (hr : r ^ 2 = premodularDim ℂ θ) : r ≠ 0 := fun h0 =>
  h.premodularDim_ne_zero ℂ (by rw [← hr, h0, zero_pow two_ne_zero])

/-- The anomaly `r / τ⁻` of a modular category is not zero. -/
theorem anomaly_ne_zero (h : IsModular ℂ θ) (hr : r ^ 2 = premodularDim ℂ θ) :
    r / gaussSum ℂ θ (-1) ≠ 0 :=
  div_ne_zero (root_ne_zero h hr) fun h0 =>
    h.premodularDim_ne_zero ℂ (by rw [← h.gaussSum_mul_gaussSum ℂ, h0, mul_zero])

end BordismPresentation.ModularFunctor
