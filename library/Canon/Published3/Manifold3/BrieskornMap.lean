/-
The equations of a Brieskorn link.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The equations of a Brieskorn link

The link of the singularity of `z₀^p₀ + ⋯ + zₙ^pₙ = 0` at the origin of `ℂⁿ⁺¹` is the common zero
set of a real and a complex function.

## Main definitions

* `Published3.brieskornMap p`: the map with these two components.
-/

namespace Published3

/-- The **equations of the Brieskorn link** with the exponents `pᵢ`: the map from `ℂⁿ⁺¹` to `ℝ × ℂ`
that sends `z` to the pair of `‖z‖² - 1` and `∑ᵢ zᵢ^pᵢ`.  Its zeros are the points of the unit
sphere on the hypersurface `∑ᵢ zᵢ^pᵢ = 0`.  For positive exponents the pair `(0, 0)` is a regular
value.

See more: standard textbooks -/
noncomputable def brieskornMap {ι : Type*} [Fintype ι] (p : ι → ℕ) (z : EuclideanSpace ℂ ι) :
    ℝ × ℂ :=
  (‖z‖ ^ 2 - 1, ∑ i, z i ^ p i)

end Published3
