import Canon.Published.Polynomial.HasseDerivative
import Mathlib.Data.ENNReal.Inv
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The index of a polynomial along a product of hyperplanes

In the theorems of Roth and Schmidt on Diophantine approximation one constructs a polynomial `P`
in several blocks of variables `x_h = (x_{h j})_j` that vanishes to high order along a product of
hyperplanes `L_h(x_h) = 0`, one for each block. The order is measured by the index, in which a
derivative in the block `h` counts with the weight `1 / d_h`, where `d_h` is the degree of `P` in
this block.

## Main definitions

* `Published.Heights.weightedOrder d I`: the weighted order `∑ h, |I_h| / d_h` of a multi-index.
* `Published.Heights.index d L P`: the index of the polynomial `P`.
-/

noncomputable section

namespace Published.Heights

open MvPolynomial Published.Polynomial

open scoped ENNReal NNReal

variable {ι n K : Type*} [Fintype ι] [Fintype n] [Field K]

/-- The **weighted order** `∑ h, |I_h| / d_h` of a multi-index `I = (I_h)_h` in several blocks of
variables, where `|I_h|` is the sum of the entries of `I` in the block `h`. -/
def weightedOrder (d : ι → ℝ≥0) (I : ι × n →₀ ℕ) : ℝ≥0∞ :=
  ∑ h, (∑ j, I (h, j) : ℕ) / (d h : ℝ≥0∞)

/-- The product of the hyperplanes `L_h(x_h) = 0`: the points `x = (x_h)_h` whose blocks `x_h`
all lie on the hyperplane with their index. -/
def hyperplaneProduct (L : ι → Module.Dual K (n → K)) : Set (ι × n → K) :=
  {x | ∀ h, L h (fun j => x (h, j)) = 0}

/-- The **index** of a polynomial `P` along the product `V` of the hyperplanes `L_h(x_h) = 0`: the
least weighted order of a derivative of `P` that does not vanish identically on `V`. It is at least
`θ` exactly when all derivatives of weighted order less than `θ` vanish on `V`. The derivatives are
Hasse derivatives; in characteristic zero they are non-zero multiples of the partial derivatives.

Convention: the index of the zero polynomial is `∞`. The theory is for positive `d_h`, non-zero linear forms `L_h` and an infinite field, but the definition makes sense without these conditions.

See more: standard textbooks -/
def index (d : ι → ℝ≥0) (L : ι → Module.Dual K (n → K)) (P : MvPolynomial (ι × n) K) : ℝ≥0∞ :=
  ⨅ (I : ι × n →₀ ℕ) (_ : ∃ x ∈ hyperplaneProduct L, eval x (mvHasseDeriv I P) ≠ 0),
    weightedOrder d I

end Published.Heights
