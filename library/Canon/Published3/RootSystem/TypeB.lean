/-
The root lattice and the weights of type B in orthonormal coordinates.
-/
import Canon.Lemmas.Links3.RootSystem.TypeB
import Mathlib.LinearAlgebra.Pi

/-!
# Type `B` in orthonormal coordinates

The root system of type `B_n` consists of the vectors `± e_i` and `± e_i ± e_j`, `i ≠ j`, for the
standard basis `e_0, …, e_(n-1)`.  Its simple roots are `α_i = e_i - e_(i+1)` for `i < n - 1` and
`α_(n-1) = e_(n-1)`.

* `Published3.TypeB.rootLatticeEquiv n`: the coordinates of an element of the root lattice.
* `Published3.TypeB.fundamentalWeight n i`: the fundamental weights.
* `Published3.TypeB.weightCoordinates n`: the coordinates of a weight.
-/

namespace Published3.TypeB

/-- The isomorphism of the **root lattice of type `B_n`** with `ℤⁿ`: it sends the element
`∑ x_i α_i` of the root lattice, given by its coefficients `x` on the simple roots, to its
coordinates in the orthonormal basis `e_0, …, e_(n-1)`.  In the other direction the coordinates `y`
belong to the element with the coefficients `y_0 + ⋯ + y_i`.

See more: kirillov-jr-lie-groups-lie-algebras p.125 -/
def rootLatticeEquiv (n : ℕ) : (Fin n → ℤ) ≃+ (Fin n → ℤ) where
  toFun x l := ∑ i : Fin n, x i * ClassicalSeries.B.simpleRoot n i l
  invFun y i := ∑ l ∈ Finset.Iic i, y l
  left_inv x := funext (sum_Iic_sum_mul_simpleRoot x)
  right_inv y := funext (sum_sum_mul_simpleRoot y)
  map_add' x y := funext fun l => by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The **fundamental weights** of type `B_n` in the orthonormal basis: `(1, …, 1, 0, …, 0)`, with
`i + 1` entries `1`, for `i < n - 1`, and `½ (1, …, 1)` for the last index.

See more: naidu-rowell-finiteness-property p.6
Convention: indices are counted from zero. -/
def fundamentalWeight (n : ℕ) (i l : Fin n) : ℚ :=
  if (i : ℕ) + 1 = n then 1 / 2 else if l ≤ i then 1 else 0

/-- The coordinates in the orthonormal basis of the weight `∑ x_i λ_i` of type `B_n`, given by its
coefficients `x` on the fundamental weights `λ_i`.

See more: naidu-rowell-finiteness-property p.6 -/
def weightCoordinates (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℚ) where
  toFun x l := ∑ i, x i * fundamentalWeight n i l
  map_zero' := funext fun l => by simp
  map_add' x y := funext fun l => by
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

end Published3.TypeB
