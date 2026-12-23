/-
The polynomial ring over the integers, graded with every variable in degree two.
-/
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The graded polynomial ring `P_a`

For a natural number `a`, the ring `P_a = ℤ[x₁, …, x_a]` of polynomials over the integers in `a`
variables is a graded ring in which every variable has degree `2`: a monomial
`x₁^{m₁} ⋯ x_a^{m_a}` has degree `2 (m₁ + ⋯ + m_a)`. The variables are indexed by `Fin a`, so
`x₁, …, x_a` are `MvPolynomial.X 0, …, MvPolynomial.X (a - 1)`.

## Main definitions

* `NilHecke.polynomialComponent a d`: the polynomials of degree `d` in `P_a`.
* `NilHecke.gradedPolynomialRing a`: the graded ring `P_a`.
-/

namespace NilHecke

/-- The homogeneous components of the polynomial ring `ℤ[x₁, …, x_a]` when every variable has
degree `2`: the component of degree `d` consists of the polynomials all of whose monomials
`x₁^{m₁} ⋯ x_a^{m_a}` have `2 (m₁ + ⋯ + m_a) = d`. -/
def polynomialComponent (a : ℕ) : ℕ → Submodule ℤ (MvPolynomial (Fin a) ℤ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℤ fun _ : Fin a => 2

/-- The **graded polynomial ring** `P_a`: the polynomial ring `ℤ[x₁, …, x_a]` over the integers
in `a` variables as a graded ring, every variable `x_i` having degree `2`. The ring is the direct
sum of its homogeneous components `NilHecke.polynomialComponent a d`, the unit has degree `0`
and the degree of a product of homogeneous polynomials is the sum of their degrees.

See more: lauda-categorification-quantum-sl2 p.15
See more: lauda-categorification-quantum-sl2 p.15 -/
noncomputable instance gradedPolynomialRing (a : ℕ) : GradedRing (polynomialComponent a) :=
  MvPolynomial.weightedGradedAlgebra ℤ _

end NilHecke
