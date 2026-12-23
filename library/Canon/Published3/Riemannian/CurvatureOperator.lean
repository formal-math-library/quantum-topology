/-
Curvature operators: the four-tensors that act as symmetric forms on bivectors.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Curvature operators

The components `T ![i, j, k, l]` of the curvature tensor of a Riemannian manifold in a basis of a
tangent space are antisymmetric in `i`, `j`, antisymmetric in `k`, `l`, and unchanged when the two
pairs are exchanged. A four-tensor with these symmetries is a symmetric bilinear form on bivectors,
and the curvature tensor read in this way is the curvature operator.

## Main definitions

* `Published3.Riemannian.IsCurvatureOperator T`: the four-tensor `T` is a symmetric bilinear form on
  bivectors, as a curvature operator is.
* `Published3.Riemannian.curvatureQuadraticForm T φ`: the quadratic form of `T` at the
  antisymmetric matrix `φ`.
* `Published3.Riemannian.IsNonnegCurvatureOperator T`, `IsPosCurvatureOperator T`: the curvature
  operator `T` is non-negative, or positive.
* `Published3.Riemannian.kulkarniNomizu h k`: the Kulkarni–Nomizu product of two bilinear forms.
-/

namespace Published3.Riemannian

variable {ι R : Type*}

/-- The four-tensor `T`, given by its components `T ![i, j, k, l]` in a basis of a vector space, is
a **symmetric bilinear form on bivectors**, as the curvature operator of a Riemannian manifold is:
it changes its sign when the first two indices are exchanged, and it is unchanged when the first
pair of indices is exchanged with the second pair. It then changes its sign also when the last two
indices are exchanged. The forms that also satisfy the first Bianchi identity are the algebraic
curvature tensors.

See more: standard notion (symmetric bilinear form on bivectors; curvature operators in Morgan and Tian, Ricci
Flow and the Poincaré Conjecture, arXiv:math/0607607, Claim 1.5; Definition 1.7 (after Hamilton,
1986); Viaclovsky, Topics in Riemannian Geometry)
Convention: the symmetric forms on all bivectors are meant, with no Bianchi identity, as these are the tensors on which the reaction equation of the Ricci flow is studied. -/
structure IsCurvatureOperator [Neg R] (T : (Fin 4 → ι) → R) : Prop where
  /-- The tensor is antisymmetric in the first two indices. -/
  antisymm : ∀ i j k l : ι, T ![j, i, k, l] = -T ![i, j, k, l]
  /-- The tensor is symmetric under the exchange of the two pairs of indices. -/
  pair_symm : ∀ i j k l : ι, T ![k, l, i, j] = T ![i, j, k, l]

/-- The **quadratic form of a curvature operator** `T` on bivectors: its value at the bivector with
the antisymmetric matrix `φ` of components is `∑ T_{ijkl} φ_{ij} φ_{lk}`, the four indices running
over the whole basis.

Original citation: Hamilton, Four-manifolds with positive curvature operator.
See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607,
Definition 1.7 (after Hamilton, 1986))
Convention: all pairs of indices are summed, each bivector `e_i ∧ e_j` counting twice; the last two indices are taken in the order `φ_{lk}`, which makes the form positive on the unit sphere for the curvature tensor `R_{ijkl} = g(R(e_i, e_j) e_k, e_l)`, where `R(u, v) = ∇_u ∇_v - ∇_v ∇_u` on constant fields. -/
def curvatureQuadraticForm [Fintype ι] [CommRing R] (T : (Fin 4 → ι) → R) (φ : Matrix ι ι R) : R :=
  ∑ i, ∑ j, ∑ k, ∑ l, T ![i, j, k, l] * φ i j * φ l k

/-- The real four-tensor `T` is a **non-negative curvature operator**: it has the symmetries of a
curvature operator, and its quadratic form takes no negative value on bivectors, that is, on
antisymmetric matrices.

Original citation: Hamilton, Four-manifolds with positive curvature operator.
See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607,
Definition 1.7 (after Hamilton, 1986)) -/
structure IsNonnegCurvatureOperator [Fintype ι] (T : (Fin 4 → ι) → ℝ) : Prop
    extends IsCurvatureOperator T where
  /-- The quadratic form is non-negative on antisymmetric matrices. -/
  nonneg : ∀ φ : Matrix ι ι ℝ, φ.transpose = -φ → 0 ≤ curvatureQuadraticForm T φ

/-- The real four-tensor `T` is a **positive curvature operator**: it has the symmetries of a
curvature operator, and its quadratic form is positive on every non-zero bivector, that is, on every
non-zero antisymmetric matrix.

Original citation: Hamilton, Four-manifolds with positive curvature operator.
See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607,
Definition 1.7 (after Hamilton, 1986)) -/
structure IsPosCurvatureOperator [Fintype ι] (T : (Fin 4 → ι) → ℝ) : Prop
    extends IsCurvatureOperator T where
  /-- The quadratic form is positive on non-zero antisymmetric matrices. -/
  pos : ∀ φ : Matrix ι ι ℝ, φ.transpose = -φ → φ ≠ 0 → 0 < curvatureQuadraticForm T φ

/-- The **Kulkarni–Nomizu product** of two symmetric bilinear forms with the matrices `h` and `k`:
the four-tensor with the components
`h_{il} k_{jm} + h_{jm} k_{il} - h_{im} k_{jl} - h_{jl} k_{im}` at `![i, j, m, l]`.

Original citation: Lee, Introduction to Riemannian Manifolds.
See more: standard notion (Viaclovsky, Topics in Riemannian Geometry)
Convention: the sign is the one for which half the product of a metric with itself is the curvature tensor `R_{ijml} = g(R(e_i, e_j) e_m, e_l)` of constant curvature one; authors with the opposite sign of the curvature tensor take the opposite product. -/
def kulkarniNomizu [CommRing R] (h k : Matrix ι ι R) (I : Fin 4 → ι) : R :=
  h (I 0) (I 3) * k (I 1) (I 2) + h (I 1) (I 2) * k (I 0) (I 3) -
    h (I 0) (I 2) * k (I 1) (I 3) - h (I 1) (I 3) * k (I 0) (I 2)

end Published3.Riemannian
