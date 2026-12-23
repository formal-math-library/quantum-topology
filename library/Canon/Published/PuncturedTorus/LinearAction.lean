/-
The action of integral matrices of determinant one on the once-punctured torus.
-/
import Canon.Surface.PuncturedTorus
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Torus.Automorphism

/-!
# The linear action on the once-punctured torus

The linear map of the plane given by a matrix `γ` of `SL(2, ℤ)` preserves the lattice `ℤ²`, so it
descends to the torus `ℝ² / ℤ²`. On the torus `Circle × Circle` it is given by monomials in the two
coordinates. It fixes the neutral element `(1, 1)`, the image of the lattice, and so restricts to
the once-punctured torus. This makes `SL(2, ℤ)` the mapping class group of the once-punctured
torus.

## Main definition

* `Published.PuncturedTorus.linearDiffeomorph γ`: the diffeomorphism of the once-punctured torus
  given by `γ`.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups

namespace Published.PuncturedTorus

open Surface

/-- A matrix of determinant one does not send a point of the torus other than `(1, 1)` to the
point `(1, 1)`. -/
theorem monomial_ne_one (γ : SL(2, ℤ)) {x : Circle × Circle} (hx : x ≠ 1) :
    (x.1 ^ γ 0 0 * x.2 ^ γ 0 1, x.1 ^ γ 1 0 * x.2 ^ γ 1 1) ≠ (1 : Circle × Circle) := by
  have h : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by rw [← Matrix.det_fin_two, γ.det_coe]
  intro h1
  refine hx ?_
  rw [← Torus.linMap_inverse_left h x]
  change Torus.linMap _ _ _ _ (_, _) = _
  rw [h1]
  simp [Torus.linMap]

/-- The map of the once-punctured torus to itself given by a matrix `γ` of integers of determinant
one, in the coordinates `(z, w)`: it sends `(z, w)` to `(z ^ a * w ^ b, z ^ c * w ^ d)`, where
`(a, b)` and `(c, d)` are the rows of `γ`. -/
def linearMap (γ : SL(2, ℤ)) (x : puncturedTorus) : puncturedTorus :=
  ⟨(x.1.1 ^ γ 0 0 * x.1.2 ^ γ 0 1, x.1.1 ^ γ 1 0 * x.1.2 ^ γ 1 1), monomial_ne_one γ x.2⟩

/-- The product of two matrices gives the composite of their maps. -/
theorem linearMap_mul (γ δ : SL(2, ℤ)) (x : puncturedTorus) :
    linearMap (γ * δ) x = linearMap γ (linearMap δ x) := by
  refine Subtype.ext ?_
  have h := Torus.linMap_comp (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (δ 0 0) (δ 0 1) (δ 1 0) (δ 1 1) x.1
  simp only [Torus.linMap] at h
  simp only [linearMap, h, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- The identity matrix gives the identity map. -/
theorem linearMap_one (x : puncturedTorus) : linearMap 1 x = x :=
  Subtype.ext (by simp [linearMap])

/-- The map given by a matrix is smooth. -/
theorem contMDiff_linearMap (γ : SL(2, ℤ)) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (linearMap γ) :=
  Manifold.contMDiff_opens_iff.2
    ((Torus.contMDiff_linMap (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)).comp contMDiff_subtype_val)

/-- The diffeomorphism of the once-punctured torus given by a matrix `γ` of `SL(2, ℤ)`. The linear
map of the plane with the matrix `γ` preserves the lattice of integral points, so it induces a
diffeomorphism of the torus which fixes the image of the lattice, the point removed. In the
coordinates `(z, w)` of the torus `Circle × Circle` it is `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)`,
where `(a, b)` and `(c, d)` are the rows of `γ`, and its inverse is given by `γ⁻¹`.

See more: Farb-Margalit, A primer on mapping class groups, Section 2.2.4
Convention: matrices act on columns of angles, and the puncture is the neutral element of the torus. -/
def linearDiffeomorph (γ : SL(2, ℤ)) :
    puncturedTorus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ puncturedTorus where
  toFun := linearMap γ
  invFun := linearMap γ⁻¹
  left_inv x := by rw [← linearMap_mul, inv_mul_cancel, linearMap_one]
  right_inv x := by rw [← linearMap_mul, mul_inv_cancel, linearMap_one]
  contMDiff_toFun := contMDiff_linearMap γ
  contMDiff_invFun := contMDiff_linearMap γ⁻¹

end Published.PuncturedTorus
