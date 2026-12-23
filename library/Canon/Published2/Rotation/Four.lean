/-
The rotation group of four-space as the bundle of the orthonormal frames of the three-sphere.
-/
import Canon.Lemmas.Links2.Rotation.Four

/-!
# The rotations of four-space

The columns of a rotation of the space of quaternions are an orthonormal frame of `ℝ⁴`: a point `x`
of the 3-sphere and an orthonormal basis of the tangent space of the sphere at `x`. The translation
by `x` carries this tangent space to the imaginary quaternions, so the frame bundle of the sphere is
a product.

## Main definition

* `Published2.Rotation.fourHomeomorph`: the space `SO(4)` is the product of `S³` and `SO(3)`.
-/

open scoped Quaternion

noncomputable section

namespace Published2.Rotation

/-- The **splitting of the rotation group of four-space**: the homeomorphism of `S³ × SO(3)` with
`SO(4)`. A unit quaternion `x` and a rotation `g` of the imaginary quaternions go to the rotation of
the quaternions that first applies `g` to the imaginary part and then multiplies by `x` on the
right. The columns of its matrix, in the basis `1`, `i`, `j`, `k`, are `x` and the vectors `g(i) x`,
`g(j) x`, `g(k) x`, an oriented orthonormal basis of the tangent space of the 3-sphere at `x`.

See more: standard textbooks
Convention: the translation on the right; the one on the left gives another homeomorphism. It is not one of groups. -/
def fourHomeomorph :
    Metric.sphere (0 : ℍ[ℝ]) 1 × Matrix.specialOrthogonalGroup (Fin 3) ℝ ≃ₜ
      Matrix.specialOrthogonalGroup (Fin 4) ℝ where
  toFun y := ⟨mulRightMatrix y.1 * extend y.2,
    mul_mem (mulRightMatrix_mem (norm_eq_of_mem_sphere y.1)) (extend_mem_iff.2 y.2.2)⟩
  invFun A := (⟨firstColumn A, mem_sphere_zero_iff_norm.2 (norm_firstColumn A.2)⟩,
    ⟨(straighten A).submatrix Fin.succ Fin.succ, extend_mem_iff.1 ((extend_submatrix
      (straighten_mem A.2) (firstColumn_straighten A.2)).symm ▸ straighten_mem A.2)⟩)
  left_inv y := Prod.ext (Subtype.ext (firstColumn_mul_extend _ _)) (Subtype.ext (by
    change (straighten (mulRightMatrix y.1 * extend y.2)).submatrix Fin.succ Fin.succ = y.2
    rw [straighten_mul_extend (norm_eq_of_mem_sphere y.1), submatrix_extend]))
  right_inv A := Subtype.ext (by
    change mulRightMatrix (firstColumn A) * extend ((straighten A).submatrix Fin.succ Fin.succ) = A
    rw [extend_submatrix (straighten_mem A.2) (firstColumn_straighten A.2), mul_straighten A.2])
  continuous_toFun := by
    have := continuous_mulRightMatrix
    have := continuous_extend
    fun_prop
  continuous_invFun := by
    have := continuous_mulRightMatrix
    have := continuous_firstColumn
    unfold straighten
    fun_prop

end Published2.Rotation
