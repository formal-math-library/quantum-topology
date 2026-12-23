import Canon.Published3.LinearAlgebra.SiegelTransformation
import Canon.Published3.Hyperbolic.HyperboloidModel
import Canon.Hyperbolic.Cusp
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Tests for `Published3.siegelTransformation`

* Value: the transformation of the first two basis vectors of `ℚ³`, for the form `2 x₀ x₂ + x₁²`.
* Properties: for an isotropic vector and a vector orthogonal to it the transformation preserves the
  form and fixes the isotropic vector; the transformations of one isotropic vector multiply as their
  vectors add.
* Example: in Minkowski space the transformations of the null vector `(1, 0, 0, 1)` are the
  horizontal translations of the upper half-space.
-/

namespace Published3

namespace SiegelTransformationSanity

open HyperboloidModel

section General

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
  {n b c : V}

/-- The value of the transformation. -/
private theorem apply_eq (z : V) :
    siegelTransformation B n b z = z + B z n • b - (B z b + B z n * B b b / 2) • n := rfl

/-- Property. The isotropic vector is fixed. -/
theorem siegelTransformation_self (hn : B n n = 0) (hb : B n b = 0) :
    siegelTransformation B n b n = n := by
  simp [apply_eq, hn, hb]

/-- Property. The transformation is an isometry. -/
theorem apply_siegelTransformation (h2 : (2 : K) ≠ 0) (hB : B.IsSymm) (hn : B n n = 0)
    (hb : B n b = 0) (y z : V) :
    B (siegelTransformation B n b y) (siegelTransformation B n b z) = B y z := by
  have hb' : B b n = 0 := by rw [← hB.eq, hb]
  simp only [apply_eq, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hn, hb, hb', hB.eq n z, hB.eq b z]
  field_simp
  ring

/-- Property. The transformations of one isotropic vector multiply as their vectors add. -/
theorem siegelTransformation_comp (h2 : (2 : K) ≠ 0) (hB : B.IsSymm) (hn : B n n = 0)
    (hb : B n b = 0) (hc : B n c = 0) :
    siegelTransformation B n b ∘ₗ siegelTransformation B n c =
      siegelTransformation B n (b + c) := by
  have hb' : B b n = 0 := by rw [← hB.eq, hb]
  have hc' : B c n = 0 := by rw [← hB.eq, hc]
  ext z
  have h3 : B (siegelTransformation B n c z) n = B z n := by simp [apply_eq, hc', hn]
  have h4 : B (siegelTransformation B n c z) b = B z b + B z n * B c b := by simp [apply_eq, hb]
  have h5 : B z (b + c) + B z n * B (b + c) (b + c) / 2 =
      B z b + B z n * B c b + B z n * B b b / 2 + (B z c + B z n * B c c / 2) := by
    simp only [map_add, LinearMap.add_apply, hB.eq c b]
    field_simp
    ring
  rw [LinearMap.comp_apply, apply_eq (siegelTransformation B n c z), h3, h4, apply_eq, apply_eq,
    h5]
  module

end General

/-- Value. The transformation of the first two basis vectors of `ℚ³`, for the form
`2 x₀ x₂ + x₁²`. -/
theorem siegelTransformation_fin_three (x y z : ℚ) :
    siegelTransformation (Matrix.toBilin' !![0, 0, 1; 0, 1, 0; 1, 0, 0]) ![1, 0, 0] ![0, 1, 0]
      ![x, y, z] = ![x - y - z / 2, y + z, z] := by
  ext i
  fin_cases i <;> simp [apply_eq, Matrix.toBilin'_apply, Fin.sum_univ_three]
  ring

/-- Example. In Minkowski space the transformations of the null vector `(1, 0, 0, 1)` are the
horizontal translations of the upper half-space. -/
theorem siegelTransformation_ofHalfSpace (w : ℂ) (p : Hyperbolic.UpperHalfSpace) :
    siegelTransformation (Matrix.toBilin' (Matrix.diagonal ![-1, 1, 1, 1])) ![1, 0, 0, 1]
      ![0, -w.re, -w.im, 0] (ofHalfSpace p).1 = (ofHalfSpace (p.shift w)).1 := by
  have ht : p.t ≠ 0 := p.t_pos.ne'
  ext i
  fin_cases i <;>
    simp [apply_eq, Matrix.toBilin'_apply, Fin.sum_univ_four, Matrix.diagonal, ofHalfSpace,
      Hyperbolic.UpperHalfSpace.shift, Complex.normSq_apply] <;>
    field_simp <;> ring

end SiegelTransformationSanity

end Published3
