import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Siegel transformations

An isotropic vector `n` of a quadratic space and a vector `b` orthogonal to it determine a unipotent
isometry of the space that fixes `n`. For Minkowski space these are the parabolic isometries of
hyperbolic space that translate the horospheres at the ray of `n`.

## Main definitions

* `Published3.siegelTransformation B n b`: the Siegel transformation of `n` and `b`, for a symmetric
  bilinear form `B`.
-/

namespace Published3

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The **Siegel transformation**, or Eichler transformation, of a quadratic space with symmetric
bilinear form `⟨·, ·⟩`, for an isotropic vector `n` and a vector `b` orthogonal to `n`: the linear
map `z ↦ z + ⟨z, n⟩ b - (⟨z, b⟩ + ⟨z, n⟩ ⟨b, b⟩ / 2) n`. It is an isometry that fixes `n`.

Original citation: Eichler, Quadratische Formen und orthogonale Gruppen.
See more: Gritsenko–Hulek–Sankaran, Abelianisation of orthogonal groups and the fundamental group of
modular varieties, arXiv:0810.1614, Section 3.1, equation (4) ; standard.
Convention: the field has characteristic different from two; the formula is written down for every bilinear form and every two vectors. -/
def siegelTransformation (B : LinearMap.BilinForm K V) (n b : V) : V →ₗ[K] V where
  toFun z := z + B z n • b - (B z b + B z n * B b b / 2) • n
  map_add' y z := by
    simp only [map_add, LinearMap.add_apply]
    module
  map_smul' c z := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    module

end Published3
