/-
Eichler transformations of a module with an alternating form.
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Eichler transformations

An isometry of a module with an alternating form `ω` that fixes a vector `a` acts on the vectors
orthogonal to `a` modulo `a`. The isometries for which this action is trivial are given by a
formula, and are called Eichler transformations.

## Main definition

* `Published3.eichlerTransformation ω a r k`: the linear map given by the formula.
-/

namespace Published3

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The **Eichler transformation** `v ↦ v + ω(a, v) (k a + r) + ω(r, v) a` of a module with an
alternating form `ω`, for a vector `a`, a vector `r` orthogonal to `a` and a scalar `k`.

See more: standard notion (Eichler transformations of symplectic modules)
Convention: `k` is a parameter of its own, so that the transvections `v ↦ v + k ω(a, v) a` are the Eichler transformations with `r = 0`; the formula is written down for every bilinear form and every `r`. -/
def eichlerTransformation (ω : LinearMap.BilinForm R M) (a r : M) (k : R) : M →ₗ[R] M :=
  LinearMap.id + (ω a).smulRight (k • a + r) + (ω r).smulRight a

end Published3
