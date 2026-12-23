/-
The projector on a point of projective space.
-/
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Projective space as a space of projectors

A line in `𝕜ⁿ`, for the real or the complex numbers `𝕜`, is determined by the matrix of the
orthogonal projection onto it.

## Main definitions

* `Published2.ProjectiveSpace.projector`: the matrix `v v* / |v|²` of the line of a vector `v`.
-/

open scoped LinearAlgebra.Projectivization

namespace Published2.ProjectiveSpace

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- The **embedding of real or complex projective space in the Hermitian matrices**: the line of a
vector `v` goes to the matrix `v v* / |v|²` of the orthogonal projection onto it.

Original citation: Tai, Minimum imbeddings of compact symmetric spaces of rank one.
See more: standard notion (Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Grassmann manifolds
(after Tai, 1968)) -/
noncomputable def projector (p : ℙ 𝕜 (ι → 𝕜)) : Matrix ι ι 𝕜 :=
  p.lift (fun v => (star v.1 ⬝ᵥ v.1)⁻¹ • Matrix.vecMulVec v.1 (star v.1)) (by
    rintro ⟨_, hv⟩ ⟨w, hw⟩ c rfl
    have hc : c ≠ 0 := fun h => hv (by simp [h])
    have hc' : star c ≠ 0 := star_ne_zero.2 hc
    ext i j
    simp only [star_smul, smul_dotProduct, dotProduct_smul, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply]
    field_simp)

end Published2.ProjectiveSpace
