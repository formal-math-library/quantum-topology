/-
Linear complex structures that tame a linear symplectic form or are compatible with it.
-/
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Data.Real.Basic

/-!
# Tame and compatible linear complex structures

Let `V` be a real vector space with a linear symplectic form `ω`, and let `J` be a linear map of
`V` with `J² = -1`, a linear complex structure.  It is tame when `ω` is positive on every complex
line, with its orientation, and compatible when moreover `J` preserves `ω`.  Then `ω(v, J w)` is an
inner product on `V`.  The almost complex structures of symplectic geometry have one of these two
properties on each tangent space.

## Main definitions

* `Published2.LinearSymplectic.IsTamed ω J`: the complex structure `J` is tamed by `ω`.
* `Published2.LinearSymplectic.IsCompatible ω J`: the complex structure `J` is compatible with `ω`.
* `Published2.LinearSymplectic.associatedForm ω J`: the bilinear form `ω(v, J w)`.
-/

noncomputable section

namespace Published2.LinearSymplectic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The linear complex structure `J` on the real vector space `V` is *tamed by* the linear
symplectic form `ω`: the bilinear form `ω` is alternating and nondegenerate, `J (J v) = -v` for
every `v`, and `ω(v, J v) > 0` for every `v ≠ 0`.

Original citation: McDuff, Salamon, Introduction to Symplectic Topology.
See more: Wendl, Lectures on Holomorphic Curves in Symplectic and Contact Geometry, arXiv:1011.1690,
Section 2.2; Cannas da Silva, Symplectic Geometry, arXiv:math/0505366
Convention: the vector space may have infinite dimension. -/
structure IsTamed (ω : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) : Prop where
  /-- The form is alternating. -/
  isAlt : ω.IsAlt
  /-- The form is nondegenerate. -/
  nondegenerate : ω.Nondegenerate
  /-- The square of the complex structure is `-1`. -/
  apply_apply : ∀ v, J (J v) = -v
  /-- The form is positive on the complex lines. -/
  pos : ∀ v, v ≠ 0 → 0 < ω v (J v)

/-- The linear complex structure `J` on the real vector space `V` is *compatible with* the linear
symplectic form `ω`: it is tamed by `ω`, so that `ω(v, J v) > 0` for every `v ≠ 0`, and it preserves
the form, `ω(J v, J w) = ω(v, w)` for all `v` and `w`.

Original citation: McDuff, Salamon, Introduction to Symplectic Topology.
See more: Wendl, Lectures on Holomorphic Curves in Symplectic and Contact Geometry, arXiv:1011.1690,
Section 2.2; Cannas da Silva, Symplectic Geometry, arXiv:math/0505366
Convention: the vector space may have infinite dimension. -/
structure IsCompatible (ω : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) : Prop extends
    IsTamed ω J where
  /-- The complex structure preserves the form. -/
  map_map : ∀ v w, ω (J v) (J w) = ω v w

/-- The bilinear form `g_J(v, w) = ω(v, J w)` *associated with* the linear symplectic form `ω` and
the linear complex structure `J`.  It is an inner product when `J` is compatible with `ω`.

Original citation: McDuff, Salamon, Introduction to Symplectic Topology.
See more: Wendl, Lectures on Holomorphic Curves in Symplectic and Contact Geometry, arXiv:1011.1690,
Section 2.2; Cannas da Silva, Symplectic Geometry, arXiv:math/0505366
Convention: the formula is used for every bilinear form and every linear map; for a structure that is only tame the form is positive, but it need not be symmetric. -/
def associatedForm (ω : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) : LinearMap.BilinForm ℝ V :=
  ω.compRight J

end Published2.LinearSymplectic
