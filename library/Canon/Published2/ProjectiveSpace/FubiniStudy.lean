import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The Fubini–Study form

The Fubini–Study form is the Hermitian metric of a complex projective space that is invariant under
all unitary maps.

## Main definition

* `Published2.fubiniStudy v ξ η`: the Fubini–Study form in homogeneous coordinates.
-/

open scoped InnerProductSpace

namespace Published2

/-- The *Fubini–Study form* on the projective space of the complex inner product space `V`, in
homogeneous coordinates.  The vector `v ≠ 0` stands for the line that it spans, and `ξ` and `η`
stand for the tangent vectors in whose directions `v` moves with these velocities.  The value is the
inner product of the parts of `ξ` and `η` normal to `v`, divided by the square of the norm of `v`.
In an affine chart the vectors are `v = (1, z)` and `ξ = (0, u)`, `η = (0, w)`.

Original citation: Fubini, Sulle metriche definite da una forma Hermitiana.
See more: standard notion (Cannas da Silva, Symplectic Geometry, arXiv:math/0505366; Schnell, Complex Manifolds
(after Fubini, 1904); E. Study, Kürzeste Wege im komplexen Gebiet)
Convention: antilinear in `ξ` and linear in `η`; the metric is not rescaled, so a projective line is a sphere of radius one half; for `v = 0`, which stands for no point, the value is `0`. -/
noncomputable def fubiniStudy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v ξ η : V) : ℂ :=
  ⟪(ℂ ∙ v)ᗮ.starProjection ξ, (ℂ ∙ v)ᗮ.starProjection η⟫_ℂ / ‖v‖ ^ 2

end Published2
