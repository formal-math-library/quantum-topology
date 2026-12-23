/-
The two-form `dd^c φ` and the Levi form of a function on a complex manifold.
-/
import Canon.Published3.Complex.ConjugateDifferential

/-!
# The Levi form

The second derivatives `∂²φ / ∂z_j ∂z̄_k` of a function on a complex manifold form the two-form
`dd^c φ = 2 i ∂ ∂̄ φ`, which is `-4` times the imaginary part of a Hermitian form, the Levi form.
The function is strictly plurisubharmonic where the Levi form is positive definite.

## Main definitions

* `Published3.ddc E φ`: the two-form `dd^c φ`.
* `Published3.leviForm E φ x`: the Levi form of `φ` at the point `x`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- **The two-form `dd^c φ`** of a function `φ` on a complex manifold modelled on `E`: the exterior
derivative of the one-form `d^c φ`.  It vanishes when `φ` is pluriharmonic.

See more: standard notion (Viaclovsky, Math 245B, Topics in Differential Geometry (lecture notes, 2020), §3.2,
(3.24) and (3.34))
Convention: `dd^c = 2 i ∂ ∂̄`, so that it is `4 dx ∧ dy` for `φ = |z|²` on the plane; other authors divide by `4 π`. Where `d^c φ` is not differentiable it is the default `0`. -/
def ddc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (φ : X → V) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] V :=
  Manifold.extDeriv 𝓘(ℝ, E) (dc fun x =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin 0) (φ x))

/-- **The Levi form**, or complex Hessian, of a function `φ` at a point `x` of a complex manifold
modelled on `E`: in coordinates it is `L(u, v) = ∑ ∂²φ / ∂z_j ∂z̄_k u_j v̄_k`, a Hermitian form on
the tangent space.  It is determined by the two-form `dd^c φ`, as `4 Re L(u, v) = dd^c φ (u, i v)`
and `4 Im L(u, v) = -dd^c φ (u, v)`.

See more: standard notion (Lebl, Tasty Bits of Several Complex Variables, §2.3)
Convention: complex linear in the first argument; `∂ / ∂z = (∂ / ∂x - i ∂ / ∂y) / 2`, so that it is `u v̄` for `φ = |z|²` on the plane; meant for twice continuously differentiable functions. -/
def leviForm (φ : X → ℝ) (x : X) (u v : E) : ℂ :=
  (ddc E φ x ![u, Complex.I • v] - Complex.I * ddc E φ x ![u, v]) / 4

end Published3

end
