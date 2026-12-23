/-
The Levi form of a function on an almost complex manifold.
-/
import Canon.Geometry.Manifold.AlmostComplex
import Canon.Manifold.DifferentialForm
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The Levi form of a function

Let `J` be an almost complex structure on a smooth manifold `M`, given as a field of endomorphisms
of the tangent spaces, and `u` a real function on `M`.

## Main definitions

* `Published2.conjugateDifferential J u`: the one-form `dᶜu = -du ∘ J`.
* `Published2.leviForm J u`: the Levi form `v ↦ ddᶜu (v, J v)`, a function on the tangent vectors.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (u : M → ℝ)

/-- The one-form `dᶜu = -du ∘ J` of a function `u` on a manifold with an almost complex structure
`J`: its value on a tangent vector `v` is `-du (J v)`.

Original citation: Cieliebak, Eliashberg, From Stein to Weinstein and Back.
See more: standard notion (Diederich and Sukhov, Plurisubharmonic exhaustion functions and almost complex Stein
structures, arXiv:math/0603417, Section 3)
Convention: with this sign `ddᶜu` is `(u_xx + u_yy) dx ∧ dy` on the complex plane; some authors write `d^ℂu` for `du ∘ J`, and their form `-dd^ℂu` is `ddᶜu`. The formula is written for any field `J` of endomorphisms; the derivative of `u` is `0` where `u` is not differentiable. -/
def conjugateDifferential (x : M) : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℝ (0 : Fin 1)
    (-(mvfderiv 𝓘(ℝ, E) u x).comp (J x))

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The **Levi form** of a function `u` on a manifold with an almost complex structure `J`: the
function `v ↦ ddᶜu (v, J v)` on the tangent vectors, where `dᶜu = -du ∘ J`.  A function whose Levi
form is positive on the vectors other than `0` is called strictly plurisubharmonic, or `J`-convex.

Original citation: Cieliebak, Eliashberg, From Stein to Weinstein and Back.
See more: standard notion (Diederich, Sukhov, Plurisubharmonic exhaustion functions and almost complex Stein
structures, arXiv:math/0603417, Section 3)
Convention: the quadratic form of `ddᶜu (v, J w)`, without a factor; it is meant for functions that are twice continuously differentiable. -/
def leviForm (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  Manifold.extDeriv 𝓘(ℝ, E) (conjugateDifferential J u) x ![v, J x v]

end Published2
