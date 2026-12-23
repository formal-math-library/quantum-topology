/-
The flat model connection with a singularity along a submanifold of codimension two.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Topology.Instances.Matrix

/-!
# The model of a singular connection

A complex function `f` on a manifold has off its zeros an angle `θ = arg f`, which is defined up to
multiples of `2π`.  The form `dθ` is single valued and closed.  So the diagonal matrix form
`i diag(β) dθ` is a flat connection off the zeros, and its holonomy around them is given by the
numbers `β`.

## Main definition

* `Published2.SingularModel.connectionForm I f β`: this matrix-valued one-form.
-/

namespace Published2.SingularModel

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [DecidableEq ι]

/-- The **model connection with a singularity** along the zeros of a complex function `f` on the
manifold `M`, with the holonomy parameters `β`: the matrix-valued one-form `i diag(β) dθ` for the
angle `θ = arg f`.  Its value on a tangent vector `v` at `x` is the diagonal matrix with the entries
`i βₖ dθ(v)`, where `dθ(v)` is the imaginary part of `df(v) / f(x)`.

See more: standard textbooks
See more: kronheimer-mrowka-unknot-detector p.5
Convention: in the source `M` is `ℝ⁴`, the zeros of `f` are a plane, `θ` is the angle around it, and `β = (α, -α)` with `0 < α < 1/2`; only the points where `f` is differentiable and not zero matter. -/
noncomputable def connectionForm (f : M → ℂ) (β : ι → ℝ) (x : M) :
    TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix ι ι ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (Matrix ι ι ℂ) (0 : Fin 1)
    ((Complex.imCLM ∘L ((f x)⁻¹ • mvfderiv I f x)).smulRight
      (Matrix.diagonal fun k => β k * Complex.I))

end Published2.SingularModel
