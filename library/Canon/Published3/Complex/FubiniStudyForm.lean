/-
The Fubini–Study form of a vector valued function on a complex manifold.
-/
import Canon.Published3.Complex.LeviForm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Fubini–Study form

A nowhere vanishing holomorphic function `v` with values in a Hermitian vector space `V` sends a
complex manifold to the projective space of `V`.  The pull-back of the Fubini–Study form is the
two-form `(i / 2π) ∂ ∂̄ log ‖v‖²`.

## Main definitions

* `Published3.fubiniStudyForm E v`: the two-form `(i / 2π) ∂ ∂̄ log ‖v‖²`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {V : Type*} [NormedAddCommGroup V]

/-- **The Fubini–Study form** `(i / 2π) ∂ ∂̄ log ‖v‖²` of a function `v` without zeros on a complex
manifold modelled on `E`, with values in a Hermitian vector space `V`, of which only the norm is
used.  For a holomorphic function it depends only on the lines `[v x]`, and is the pull-back of the
Fubini–Study form of the projective space of `V` along the map `x ↦ [v x]`.

Original citation: Griffiths, Harris, Principles of Algebraic Geometry.
See more: standard notion (Schnell, Complex Manifolds (lecture notes, Fall 2024), (9.8); Cannas da Silva,
Symplectic Geometry, arXiv:math/0505366)
Convention: the factor is `1 / 4 π`, as `dd^c = 2 i ∂ ∂̄`; a projective line has the area one. The form is meant for smooth functions without zeros; elsewhere derivatives that do not exist count as `0`. -/
def fubiniStudyForm (v : X → V) : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ := fun x =>
  (4 * Real.pi)⁻¹ • ddc E (fun y => Real.log (‖v y‖ ^ 2)) x

end Published3

end
