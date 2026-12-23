/-
The symplectic action of a path in a symplectic vector space.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The symplectic action of a path

In a symplectic vector space `(V, ω)` the one-form `½ ω(v, ·)` is a primitive of `ω` which vanishes
along every Lagrangian subspace.  Its integral over a path is the symplectic action of the path, the
functional on the paths between two Lagrangian subspaces whose gradient lines are the holomorphic
strips between them.

## Main definitions

* `Published2.SymplecticAction.linearAction ω γ`: the action of the path `γ` on `[0, 1]`.
-/

namespace Published2.SymplecticAction

/-- The *symplectic action* `½ ∫₀¹ ω(γ(s), γ'(s)) ds` of a path `γ : [0, 1] → V` in a symplectic
vector space `(V, ω)`: the integral along `γ` of the primitive `½ ω(v, ·)` of the symplectic form.
For a closed path, or a path between two Lagrangian subspaces, it is the signed area of a surface
that the path bounds, together with the two subspaces.

See more: standard textbooks
Convention: sources differ in the sign; here the unit circle in the plane with `dx ∧ dy` has action `π`, the enclosed area; any bilinear form and any function, of which the values on `[0, 1]` count: the velocity is zero where there is none, the action zero if the integrand is not integrable. -/
noncomputable def linearAction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : LinearMap.BilinForm ℝ V) (γ : ℝ → V) : ℝ :=
  2⁻¹ * ∫ s in (0 : ℝ)..1, ω (γ s) (deriv γ s)

end Published2.SymplecticAction
