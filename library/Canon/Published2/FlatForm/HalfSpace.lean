/-
Forms on hyperbolic 3-space with values in a representation of `SL(2, ℂ)`: the pointwise norm and
the square integrable forms.
-/
import Canon.Lemmas.Links2.FlatForm.HalfSpaceChart
import Canon.Published2.FlatForm.Equivariant
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# The norm of forms with values in a flat bundle over a hyperbolic 3-manifold

Let `ρ` be a representation of `SL(2, ℂ)` on a normed space `V` whose norm is invariant under
`SU(2)`, for example the adjoint representation on `sl(2, ℂ)`.  The trivial bundle with fibre `V`
over hyperbolic 3-space has exactly one metric that is invariant under `SL(2, ℂ)` and is the given
norm at the point `(0, 1)`: the norm of `v` at the point `g (0, 1)` is that of `ρ(g)⁻¹ v`.  Together
with the hyperbolic metric it gives a pointwise norm of the differential forms with values in `V`,
and so an `L²` norm of the forms on a hyperbolic 3-manifold with values in the flat bundle of `ρ`.

## Main definitions

* `Published2.FlatForm.normSq ρ η x`: the squared norm of the form `η` at the point `x`.
* `Published2.FlatForm.IsSquareIntegrable ρ Γ η`: the form `η` is equivariant under the group `Γ` of
  matrices and square integrable over the quotient.

## See more

* Matsushima and Murakami, Annals of Mathematics 78 (1963), on forms with values in vector bundles
  over symmetric spaces.
-/

open Hyperbolic MeasureTheory
open scoped Manifold MatrixGroups

noncomputable section

namespace Published2.FlatForm

attribute [local instance] halfSpaceChart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ρ : SL(2, ℂ) →* V →L[ℝ] V) {k : ℕ}

/-- The matrix with rows `√t, z / √t` and `0, 1 / √t` for the point `(z, t)`.  It carries the point
`(0, 1)` to `(z, t)`. -/
private def toPoint (x : UpperHalfSpace) : SL(2, ℂ) :=
  ⟨!![(√x.t : ℂ), x.z / √x.t; 0, (√x.t : ℂ)⁻¹], by
    simp [Matrix.det_fin_two, (Real.sqrt_pos.2 x.t_pos).ne']⟩

/-- The squared norm at the point `x` of a differential form `η` on hyperbolic 3-space with values
in the representation `ρ` of `SL(2, ℂ)`, for the metric of **Matsushima and Murakami**: the form is
pulled back to the point `(0, 1)` by a matrix `g` that carries this point to `x`, its values are
moved by `ρ(g)⁻¹`, and the squared norms of the values on the `k`-tuples of vectors of an
orthonormal basis are added and divided by `k!`.

See more: standard textbooks
Convention: hyperbolic 3-space has the coordinates `(z, t)` of the upper half-space; `g` acts by `(w, s) ↦ (t w + z, t s)`, and any other `g` gives the same value if `V` is a Euclidean space on which `SU(2)` acts by isometries. -/
def normSq (η : (x : UpperHalfSpace) → TangentSpace 𝓘(ℝ, ℂ × ℝ) x [⋀^Fin k]→L[ℝ] V)
    (x : UpperHalfSpace) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∑ f : Fin k → Fin 3, ‖ρ (toPoint x)⁻¹
    (η x fun i => (x.t • ![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)] (f i) : ℂ × ℝ))‖ ^ 2

/-- The differential form `η` on hyperbolic 3-space is a **square integrable form** on the quotient
by the group `Γ` of matrices, with values in the flat bundle of the representation `ρ`: it is
equivariant under `Γ`, measurable, and its squared norm has a finite integral over a fundamental
domain of `Γ`, for the hyperbolic volume `dx dy dt / t³`.

See more: standard textbooks
Convention: `Γ` is discrete and does not contain the matrix `-1`, which acts trivially; then any fundamental domain gives the same answer, if `SU(2)` acts by isometries of a Euclidean space `V`. -/
def IsSquareIntegrable (Γ : Subgroup SL(2, ℂ))
    (η : (x : UpperHalfSpace) → TangentSpace 𝓘(ℝ, ℂ × ℝ) x [⋀^Fin k]→L[ℝ] V) : Prop :=
  IsEquivariant 𝓘(ℝ, ℂ × ℝ) (ρ.comp Γ.subtype) η ∧
    AEStronglyMeasurable (β := (ℂ × ℝ) [⋀^Fin k]→L[ℝ] V) η UpperHalfSpace.hyperbolicVolume ∧
    ∃ F : Set UpperHalfSpace, IsFundamentalDomain Γ F UpperHalfSpace.hyperbolicVolume ∧
      ∫⁻ x in F, ENNReal.ofReal (normSq ρ η x) ∂UpperHalfSpace.hyperbolicVolume < ⊤

end Published2.FlatForm

end
