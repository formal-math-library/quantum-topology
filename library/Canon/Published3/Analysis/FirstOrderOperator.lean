/-
First-order differential operators, their formal adjoints and operators with a pole at the boundary.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# First-order differential operators

On an open set of a real vector space `E`, with directions `v i` such as the coordinate vectors of
`ℝⁿ`, a first-order operator sends a function `u` with values in `V` to the function
`∑ A i (∂_{v i} u) + B u` with values in `F`, for coefficients `A i` and `B` with values in the
linear maps from `V` to `F`.

## Main definitions

* `Published3.firstOrderOperator v A B`: this operator.
* `Published3.edgeOperator y v A B`: the operator `∑ A i ∂_{v i} + y⁻¹ B`, with a regular
  singularity at `y = 0`.
* `Published3.formalAdjoint v A B`: the formal adjoint, `w ↦ B* w - ∑ ∂_{v i} (A i* w)`.
-/

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
  {V F : Type*}

section

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The first-order differential operator** with the coefficients `A i` along the directions `v i`
and the term `B` of order zero: it sends a function `u` to `∑ A i (∂_{v i} u) + B u`.

See more: standard textbooks
Convention: given by its coefficients, of which no regularity is asked; values are meant where `u` is differentiable. -/
def firstOrderOperator (v : ι → E) (A : ι → E → V →L[ℝ] F) (B : E → V →L[ℝ] F) (u : E → V)
    (x : E) : F :=
  ∑ i, A i x (fderiv ℝ u x (v i)) + B x (u x)

/-- **A first-order operator with a regular singularity at the boundary** `y = 0` of the region
`y > 0`: the operator `L = ∑ A i ∂_{v i} + y⁻¹ B`, for which `y L = ∑ A i (y ∂_{v i}) + B` is
uniformly degenerate, each derivative in it coming with a factor `y`.

See more: mazzeo-witten-nahm-pole-boundary p.37
See more: mazzeo-witten-nahm-pole-boundary p.38
Convention: of first order; the coefficients are meant to extend to `y = 0`, which is no part of the formula, and ellipticity is not asked; values are meant where `y > 0`. -/
def edgeOperator (y : E → ℝ) (v : ι → E) (A : ι → E → V →L[ℝ] F) (B : E → V →L[ℝ] F) (u : E → V)
    (x : E) : F :=
  firstOrderOperator v A (fun z => (y z)⁻¹ • B z) u x

end

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **The formal adjoint** of the first-order operator `L = ∑ A i ∂_{v i} + B`, between functions
with values in two inner product spaces: it sends `w` to `B* w - ∑ ∂_{v i} (A i* w)`, with the
adjoints of the coefficients at each point, so that `∫ ⟪L u, w⟫ = ∫ ⟪u, L* w⟫` for `u` with compact
support.  For `L = ∂_y + B` in which `B` is formally self-adjoint and contains derivatives in the
other directions only, this is `-∂_y + B`.

See more: mazzeo-witten-nahm-pole-boundary p.30
See more: standard textbooks
Convention: for a translation invariant measure; the values lie in real inner product spaces, and a Hermitian space is one for the real part of its product; derivatives that do not exist count as zero. -/
def formalAdjoint (v : ι → E) (A : ι → E → V →L[ℝ] F) (B : E → V →L[ℝ] F) (w : E → F) (x : E) : V :=
  (B x).adjoint (w x) - ∑ i, fderiv ℝ (fun z => (A i z).adjoint (w z)) x (v i)

end Published3

end
