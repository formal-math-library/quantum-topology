/-
The Maurer–Cartan forms along a map to a Lie group, and the three-form `Tr (g⁻¹ dg)³`.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# The Maurer–Cartan forms along a map

A map `g` from a manifold `M` to a Lie group pulls the left Maurer–Cartan form back to the
one-form `g⁻¹ dg` and the right one to `dg g⁻¹`, both with values in the Lie algebra.

For a map of a three-manifold to the invertible elements of an algebra with a trace, the trace of
the cube of `g⁻¹ dg` is a form of top degree.  Its integral over a closed manifold, divided by
`24π²`, is the winding number of the map.

## Main definitions

* `Published3.pullbackMaurerCartan J I g`: the one-form `g⁻¹ dg`.
* `Published3.pullbackRightMaurerCartan J I g`: the one-form `dg g⁻¹`.
* `Published3.traceCubeForm J tr g`: the three-form `Tr (g⁻¹ dg)³`.
-/

open scoped Manifold ContDiff

universe u

noncomputable section

namespace Published3

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

section Left

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The one-form `g⁻¹ dg` of a map `g` from the manifold `M` to the Lie group `G`: the pull-back
by `g` of the left Maurer–Cartan form of `G`.  On a tangent vector `v` of `M` at `x` it is the
derivative of `g` along `v`, carried to the identity by the left translation by `(g x)⁻¹`: an
element of the Lie algebra of `G`.

See more: standard textbooks
Convention: the Lie algebra is the tangent space at the identity, which Mathlib identifies with the model space `E`; `g` may be any map, and the form is zero at the points where `g` is not differentiable. -/
def pullbackMaurerCartan (g : M → G) : (x : M) → TangentSpace J x [⋀^Fin 1]→L[ℝ] E :=
  Manifold.pullback J I g (LieGroup.leftMaurerCartan I)

end Left

section Right

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The one-form `dg g⁻¹` of a map `g` from the manifold `M` to the Lie group `G`: the pull-back
by `g` of the right Maurer–Cartan form of `G`.  On a tangent vector `v` of `M` at `x` it is the
derivative of `g` along `v`, carried to the identity by the right translation by `(g x)⁻¹`.

See more: amm-lie-group-valued p.4
Convention: the Lie algebra is the tangent space at the identity, which Mathlib identifies with the model space `E`; `g` may be any map, where the source has a smooth one, and the form is zero at the points where `g` is not differentiable. -/
def pullbackRightMaurerCartan (g : M → G) : (x : M) → TangentSpace J x [⋀^Fin 1]→L[ℝ] E :=
  Manifold.pullback J I g (LieGroup.rightMaurerCartan I)

end Right

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The three-form `Tr (g⁻¹ dg)³ = Tr (g⁻¹ dg ∧ g⁻¹ dg ∧ g⁻¹ dg)` of a map `g` from the manifold
`M` to the group of invertible elements of an algebra `R` with a trace `tr`, for instance to a
group of matrices.  On tangent vectors `u₁, u₂, u₃` with values `a₁, a₂, a₃` of `g⁻¹ dg` it is the
sum of `tr (aᵢ aⱼ aₖ)` over the even orders `i, j, k` minus that over the odd ones.

See more: standard textbooks
Convention: the trace may be any continuous linear map to a normed space, and the form is zero at the points where `g` is not differentiable. -/
def traceCubeForm (tr : R →L[ℝ] F) (g : M → Rˣ) (x : M) : TangentSpace J x [⋀^Fin 3]→L[ℝ] F :=
  tr.compContinuousAlternatingMap
    (Manifold.wedgeOne J (ContinuousLinearMap.mul ℝ R) (pullbackMaurerCartan J 𝓘(ℝ, R) g)
      (Manifold.wedgeOne J (ContinuousLinearMap.mul ℝ R) (pullbackMaurerCartan J 𝓘(ℝ, R) g)
        (pullbackMaurerCartan J 𝓘(ℝ, R) g)) x)

end Published3
