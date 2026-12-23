/-
The covariant derivative of a function with matrix values along a vector field, its iterates along
the vectors of a frame, and the components of the curvature in coordinates.
-/
import Canon.Gauge.DomainConnection

/-!
# Covariant derivatives along a frame

Let `d + A` be a connection on the trivial bundle over a subset `s` of a normed space `E`, for a
group `G` of matrices (`Gauge.DomainConnection`).  A function on `s` with values in the matrices is
a section of the adjoint bundle, and the connection differentiates it along vector fields by
`X ↦ ∂ᵥ X + [A(v), X]`.  When the vector fields are those of a frame, the derivatives of higher
order are obtained by differentiating along several of them in turn.

## Main definitions

* `Published3.Gauge.covariantDerivative A v X`: the derivative `∂ᵥ X + [A(v), X]`.
* `Published3.Gauge.iteratedCovariantDerivative A e l X`: the derivative of `X` along the vectors
  of the frame `e` with the indices in the list `l`.
* `Published3.Gauge.coordinateCurvature A μ ν`: the component
  `∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]` of the curvature.
-/

noncomputable section

namespace Published3.Gauge

open _root_.Gauge

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- The **covariant derivative** `D_v X = ∂ᵥ X + [A(v), X]` along the vector field `v` of a
function `X` with values in the adjoint representation, that is, in the algebra `𝔸` of matrices,
for the connection `d + A` on `s`.  Along the vector `e a` of a frame `e` it is
`covariantDerivative A (e a) X`.

See more: mazzeo-witten-nahm-pole-boundary p.3
Convention: meant at points of `s` at which `X` is differentiable within `s`; `[A, X]` is the commutator `A X - X A`; a field with values in the Lie algebra of `G` is a case. -/
def covariantDerivative (A : DomainConnection G s) (v : E → E) (X : E → 𝔸) (x : E) : 𝔸 :=
  fderivWithin ℝ X s x (v x) + ⁅A.form x (v x), X x⁆

/-- The **iterated covariant derivative** `D_{a₁} D_{a₂} ⋯ D_{aₖ} X` of a function `X` with values
in the matrices, along the vectors of the frame `e` with the indices `a₁, …, aₖ` in the list; the
last index acts first.

See more: standard textbooks
Convention: the derivatives of `X` as a function are iterated; the vectors of the frame are not differentiated covariantly, so no connection on the tangent bundle enters. -/
def iteratedCovariantDerivative {ι : Type*} (A : DomainConnection G s) (e : ι → E → E)
    (l : List ι) (X : E → 𝔸) : E → 𝔸 :=
  l.foldr (fun a Y => covariantDerivative A (e a) Y) X

end Derivative

/-- The component `F_{μν} = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]` of the **curvature in coordinates** of
the connection `d + A` on a subset `s` of the coordinate space: the value of its curvature on the
coordinate vectors with the indices `μ` and `ν`.

See more: mazzeo-witten-nahm-pole-boundary p.3
Convention: the coordinates are indexed by any finite set; meant at points of `s`; the bracket is the commutator of matrices and carries no factor. -/
def coordinateCurvature {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Set (ι → ℝ)}
    (A : DomainConnection G s) (μ ν : ι) (x : ι → ℝ) : 𝔸 :=
  A.curvature x (Pi.single μ 1) (Pi.single ν 1)

end Published3.Gauge

end
