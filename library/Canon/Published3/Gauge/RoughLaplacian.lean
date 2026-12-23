/-
The rough Laplacian of a function with matrix values, for a connection and a Riemannian metric.
-/
import Canon.Published3.Gauge.CovariantDerivative
import Canon.Riemannian.Christoffel
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The rough Laplacian

For a connection `d + A` on a subset `s` of a finite-dimensional space and a Riemannian metric `g`
there, written in coordinates, the second covariant derivative of a function with matrix values is
a bilinear function of two vectors.  Its trace by the metric is the rough Laplacian.

## Main definitions

* `Published3.Gauge.secondCovariantDerivative g A X x u v`: the second covariant derivative.
* `Published3.Gauge.roughLaplacian g A X x`: the rough Laplacian.
-/

noncomputable section

namespace Published3.Gauge

open _root_.Gauge Module

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- The **second covariant derivative** `D²X (u, v) = D_u D_v X - D_{∇_u v} X` at the point `x` of a
function `X` with values in the matrices, for the connection `d + A` and the Levi-Civita connection
`∇` of the metric `g`.

See more: standard notion (second covariant derivative of a section)
Convention: the metric is given in coordinates and the vectors are continued constantly, so that `∇_u v` is the Christoffel symbol `Γ(u, v)`; meant at points of an open set `s` where `X` has two derivatives. -/
def secondCovariantDerivative (g : E → E →L[ℝ] E →L[ℝ] ℝ) (A : DomainConnection G s) (X : E → 𝔸)
    (x u v : E) : 𝔸 :=
  covariantDerivative A (fun _ => u) (covariantDerivative A (fun _ => v) X) x -
    covariantDerivative A (fun y => Riemannian.christoffel g y u v) X x

/-- The **rough Laplacian**, or connection Laplacian, `tr_g D²X = ∑ₐ D²X (eₐ, eₐ)` at the point `x`
of a function `X` with values in the matrices, the sum over an orthonormal frame `e` of the metric
`g`: the trace `∑ g^{ij} D²X (bᵢ, bⱼ)` of the second covariant derivative, in any basis `b` of the
space.

Original citation: Chow, Lu, Ni, Hamilton's Ricci Flow.
See more: standard notion (rough Laplacian, the trace of the second covariant derivative, Viaclovsky, Math 865,
Topics in Riemannian Geometry (Fall 2016), Section 5.2, (5.16)–(5.17); Nicolaescu, Lectures on the
Geometry of Manifolds, Exercise 10.1.33)
Convention: where the metric is degenerate the value is 0; the Bochner Laplacian, the composite of the covariant derivative with its adjoint, is minus this operator. -/
def roughLaplacian [FiniteDimensional ℝ E] (g : E → E →L[ℝ] E →L[ℝ] ℝ) (A : DomainConnection G s)
    (X : E → 𝔸) (x : E) : 𝔸 :=
  let b := finBasis ℝ E
  ∑ i, ∑ j, (Matrix.of fun i j => g x (b i) (b j))⁻¹ i j •
    secondCovariantDerivative g A X x (b i) (b j)

end Published3.Gauge

end
