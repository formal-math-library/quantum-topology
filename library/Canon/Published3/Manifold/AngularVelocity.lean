/-
The angular velocity of a moving frame of three-space.
-/
import Canon.Published3.LieGroup.MaurerCartan
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The angular velocity of a moving frame

The Lie algebra `𝔰𝔬(3)` of the skew-symmetric endomorphisms `a` of `ℝ³` is identified with `ℝ³`:
the vector `φ a` of `a` is the one with `a v = φ a × v` for all `v`.  For a map `g` from a manifold
to the rotations of `ℝ³`, a moving orthonormal frame, the Maurer–Cartan form `g⁻¹ dg` has values in
`𝔰𝔬(3)`, and the vector of its value on a tangent vector is the angular velocity of the frame along
this vector, measured in the moving frame.

## Main definitions

* `Published3.axialVector`: the vector `φ a`.
* `Published3.angularVelocity J g x v`: the angular velocity of the moving frame `g`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3

/-- The **axial vector** `φ a` of an endomorphism `a` of `ℝ³`, the vector whose components are half
the differences of the opposite entries of the matrix of `a`.  For a skew-symmetric `a` it is the
vector with `a v = φ a × v` for all `v`, and `φ` is the isomorphism of the Lie algebra `𝔰𝔬(3)` with
`ℝ³` and its cross product.

See more: kirillov-jr-lie-groups-lie-algebras p.37
Convention: defined for every endomorphism, as the axial vector of its skew-symmetric part; the source has the skew-symmetric ones only. -/
def axialVector (a : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ)⁻¹ •
    !₂[a (EuclideanSpace.single 1 1) 2 - a (EuclideanSpace.single 2 1) 1,
      a (EuclideanSpace.single 2 1) 0 - a (EuclideanSpace.single 0 1) 2,
      a (EuclideanSpace.single 0 1) 1 - a (EuclideanSpace.single 1 1) 0]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- The **angular velocity** of a moving frame `g` along a tangent vector `v` of the manifold `M` at
`x`: the axial vector of the value on `v` of the Maurer–Cartan form `g⁻¹ dg`.  The moving frame is
a map of `M` to the rotations of `ℝ³`, whose frame at `x` consists of the images of the standard
basis by `g x`.

See more: standard textbooks
Convention: the components are those with respect to the moving frame; `g` may have any invertible endomorphisms of `ℝ³` as values, and then only the skew-symmetric part of `g⁻¹ dg` counts, and the vector is zero where `g` is not differentiable. -/
def angularVelocity
    (g : M → (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))ˣ) (x : M)
    (v : TangentSpace J x) : EuclideanSpace ℝ (Fin 3) :=
  axialVector (pullbackMaurerCartan J
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) g x ![v])

end Published3
