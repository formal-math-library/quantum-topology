/-
The map of Costantino and Lê from the reduced stated skein algebra of a triangulated surface to
a tensor power of the quantum torus of the ideal triangle.
-/
import Canon.Skein.Splitting
import Canon.Skein.ReducedStated
import Canon.Skein.TriangleQuantumTorus
import Canon.Skein.VerticalArc

/-!
# The map `Θ` of a triangulated surface

Cutting a surface along the interior edges of an ideal triangulation and dividing out the bad
arcs sends the stated skein algebra to a tensor product of reduced stated skein algebras of
ideal triangles.  Each of these is the quantum torus on three generators, one for every corner.
The composite factors through the reduced stated skein algebra of the surface; the factor is the
map `Θ` of Costantino and Lê.

In an ideal triangle with the sides `0, 1, 2` following each other counterclockwise, the corner
opposite to the side `i` is the one between the side `i + 1`, which arrives at it, and the side
`i + 2`, which leaves it; its generator is `Skein.TriangleQuantumTorus.gen q i`, so that
`α`, `β`, `γ` are opposite to the sides `0`, `1`, `2`.

## Main definitions

* `Skein.IsTriangleTorusMap.cornerValue r i μ ν`: the value of the arc around the corner
  opposite to the side `i` with the states `μ`, `ν`.
* `Skein.IsTriangleTorusMap.IsTriangleIso τ ι`: the isomorphism `ι` of the reduced stated skein
  algebra of the triangle with the quantum torus has these values.
* `Skein.IsTriangleTorusMap o' Δ τ Θ`: `Θ` is the map of Costantino and Lê for the triangulation
  `Δ`, the faces being read on the triangle `τ`.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace Skein

namespace IsTriangleTorusMap

/-- The value in the quantum torus at `q = r²` of the arc around the corner opposite to the side
`i`, with the state `μ` at its end on the side `i + 2` and `ν` at its end on the side `i + 1`.
With `x`, `y`, `z` for the generators of `i`, `i + 1`, `i + 2` it is `x` for `(+, +)`,
`q^(-1/2) y z⁻¹` for `(+, -)`, `0` for `(-, +)` and `x⁻¹` for `(-, -)`.  The generators are units,
so `Ring.inverse` is their inverse. -/
def cornerValue {R : Type*} [CommRing R] (r : Rˣ) (i : Fin 3) (μ ν : ℤˣ) :
    TriangleQuantumTorus R (r ^ 2) :=
  if μ = 1 then
    if ν = 1 then TriangleQuantumTorus.gen (r ^ 2) i
    else ((r⁻¹ : Rˣ) : R) • (TriangleQuantumTorus.gen (r ^ 2) (i + 1) *
      Ring.inverse (TriangleQuantumTorus.gen (r ^ 2) (i + 2)))
  else if ν = 1 then 0 else Ring.inverse (TriangleQuantumTorus.gen (r ^ 2) i)

/-- The isomorphism `ι`, from the reduced stated skein algebra of the ideal triangle `D` to the
quantum torus of the triangle, sends the class of every vertical arc that joins a point of the
side `i + 2`, with state `μ`, to a point of the side `i + 1`, with state `ν`, to
`Skein.IsTriangleTorusMap.cornerValue r i μ ν`.  For a triangulation whose sides follow each
other counterclockwise such an arc turns around the corner opposite to the side `i`, and `ν`
comes after `μ` counterclockwise around that corner.  The formulas for the three corners are
carried to each other by the rotation of the triangle. -/
def IsTriangleIso {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
    [IsManifold (𝓡∂ 2) ∞ D] {o' : Manifold.Orientation (𝓡∂ 2) D} {R : Type*} [CommRing R]
    {r : Rˣ} (τ : Surface.IdealTriangulation D Unit (Fin 3))
    (ι : ReducedStatedSkein o' R r ≃ₐ[R] TriangleQuantumTorus R (r ^ 2)) : Prop :=
  ∀ (i : Fin 3) (μ ν : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
    K.IsVerticalArc p₁ p₂ μ ν → p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) →
    p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) →
    ι (ReducedStatedSkein.ofStatedSkein o' R r (StatedSkein.mk o' R r K)) = cornerValue r i μ ν

end IsTriangleTorusMap

/-- The algebra homomorphism `Θ`, from the reduced stated skein algebra of the oriented surface
`S` to the tensor product over `R` of one quantum torus `R⟨α^±1, β^±1, γ^±1⟩` for each face of
the ideal triangulation `Δ`, is the map of Costantino and Lê: it cuts `S` into the faces of `Δ`
and then identifies the reduced stated skein algebra of every face with the quantum torus.

That is, there are the triangular decomposition `ρ` for `Δ`, read on the ideal triangle
`(D, τ)` oriented by `o'`, which is the splitting along all the interior edges at once
(`Skein.IsTriangularDecomposition`), and the isomorphism `ι` from the reduced stated skein
algebra of `D` onto the quantum torus with the values of the corner arcs
(`Skein.IsTriangleTorusMap.IsTriangleIso`), such that the image under `Θ` of the class of `x`
is the image of `ρ x` under the tensor power of the quotient map followed by `ι`.  For a corner
`ξ` the arc `ξ(μν)` has `ν` after `μ` counterclockwise around the corner and goes to `ξ` for
`(+, +)`, `0` for `(-, +)`, `ξ⁻¹` for `(-, -)`, and `α(+-)` to `q^(-1/2) β γ⁻¹`, cyclically.

The injectivity of `Θ` is not part of this definition.

See more: costantino-le-stated-skein p.62
See more: costantino-le-stated-skein p.61
See more: costantino-le-stated-skein p.8
See more: costantino-le-stated-skein p.62
Convention: `r = q^(1/2)`; the sides `0, 1, 2` of each face run counterclockwise and are opposite to `α, β, γ`; all faces are read on one triangle; the value `q^(-1/2) β γ⁻¹` of `α(+-)` is that of display (135) of the source, display (128) lacking the exponent of the second letter. -/
def IsTriangleTorusMap {R : Type*} [CommRing R] {r : Rˣ} {S D : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) S} (o' : Manifold.Orientation (𝓡∂ 2) D) {F E : Type*}
    (Δ : Surface.IdealTriangulation S F E) (τ : Surface.IdealTriangulation D Unit (Fin 3))
    (Θ : ReducedStatedSkein o R r →ₐ[R] ⨂[R] _ : F, TriangleQuantumTorus R (r ^ 2)) : Prop :=
  ∃ (ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r)
    (ι : ReducedStatedSkein o' R r ≃ₐ[R] TriangleQuantumTorus R (r ^ 2)),
    IsTriangularDecomposition Δ τ ρ ∧ IsTriangleTorusMap.IsTriangleIso τ ι ∧
      ∀ x, Θ (ReducedStatedSkein.ofStatedSkein o R r x) =
        PiTensorProduct.map
          (fun _ => ι.toLinearMap ∘ₗ (ReducedStatedSkein.ofStatedSkein o' R r).toLinearMap) (ρ x)

end Skein
