/-
The mirror image of a tubular neighbourhood of a knot of the 3-sphere.
-/
import Canon.Knot.HomeomorphEquivalence
import Canon.Knot.Quandle

/-!
# Mirror images of tubular neighbourhoods

A reflection of the 3-sphere carries a knot to its mirror image, a tubular neighbourhood of the knot
to one of the mirror image, and the exterior of the knot to that of the mirror image.  A
parametrised neighbourhood keeps its orientation if its disc factor is reflected as well.

## Main definitions

* `Published3.mirrorNeighbourhood ν`: the mirror image of a tubular neighbourhood `ν`.
* `Published3.mirrorExterior ν`: the homeomorphism of the exterior of `ν` onto the exterior of its
  mirror image.
-/

open Metric

namespace Published3

/-- The *mirror image* of a tubular neighbourhood `ν` of a knot of the 3-sphere: the map
`(z, w) ↦ σ(ν(z, w̄))` of `S¹ × ℂ`, where `σ(x₀, x₁, x₂, x₃) = (x₀, x₁, -x₂, x₃)` is the reflection
of the sphere in a great 2-sphere and `w̄` is the complex conjugate.  Its core is the mirror image
of the knot.  Both the reflection of the sphere and the one of the disc factor reverse orientation,
so that the mirror image of an oriented tubular neighbourhood is an oriented one.

See more: standard textbooks
Convention: the great 2-sphere is `x₂ = 0`, as for the mirror image of a knot; the circle factor keeps its direction, so that the mirror image runs in the direction carried over from the knot. -/
noncomputable def mirrorNeighbourhood
    (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  fun p => Knot.mirrorReflection (ν (p.1, (starRingEnd ℂ) p.2))

/-- A homeomorphism `σ` of the sphere carries the exterior of `ν` onto the exterior of the map
`(z, w) ↦ σ(ν(z, w̄))`. -/
theorem mem_neighbourhoodExterior_iff_conj
    (σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ Knot.neighbourhoodExterior ν ↔
      σ x ∈ Knot.neighbourhoodExterior fun p => σ (ν (p.1, (starRingEnd ℂ) p.2)) := by
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(p.1, (starRingEnd ℂ) p.2), ?_, by simp⟩
    change ‖(starRingEnd ℂ) p.2‖ < 1
    rwa [Complex.norm_conj]
  · rintro ⟨p, hp, h⟩
    refine ⟨(p.1, (starRingEnd ℂ) p.2), ?_, σ.injective h⟩
    change ‖(starRingEnd ℂ) p.2‖ < 1
    rwa [Complex.norm_conj]

/-- The homeomorphism of the *exterior of a knot onto the exterior of its mirror image*: the
restriction of the reflection `σ(x₀, x₁, x₂, x₃) = (x₀, x₁, -x₂, x₃)` of the 3-sphere.  The
exteriors are those left by a tubular neighbourhood `ν` of the knot and by its mirror image.

See more: standard textbooks
Convention: `ν` stands for a tubular neighbourhood parametrised by `S¹ × ℂ`, whose open unit disc bundle is removed. -/
noncomputable def mirrorExterior (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Knot.neighbourhoodExterior ν ≃ₜ Knot.neighbourhoodExterior (mirrorNeighbourhood ν) :=
  Knot.mirrorReflection.subtype (mem_neighbourhoodExterior_iff_conj _ ν)

end Published3
