/-
Boundary compression of a surface in a three-manifold.
-/
import Canon.TopManifold.Boundary
import Mathlib.Topology.Homotopy.Path

/-!
# Boundary compression of a surface

Let `S` be a surface properly embedded in a three-manifold `M`.  A boundary compression disc for `S`
is a half disc `D` in `M` whose circular side `α` is its part on `S`, whose flat side is its part on
`∂M`, and whose arc `α` is essential in `S`.  Boundary compression cuts `S` open along `α` and
closes the two ends by two parallel copies of `D`.

The disc comes thickened to a product `D × [-1, 1]`, which is recorded by a chart `Φ` of `M` with
values in the half-space of the points `(y₀, y₁, y₂)` with `y₀ ≥ 0`.  In this chart `D` is the half
disc `y₀² + y₁² ≤ 1` of the plane `y₂ = 0`.

## Main definitions

* `Published2.BoundaryCompression.IsEssentialArc B α`: the arc `α` of a surface with boundary `B` is
  essential.
* `Published2.BoundaryCompression.IsThickenedHalfDisc S Φ`: the chart `Φ` shows a thickened half
  disc for the surface `S`.
* `Published2.BoundaryCompression.IsCompressionDisc S Φ`: the half disc is a boundary compression
  disc.
* `Published2.BoundaryCompression.cut S Φ`: the surface `S` cut open along the arc.
* `Published2.BoundaryCompression.surgery S Φ`: the surface that boundary compression gives.
-/

namespace Published2.BoundaryCompression

open Set

/-- The arc `α` of the surface `F` with boundary `B` is **essential**: its ends lie on `B`, and it
is not homotopic in `F`, with fixed ends, to a path of `B`.

See more: purcell-hyperbolic-knot-theory p.252
Convention: an arc is a path, embedded or not; `F` is any topological space and `B` any subset of it. -/
def IsEssentialArc {F : Type*} [TopologicalSpace F] (B : Set F) {x y : F} (α : Path x y) : Prop :=
  x ∈ B ∧ y ∈ B ∧ ¬ ∃ β : Path x y, (∀ t, β t ∈ B) ∧ α.Homotopic β

variable {M : Type*} [TopologicalSpace M]

/-- The chart `Φ` of the three-manifold `M` shows a **thickened half disc** for the surface `S`: its
image contains the product `D × [-1, 1]` of the half disc `D`, and the surface is the set of points
of the chart over the unit circle.  So `D` meets `S` in its circular side `α`, it meets `∂M` in its
flat side, and its thickening meets `S` in the band `α × [-1, 1]`.

See more: purcell-hyperbolic-knot-theory p.164
Convention: the thickened half disc comes with a chart of `M` a little larger than it, as a tubular neighbourhood of the half disc gives; all is topological, and neither `S` nor `M` is restricted otherwise. -/
structure IsThickenedHalfDisc (S : Set M) (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) :
    Prop where
  /-- The image of the chart contains the thickened half disc. -/
  prod_subset : {y | y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 ∧ |y.1 2| ≤ 1} ⊆ Φ.target
  /-- In the chart the surface is the set of points over the unit circle. -/
  mem_iff : ∀ x ∈ Φ.source, x ∈ S ↔ (Φ x).1 0 ^ 2 + (Φ x).1 1 ^ 2 = 1

/-- The chart `Φ` shows a thickened **boundary compression disc** for the surface `S`: a thickened
half disc whose circular side is an essential arc of `S`.

See more: purcell-hyperbolic-knot-theory p.164
Convention: the source asks that no arc of `∂S` bound a disc of `S` together with the circular side; for an embedded arc this is the same as being essential. The boundary of `S` is `S ∩ ∂M`. -/
structure IsCompressionDisc (S : Set M) (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) : Prop
    extends IsThickenedHalfDisc S Φ where
  /-- The circular side is an essential arc of the surface. -/
  essential : ∃ (x y : S) (α : Path x y), Function.Injective α ∧
    Subtype.val '' range α = Φ.symm '' {z | z.1 0 ^ 2 + z.1 1 ^ 2 = 1 ∧ z.1 2 = 0} ∧
    IsEssentialArc (Subtype.val ⁻¹' TopManifold.boundary 3 M) α

/-- The surface `S` **cut open** along the circular side `α` of the thickened half disc: the open
strip `α × (-1, 1)` is removed from `S`.

See more: standard textbooks -/
def cut (S : Set M) (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) : Set M :=
  S \ Φ.symm '' {y | y.1 0 ^ 2 + y.1 1 ^ 2 = 1 ∧ |y.1 2| < 1}

/-- The surface that results from **boundary compression** of `S` along the thickened half disc `D`:
the surface is cut open along the circular side of `D`, and the two parallel half discs `D × {-1}`
and `D × {1}` are attached.

See more: standard textbooks
Convention: the corners along the sides of the two half discs are not smoothed, so the result is a topological surface. -/
def surgery (S : Set M) (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) : Set M :=
  cut S Φ ∪ Φ.symm '' {y | y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 ∧ |y.1 2| = 1}

end Published2.BoundaryCompression
