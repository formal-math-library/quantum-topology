/-
The space of the orientation covering of a manifold.
-/
import Canon.Lemmas.Manifold.OrientationCover.Basic

/-!
# The orientation covering as a space

The orientation covering `M̃` of a manifold `M`, which may have boundary or corners, is the space
of the pairs of a point of `M` and an orientation of the tangent space there.

## Main definitions

* `Published2.OrientationCover I M`: the orientation covering of `M`.
* `Published2.OrientationCover.proj`: its projection to `M`.
* `Published2.OrientationCover.mk`: its points.
* `Published2.OrientationCover.localOrientation`: the orientation that belongs to a point.
-/

open scoped Manifold
open Module

noncomputable section

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The **orientation covering** of the manifold `M`, or its orientation double cover: the space
of the pairs `(x, o)` of a point `x` of `M` and an orientation `o` of the tangent space at `x`.  A
set of pairs is open when with each `(x, o)` it contains, for all `y` near `x`, the pair of `y` and
the orientation at `y` that agrees with `o` in the preferred chart at `x`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.109
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.114.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §17.2, Proposition 17.3 and its proof;
Ranicki, Algebraic and Geometric Surgery, Definition 4.44; Michor, Topics in Differential Geometry,
13.1
Convention: local orientations are orientations of tangent spaces, not generators of local homology groups; `M` is any `C¹` manifold with boundary or corners, orientable or not. A point, and every manifold modelled on an infinite-dimensional space, has the two signs as orientations of a tangent space. -/
def OrientationCover : Type _ := Manifold.TwistedIBundle.Cover I M

namespace OrientationCover

instance : TopologicalSpace (OrientationCover I M) :=
  inferInstanceAs (TopologicalSpace (Manifold.TwistedIBundle.Cover I M))

variable {I M}

/-- The projection of the orientation covering to the manifold: the pair of a point and an
orientation goes to the point.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.114.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §17.2, Proposition 17.3 and its proof;
Ranicki, Algebraic and Geometric Surgery, Definition 4.44; Michor, Topics in Differential Geometry,
13.1 -/
def proj (ξ : OrientationCover I M) : M := Manifold.TwistedIBundle.Cover.proj ξ

/-- The point `(x, o)` of the orientation covering given by a point `x` of the manifold and an
orientation `o` of the tangent space at `x`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.109 -/
def mk (x : M) (o : Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    OrientationCover I M := Manifold.TwistedIBundle.Cover.mk x o

/-- The orientation that a point of the orientation covering stands for: for the point `(x, o)`
the orientation `o` of the tangent space of the manifold at `x`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.109 -/
def localOrientation (ξ : OrientationCover I M) :
    Orientation ℝ (TangentSpace I ξ.proj) (Fin (finrank ℝ E)) := ξ.2

end OrientationCover

end Published2
