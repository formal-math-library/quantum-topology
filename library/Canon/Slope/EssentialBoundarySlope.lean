/-
The boundary slope of an essential surface with boundary in the exterior of a knot.
-/
import Canon.Algebra.Slope
import Canon.Slope.BoundarySlope

/-!
# The boundary slope of an essential surface

Let `K` be a knot in an oriented 3-manifold, in the first place the 3-sphere, and let `M` be its
exterior, the complement of the open tube of a tubular neighbourhood `T` of `K`; the boundary of
`M` is the boundary torus of `T`.  A connected, properly embedded surface `F` of `M` that is
injective on fundamental groups, has a boundary, and cannot be moved into the boundary torus by
an isotopy that keeps its boundary fixed, meets the torus in parallel simple closed curves.  One
of them turns `b` times in the direction of the meridian and `a` times in that of the longitude,
and the quotient `b / a`, a point of `ℚ ∪ {∞}`, is the boundary slope of the surface.

`Knot.Tube.HasBoundarySlope` reads the pair `(b, a)` of a properly embedded surface in a
canonical tube, and `Slope.ofPair` forms the quotient, so the definition below adds the
conditions that make the surface essential.

## Main definitions

* `Manifold3.IsIsotopicIntoBoundaryRelBoundary F`: the subset `F` of a space moves into the
  boundary of the space through embeddings that keep the boundary points of `F` fixed.
* `Knot.Tube.IsBoundarySlopeOf T o F s`: the set `F` is an essential surface with boundary of the
  exterior of the knot, and `s` is its boundary slope.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- A subset `F` of a space `M` (a surface in a 3-manifold) *is isotopic into the boundary of `M`
with its own boundary fixed* if there is a continuous map `h : F × [0, 1] → M` such that every
`h (·, t)` is a topological embedding of `F`, `h (x, 0) = x` for every point `x` of `F`,
`h (x, t) = x` for all `t` whenever `x` is a boundary point of `F` as a 2-manifold, and the last
embedding `h (·, 1)` maps `F` into the boundary of `M` as a 3-manifold. -/
def IsIsotopicIntoBoundaryRelBoundary (F : Set M) : Prop :=
  ∃ h : F × unitInterval → M, Continuous h ∧ (∀ t, Topology.IsEmbedding fun x : F => h (x, t)) ∧
    (∀ x : F, h (x, 0) = x) ∧ (∀ x : F, x ∈ TopManifold.boundary 2 F → ∀ t, h (x, t) = x) ∧
    ∀ x : F, h (x, 1) ∈ TopManifold.boundary 3 M

end Manifold3

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The point `s` of `ℚ ∪ {∞}` is the *boundary slope* of the set `F`, an essential surface with
boundary in the exterior of the knot `K` of the oriented 3-manifold `(M, o)`, the exterior being
the one cut out by the tube `T`.

The set `F` is connected, and two-sided in the exterior.  The inclusion of `F` is injective on
fundamental groups.  There is no isotopy of `F` into the boundary of the exterior that keeps the
boundary of `F` fixed.  And for some integers `a` and `b` the surface has boundary slope `b/a`
in the sense of `Knot.Tube.HasBoundarySlope`: the tube is zero-framed and preserves orientation,
so that its meridian `µ` and its parallel `λ` are the meridian and the longitude of the knot;
`F` is a properly embedded surface of the exterior; its boundary is not empty; and every
boundary circle is a simple closed curve of the boundary torus in the class of `bµ + aλ` or of
the opposite class, with `a` and `b` coprime.  Then `s = b/a`, the exponent of the meridian over
that of the longitude, which is `∞` when `a = 0`.

A simple closed curve in a class `bµ + aλ` with `a`, `b` coprime bounds no disc in the torus.  In
a Hausdorff manifold the pair `(b, a)` of a surface is determined up to a common sign, which does
not change the quotient, so `s` is determined by `F`.

See more: gukov-a-polynomial p.20
See more: detcherry-kalfagianni-sikora-small-manifolds p.29
Convention: orientable is read as two-sided, the same for a properly embedded surface of an orientable 3-manifold such as a knot exterior; any oriented 3-manifold is allowed, the source's being the 3-sphere; every boundary circle, not one chosen circle, has the class `±(bµ + aλ)`; the isotopy fixes the boundary points of `F` at all times. -/
def IsBoundarySlopeOf {K : Link (𝓡 3) M 1} (T : Tube K) (o : Manifold.Orientation (𝓡 3) M)
    (F : Set ↥T.exterior) (s : OnePoint ℚ) : Prop :=
  IsConnected F ∧ Manifold3.IsTwoSided F ∧ Manifold3.IsPi1Injective F ∧
    ¬ Manifold3.IsIsotopicIntoBoundaryRelBoundary F ∧
    ∃ a b : ℤ, T.HasBoundarySlope o F b a ∧ s = Slope.ofPair b a

end Knot.Tube
