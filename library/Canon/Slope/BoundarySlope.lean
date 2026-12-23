/-
Boundary slopes of surfaces in the exterior of a knot, and boundary slopes of knots.
-/
import Canon.Knot.Framing
import Canon.Manifold3.EssentialSurface
import Canon.Manifold3.OrientedSurgery

/-!
# Boundary slopes

Let `K` be a knot in a 3-manifold `M` and let `T` be a tubular neighbourhood of `K`.  The boundary
torus of `T` carries two families of curves: the meridians `θ ↦ T 0 (t, e^{iθ})`, which bound discs
in the solid torus, and the parallels `t ↦ T 0 (t, w)`, which run alongside the knot.  A simple
closed curve on the torus that is not contractible in it goes `p` times around in the direction of
the meridian and `q` times in the direction of the parallel, for a pair of coprime integers
`(p, q)` determined up to a common sign; the curve then has slope `p/q`, an element of
`ℚ ∪ {1/0}`.

The slope of a curve depends on the tube.  In an oriented 3-manifold a knot has canonical tubes:
those that are zero-framed, so that the parallel is the longitude of the knot, and that preserve
orientation.  A surface in the exterior of a canonical tube has boundary slope `p/q` when its
boundary is made of curves of slope `p/q`.  The boundary slopes of the knot are the boundary
slopes of the essential surfaces in its exterior.

## Main definitions

* `Knot.Tube.IsSlopeCurve T i C p q`: the set `C` is a simple closed curve of slope `p/q` on the
  `i`-th boundary torus of the tube `T`.
* `Knot.Tube.HasSlopeCurves T S p q`: the set `S` meets the boundary torus of the tube `T` of a
  knot in simple closed curves of slope `p/q`, whatever the tube.
* `Knot.Tube.HasBoundarySlope T o S p q`: the surface `S` in the exterior of a knot, cut out by
  the canonical tube `T`, has boundary slope `p/q`.
* `Knot.Tube.IsSlopeSurface T o S p q`: the set `S` is an essential surface of boundary slope
  `p/q` in the exterior of a knot.
* `Knot.IsBoundarySlope o K a b`: the ratio `a/b` is a boundary slope of the knot `K`.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The set `C` is a simple closed curve of slope `p/q` on the `i`-th boundary torus of the tube
`T`.  The integers `p` and `q` are coprime, and `C` is the image of a closed curve
`t ↦ T i (a t, e^{i b t})` of period `2π` that meets no point twice within a period, where `a` and
`b` are continuous real functions such that, over one period, `a` increases by `2πq` and `b` by
`2πp`: the curve goes `q` times around the torus in the direction of the parallel
`t ↦ T i (t, 1)` and `p` times in the direction of the meridian `θ ↦ T i (0, e^{iθ})`.  Running
through the curve backwards exchanges `(p, q)` and `(-p, -q)`, so the pair is defined up to
sign. -/
def IsSlopeCurve {L : Link (𝓡 3) M n} (T : Tube L) (i : Fin n) (C : Set M) (p q : ℤ) : Prop :=
  IsCoprime p q ∧ ∃ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧
    (∀ t, a (t + 2 * Real.pi) = a t + q * (2 * Real.pi)) ∧
    (∀ t, b (t + 2 * Real.pi) = b t + p * (2 * Real.pi)) ∧
    (∀ s t, T i (a s, Complex.exp (b s * Complex.I)) = T i (a t, Complex.exp (b t * Complex.I)) →
      ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
    C = Set.range fun t => T i (a t, Complex.exp (b t * Complex.I))

/-- The set `S` meets the boundary torus of the tube `T` of the knot `K`, and every connected
component of the intersection is a simple closed curve of slope `p/q` in the coordinates of `T`:
a curve that turns `p` times in the direction of the meridian of `T` and `q` times in that of its
parallel, or the same with both signs changed.  The tube is arbitrary here, so `p/q` depends on
it. -/
def HasSlopeCurves {K : Link (𝓡 3) M 1} (T : Tube K) (S : Set M) (p q : ℤ) : Prop :=
  (S ∩ T.boundaryTorus 0).Nonempty ∧ ∀ x ∈ S ∩ T.boundaryTorus 0,
    T.IsSlopeCurve 0 (connectedComponentIn (S ∩ T.boundaryTorus 0) x) p q

/-- The surface `S` in the exterior of the knot `K` of the oriented 3-manifold `(M, o)` has
boundary slope `p/q`, the exterior being the one cut out by the tube `T`.  This means three
things.  The tube `T` is zero-framed and preserves orientation, so that its meridian `µ` and its
parallel `λ` are the meridian and the longitude of the knot, the canonical basis of the homology
of the boundary torus.  The set `S` is a properly embedded surface of the exterior of `T`, so
that its boundary is its intersection with the boundary torus.  And this boundary is not empty,
and each of its circles is a simple closed curve homologous in the torus to `pµ + qλ` or to
the opposite class, with `p` and `q` coprime.  The surface need not be essential.

The source states this condition for every circle of `∂S` in its Introduction, and recalls it
later as `∂S` representing the class `pµ + qλ`.  A circle has no preferred direction, so its
class is read up to sign; with all circles directed alike, a boundary of `d` circles has the
class `d (pµ + qλ)`, whose slope is `p/q`.

See more: futer-kalfagianni-purcell-slopes p.3
See more: futer-kalfagianni-purcell-slopes p.1
Convention: each circle of `∂S` is homologous to `pµ + qλ`, as in the Introduction of the source (p.1), up to sign since circles are undirected; so `p`, `q` are coprime and `∂S` is not empty; `µ`, `λ` are those of the zero-framed tube `T` preserving `o`; any oriented 3-manifold, the source's being `S³`. -/
def HasBoundarySlope [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) M 1} (T : Tube K)
    (o : Manifold.Orientation (𝓡 3) M) (S : Set ↥T.exterior) (p q : ℤ) : Prop :=
  T.IsZeroFramed ∧ T.PreservesOrientation o ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
    T.HasSlopeCurves (Subtype.val '' S) p q

/-- The set `S` is an essential surface of boundary slope `p/q` in the exterior of the knot `K`
of the oriented 3-manifold `(M, o)`, the exterior being the one cut out by the tube `T`, which is
zero-framed and preserves orientation. -/
def IsSlopeSurface [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) M 1} (T : Tube K)
    (o : Manifold.Orientation (𝓡 3) M) (S : Set ↥T.exterior) (p q : ℤ) : Prop :=
  Manifold3.IsEssentialSurface S ∧ T.HasBoundarySlope o S p q

end Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The ratio `a/b`, an element of `ℚ ∪ {1/0}` given by a pair of integers that are not both
zero, is a boundary slope of the knot `K` in the oriented 3-manifold `(M, o)`: the exterior of
`K` contains an essential surface of boundary slope `p/q`, where `(p, q)` is a pair of coprime
integers proportional to `(a, b)`.  That is, for some tube `T` of `K` that is zero-framed and
preserves orientation there is an essential surface `S`, properly embedded in the exterior of
`T`, whose boundary is not empty and every boundary circle of which is homologous in the
boundary torus to `p` times the meridian plus `q` times the longitude of the knot, or to the
opposite class.

See more: futer-kalfagianni-purcell-slopes p.1
See more: kalfagianni-tran-knot-cabling p.4
Convention: `a`, `b` need not be coprime: the slope is their ratio, `1/0` being that of the meridian; the boundary circles have the coprime pair `(p, q)` of that ratio; the exterior is that of a zero-framed tube preserving `o`, the sources' case being the 3-sphere; essential as in the cabling paper. -/
def IsBoundarySlope (o : Manifold.Orientation (𝓡 3) M) (K : Link (𝓡 3) M 1) (a b : ℤ) : Prop :=
  (a ≠ 0 ∨ b ≠ 0) ∧ ∃ p q : ℤ, IsCoprime p q ∧ a * q = b * p ∧
    ∃ (T : Tube K) (S : Set ↥T.exterior), T.IsSlopeSurface o S p q

end Knot
