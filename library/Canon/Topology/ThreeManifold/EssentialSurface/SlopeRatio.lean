/-
Essential surfaces of a given slope in the exterior of a knot, and the ratio `χ / (|∂S| b)`.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.EssentialSurface
import Canon.Slope.BoundarySlope
import Canon.Surface.BoundaryComponents

/-!
# Essential surfaces of slope `a/b` and the ratio `χ(S) / (|∂S| b)`

Let `K` be a knot of the 3-sphere and `T` a tubular neighbourhood of `K`.  The exterior of `T` is
a compact 3-manifold whose boundary is a torus.  On this torus the meridian `µ` of `K` bounds a
disc of the tube, and the longitude `λ` is the parallel of `K` that has linking number `0` with
`K`.  For coprime integers `a` and `b` with `b > 0`, an essential surface of slope `a/b` is an
essential surface of the exterior, without 2-sphere components, whose boundary is not empty and is
made of simple closed curves of class `±(aµ + bλ)`.

The strong slope conjecture attaches to such a surface `S` the rational number
`χ(S) / (|∂S| b)`, where `χ(S)` is the Euler characteristic of `S` and `|∂S|` is the number of
its boundary circles, and compares it with the linear term of the degree of the coloured Jones
polynomials of `K`.

## Main definitions

* `IsEssentialSurfaceOfSlope T S a b`: the set `S` is an essential surface of slope `a/b` in the
  exterior of the tube `T` of a knot of the 3-sphere.
* `eulerSlopeRatio S b`: the ratio `χ(S) / (|∂S| b)`.
-/

open scoped Manifold

/-- The set `S` is an essential surface of slope `a/b` in the exterior of the knot `K` of the
3-sphere, the exterior being the one cut out by the tube `T`.

The integers satisfy `b > 0` and `gcd(a, b) = 1`.  The set `S` is an essential surface of the
exterior of `T`: a properly embedded surface that is incompressible and boundary-incompressible
if it is two-sided, and the boundary of a tubular neighbourhood of which has these two properties
if it is one-sided.  No component of `S` is a 2-sphere: every loop on a sphere bounds a disc in it,
but a sphere in the exterior of a knot bounds a ball, so it is not incompressible.  And `S` has
boundary slope `a/b`: the tube `T` is zero-framed and preserves the standard orientation of the
sphere, so that its meridian `µ` and its parallel `λ` are the standard meridian and longitude of
`K`; the boundary of `S`, its intersection with the boundary torus, is not empty; and each
component of it is a simple closed curve of the torus of class `aµ + bλ` or `-(aµ + bλ)`.

See more: standard textbooks
See more: kalfagianni-tran-knot-cabling p.3
Convention: the exterior is that of a tube `T` of `K`, which must be zero-framed and preserve the orientation of the sphere for `µ`, `λ` to be the standard meridian and longitude; essential is `Manifold3.IsEssentialSurface`: incompressible and boundary-incompressible, and for a one-sided surface the boundary of a tubular neighbourhood is; no component of `S` is a 2-sphere, as spheres in the exterior bound balls. -/
def IsEssentialSurfaceOfSlope
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (S : Set ↥T.exterior) (a b : ℤ) : Prop :=
  0 < b ∧ Int.gcd a b = 1 ∧ Manifold3.IsEssentialSurface S ∧
    (∀ y : ↥S, IsEmpty
      (↥(connectedComponent y) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
    T.HasBoundarySlope (Manifold.sphereOrientation 3) S a b

/-- The ratio `χ(S) / (|∂S| b)` attached to a surface `S` and an integer `b`: the Euler
characteristic of `S`, divided by the product of the number `|∂S|` of boundary components of `S`
and of `b`; it is a rational number.

For an essential surface `S` of slope `a/b` in the exterior of a knot, with `b > 0` and
`gcd(a, b) = 1`, this is the ratio that the strong slope conjecture compares with the linear term
of the degree of the coloured Jones polynomials.

See more: kalfagianni-tran-knot-cabling p.3
See more: kalfagianni-tran-knot-cabling p.5
See more: kalfagianni-tran-knot-cabling p.3
Convention: the surface is any topological space, with the Euler characteristic of its singular homology and its intrinsic boundary; the value is `0` when `b = 0`, and when the surface has no boundary component or infinitely many. -/
noncomputable def eulerSlopeRatio (S : Type*) [TopologicalSpace S] (b : ℤ) : ℚ :=
  (AlgebraicTopology.eulerCharacteristic S : ℚ) /
    ((Surface.numBoundaryComponents S : ℚ) * (b : ℚ))
