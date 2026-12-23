/-
The meridian cycles and the longitude cycles of a tubular neighbourhood of a link.
-/
import Canon.AlgebraicTopology.SingularHomology.ChainsOver
import Canon.Knot.Tube

/-!
# Meridian and longitude cycles

A tubular neighbourhood of a link consists of solid tori, and each of them is filled by smaller
ones around the same component.  The two basic closed curves on the boundary of such a solid torus
are the meridian, which goes round the component, and the longitude, which runs along it.  Here
they are singular 1-chains of the ambient 3-manifold, so that they can be added and can bound.

## Main definitions

* `Published2.TubeCycles.meridian T i t r`: the meridian cycle of radius `r` of a component.
* `Published2.TubeCycles.longitude T i w`: the longitude cycle of a component through `w`.

As knots, for radius one, they are `Knot.Tube.meridian` and `Knot.Tube.parallel`.
-/

open CategoryTheory Opposite Simplicial
open scoped Manifold

noncomputable section

namespace Published2.TubeCycles

/-- The singular 1-chain that consists of one curve, given on the unit interval. -/
private def chain {X : Type*} [TopologicalSpace X] (c : C(unitInterval, X)) :
    ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of X)).X 1 :=
  Finsupp.single (((TopCat.of X).toSSetObjEquiv (op ⦋1⦌)).symm
    (c.comp stdSimplexHomeomorphUnitInterval)) (1 : ℤ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The **meridian cycle** of radius `r` of the `i`-th component of a link `L`, for the tubular
neighbourhood `T` of `L`: the boundary circle of the disc of radius `r` in the fibre of `T` over the
parameter `t` of the component, as a singular 1-chain of the ambient manifold.  The chain consists
of one singular simplex, the curve `s ↦ T i (t, r e^{2πis})`, `0 ≤ s ≤ 1`.

See more: aenv-topological-strings-d p.11
Convention: the circle is run counterclockwise in the disc coordinate, starting at `r`; every real `r` is allowed, and for `r = 0` the curve is constant; the source has a knot in the 3-sphere. -/
def meridian (T : Knot.Tube L) (i : Fin n) (t r : ℝ) :
    ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of M)).X 1 :=
  chain ⟨fun s => T i (t, r * Complex.exp (2 * Real.pi * s * Complex.I)),
    (T.contMDiff i).continuous.comp (by fun_prop)⟩

/-- The **longitude cycle** of the `i`-th component of a link `L` through the point `w` of the disc,
for the tubular neighbourhood `T` of `L`: the parallel copy `s ↦ T i (2πs, w)`, `0 ≤ s ≤ 1`, of the
component, as a singular 1-chain of the ambient manifold that consists of one singular simplex.  For
a positive real number `w = r` it is the longitude of radius `r`.

See more: aenv-topological-strings-d p.11
Convention: the parallel is the one given by the product structure of the tube, which may link the component; for `w = 0` it is the component itself; the source has a knot in the 3-sphere. -/
def longitude (T : Knot.Tube L) (i : Fin n) (w : ℂ) :
    ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of M)).X 1 :=
  chain ⟨fun s => T i (2 * Real.pi * s, w), (T.contMDiff i).continuous.comp (by fun_prop)⟩

end Published2.TubeCycles

end
