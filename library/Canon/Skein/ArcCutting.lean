/-
Cutting a marked surface along an arc, after Muller.
-/
import Canon.Manifold.Orientation
import Canon.Skein.SimpleMulticurveClass
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Cutting a marked surface along an arc

Let `(Σ, M)` be a marked surface and `x` a simple arc of it which is not a boundary arc. Cutting
`Σ` open along `x` and closing the slit by a new piece of boundary on each side of `x` gives a
marked surface `χ_x(Σ)`, whose marked points are the old ones and the points where the ends of
`x` were. It comes with a natural map `χ_x(Σ) → Σ`, which glues the two new pieces of boundary
back along `x`.

The cutting is described here by a relation: a surface `Σ'` with marked points `M'` and a map
`π : Σ' → Σ` is the cutting of `Σ` along `x` with its natural map.

## Main definition

* `Skein.IsArcCutting o x o' M' π`: the oriented surface `Σ'` with the marked points `M'` and
  the map `π : Σ' → Σ` is the cutting of the oriented marked surface `(Σ, M)` along the arc `x`.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

open HomotopicMulticurves

/-- The compact oriented surface `Σ'` with the set `M'` of marked points and the map
`π : Σ' → Σ` is the **cutting** `χ_x(Σ)` of the compact oriented marked surface `(Σ, M)` along
the arc `x`, with its natural map:

* `x` is a simple arc of `(Σ, M)` which is not a boundary arc: the multicurve of `x` alone is
  simple, and no arc homotopic to `x` is contained in the boundary of `Σ`;
* `π` is continuous, and at every point of `Σ'` which does not lie over an end of `x` it is
  smooth with a differential which is an isomorphism carrying the orientation of `Σ'` to that of
  `Σ`;
* the points of `Σ'` over `x` are boundary points of `Σ'`: the new boundary;
* `π` restricts to a bijection from the complement of the preimage of `x` to the complement of
  `x`;
* every point `x t` with `0 < t < 1` has exactly two preimages;
* `M'` is finite, and it consists of the points which `π` sends to marked points of `Σ`: the
  points over the old marked points, among them the points over the two ends of `x`.

As `Σ'` is compact, `π` is onto and the bijection away from `x` is a homeomorphism, so that `Σ`
is `Σ'` with the points over each point of `x` glued together.

See more: muller-skein-cluster-marked-surfaces p.42
See more: muller-skein-cluster-marked-surfaces p.42
Convention: surfaces are compact Hausdorff smooth two-dimensional manifolds with corners, so the cutting may have corners at the points over the ends of `x`, where `π` is only asked to be continuous; an arc is a `Skein.HomotopicMulticurves.MarkedCurve`; `M` is not assumed finite or in the boundary. -/
def IsArcCutting {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] {M : Set S} (o : Manifold.Orientation I S) (x : MarkedCurve I S M)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [Fact (Module.finrank ℝ E' = 2)] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [T2Space S']
    [CompactSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
    (o' : Manifold.Orientation I' S') (M' : Set S') (π : S' → S) : Prop :=
  (x.loop = false ∧ IsSimpleMulticurve {x} ∧
    ∀ y : MarkedCurve I S M, x.Homotopic y → ¬range y.toFun ⊆ I.boundary S) ∧
  Continuous π ∧
  (∀ z, π z ≠ x.toFun 0 → π z ≠ x.toFun 1 →
    ContMDiffAt I' I ∞ π z ∧ o'.PreservesAt o π z) ∧
  π ⁻¹' range x.toFun ⊆ I'.boundary S' ∧
  BijOn π (π ⁻¹' range x.toFun)ᶜ (range x.toFun)ᶜ ∧
  (∀ t ∈ Ioo (0 : ℝ) 1, (π ⁻¹' {x.toFun t}).ncard = 2) ∧
  M'.Finite ∧ M' = π ⁻¹' M

end Skein
