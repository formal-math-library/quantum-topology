/-
Framed links that lie over a multicurve, and the points of a multicurve on the edges.
-/
import Canon.Export.Skein.FibreFramedLink
import Canon.Published2.NormalCurve.Basic
import Mathlib.Data.Set.Card

/-!
# Links over a multicurve

A framed link in the thickened surface `S × ℝ` is drawn by its projection to `S`. When the
projection has no crossings, it is a multicurve on `S`. The link is said to project to this
multicurve if moreover its framing is vertical; the multicurve then determines the link up to
isotopy. If the surface has an ideal triangulation, the multicurve is described by the numbers of
its points on the edges.

## Main definitions

* `Published2.NormalCurve.ProjectsTo I L γ`: the framed link `L` projects to the multicurve `γ` and
  has the vertical framing.
* `Published2.NormalCurve.edgeNumber T γ e`: the number of points of the multicurve `γ` on the
  edge `e`.
-/

open scoped Manifold ContDiff
open Set

namespace Published2.NormalCurve

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E' H) {S : Type*} [TopologicalSpace S] {F E ι : Type*}

/-- The framed link `L` in the thickened surface `S × ℝ` **projects to the multicurve** `γ` and has
the vertical framing. The curves `γ i` are a system of disjoint simple closed curves in the interior
of `S` (`Published2.NormalCurve.IsCurveSystem`), so the diagram of `L` has no crossings. The
components of `L` can be numbered and parametrised so that the central curve of the `i`-th annulus
lies over the curve `γ i`, and the annuli leave their central curves along the factor `ℝ`
(`Export.IsFibreFramedOver`).

See more: bonahon-wong-representations-I p.8
See more: bonahon-wong-representations-I p.5
Convention: the thickened surface is `S × ℝ`, for a manifold `S` of any dimension; only the central curves are projected; a framing is an unoriented band, so the vertical framing may be read upwards or downwards; a component may project to a curve that bounds a disc. -/
def ProjectsTo [ChartedSpace H S] {n : ℕ} (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (γ : Fin n → ℝ → S) : Prop :=
  IsCurveSystem I γ ∧ ∃ b : Fin n → ℝ × ℝ → S × ℝ,
    Export.IsFibreFramedOver I Prod.fst L b ∧ ∀ i t, (b i (t, 0)).1 = γ i t

/-- The **number of points** of the multicurve `γ` on the edge `e` of the ideal triangulation `T`.
For a normal multicurve these numbers are its edge coordinates.

See more: le-triangular p.29
See more: moon-wong-roger-yang-skein p.14
Convention: the points are counted on the given curves, not on isotopic ones in minimal position; the value is infinite when there are infinitely many points. -/
noncomputable def edgeNumber (T : Surface.IdealTriangulation S F E) (γ : ι → ℝ → S) (e : E) : ℕ∞ :=
  (T.edgeSet e ∩ ⋃ i, range (γ i)).encard

end Published2.NormalCurve
