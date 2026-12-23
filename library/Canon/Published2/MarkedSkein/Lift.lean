/-
The tangles of a thickened surface which stand over the links of a marked surface.
-/
import Canon.Lemmas.Links2.Skein.MulticurveBands

/-!
# Lifting links to the thickened surface

A link in a marked surface is a diagram: a transverse multicurve together with the order of the
strands at the crossings and at the marked points.  It stands for a framed tangle in the thickened
surface.  To draw this tangle, give every curve a height, so that of two strands through one
point the one which passes over the other is higher, and let a vertical band of a fixed width
stand over the curve.

## Main definitions

* `Published2.MarkedSkein.IsAdmissible L η r`: the heights `η` and the half-width `r` fit the link.
* `Published2.MarkedSkein.liftedTangle`: the tangle over the link at these heights.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.MarkedSkein

open Skein Skein.HomotopicMulticurves

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

open Classical in
/-- The heights `η` and the half-width `r` are **admissible** for the link `L`: the half-width is
positive; along every curve the height is smooth, and along a loop it has the period of the loop;
and of two strands through one point, at a crossing or at a marked point, the one which passes
over the other is higher by more than the width `2 r` of a band.  A link with two simultaneous
ends has no admissible heights. -/
def IsAdmissible (L : MulticurveLink I M) (η : L.curves → ℝ → ℝ) (r : ℝ) : Prop :=
  0 < r ∧
    (∀ x, ContDiffOn ℝ ∞ (η x) (MarkedCurve.domain x.1.loop) ∧
      (x.1.loop = true → Function.Periodic (η x) 1)) ∧
    ∀ a b, L.Over a b → a ≠ b → η b.1 b.2 + 2 * r < η a.1 a.2

open Classical in
/-- Admissible heights separate any two strands through one point by more than the width of a
band. -/
theorem IsAdmissible.lt_abs_sub {L : MulticurveLink I M} {η : L.curves → ℝ → ℝ} {r : ℝ}
    (h : IsAdmissible L η r) (p : S) (a : L.curves × ℝ) (ha : a ∈ multicurveStrands L.curves p)
    (b : L.curves × ℝ) (hb : b ∈ multicurveStrands L.curves p) (hab : a ≠ b) :
    r + r < |η a.1 a.2 - η b.1 b.2| := by
  rcases L.over_total p a ha b hb with hov | hov
  · exact lt_abs.2 (Or.inl (by linarith [h.2.2 _ _ hov hab]))
  · exact lt_abs.2 (Or.inr (by linarith [h.2.2 _ _ hov hab.symm]))

open Classical in
/-- The **tangle described by a link**: the framed tangle in the thickened surface `S × ℝ` which
is obtained by lifting the link `L` at the heights `η`.  Over the point `x t` of a curve `x` of
`L` stands the vertical segment of half-width `r` about the height `η x t`; so the framing is
vertical, the tangle projects to the curves of `L`, and of two strands through one point the one
which passes over the other in `L` is the higher one.  The ends of the tangle are its points over
the marked points.

The marked points are isolated, as finitely many are, and the curves of `L` meet the boundary of
the surface exactly in marked points.  The heights and the half-width are any that fit `L`, see
`Published2.MarkedSkein.IsAdmissible`.

See more: muller-skein-cluster-marked-surfaces p.9
See more: muller-skein-cluster-marked-surfaces p.11
See more: le-triangular p.28
Convention: heights are arbitrary reals, not in [0,1]; all bands have one half-width; the link has no simultaneous ends, and its curves touch the boundary of the surface only at their ends; the surface is any smooth two-dimensional manifold with corners. -/
def liftedTangle (L : MulticurveLink I M) (hM : IsTotallyDisconnected M)
    (hL : ∀ x ∈ L.curves, ∀ t, x.toFun t ∈ I.boundary S ↔ x.toFun t ∈ M)
    {η : L.curves → ℝ → ℝ} {r : ℝ} (h : IsAdmissible L η r) : MarkedTangle I M :=
  let B : Set (S × ℝ) :=
    ⋃ x, verticalBand x.1.toFun (η x) r '' (MarkedCurve.domain x.1.loop ×ˢ Icc (-1) 1)
  ⟨(B, fun _ => B ∩ Prod.fst ⁻¹' M), _, _, _, _, fun _ _ => (),
    MulticurveBands.isTangleParam hM hL h.1 (fun x => (h.2.1 x).1) (fun x => (h.2.1 x).2)
      h.lt_abs_sub (Fintype.equivFin _).symm (Fintype.equivFin _).symm,
    (MulticurveBands.bandSystemSet_eq η r _ _).symm,
    funext fun _ => (MulticurveBands.bandEnds_eq η r _).symm⟩

end Published2.MarkedSkein
