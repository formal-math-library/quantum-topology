/-
Tangles of a surface with the vertical framing.
-/
import Canon.Published2.SurfaceTangle
import Canon.Skein.VerticalBand

/-!
# The vertical framing

A curve in the thickened surface `S × ℝ` whose projection to `S` is an immersion can be framed by
the vertical direction, the direction of the factor `ℝ`.  This is the framing with which a diagram
in `S` represents a tangle.

## Main definitions

* `Published2.SurfaceTangle.verticalFraming k r`: the vertically framed curves `k i`, as bands of
  half-width `r`.
* `Published2.SurfaceTangle.ofCurves h σ`: the tangle formed by given curves with the vertical
  framing and given labels of their ends.
-/

open scoped Manifold ContDiff

namespace Published2.SurfaceTangle

/-- The *vertical framing* of the curves `k i` in the thickened surface `S × ℝ`.  The band of `k i`
has the curve itself in its middle, at `s = 0`, and its edges `s = 1` and `s = -1` are the curve
pushed upwards and downwards by the height `r > 0`.

See more: le-triangular p.5
Convention: a framed curve is given by a band of half-width r around it; r is meant positive, so that the band points upwards; for r < 0 its two edges are exchanged, and for r = 0 it is the curve alone. -/
def verticalFraming {ι S : Type*} (k : ι → ℝ → S × ℝ) (r : ℝ) (i : ι) : ℝ × ℝ → S × ℝ :=
  Skein.verticalBand (fun t => (k i t).1) (fun t => (k i t).2) r

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {L : Type*}

/-- The tangle of the surface `S` that consists of the closed curves `k i`, of period one, and the
arcs `l j`, defined on `[0, 1]`, all with the vertical framing.  The arc `l j` starts with the label
`σ j false` and finishes with the label `σ j true`.

See more: le-triangular p.6
Convention: the half-width r of the bands is any that gives disjoint embedded bands; the isotopy class does not depend on it. -/
def ofCurves {n m : ℕ} {k : Fin n → ℝ → S × ℝ} {l : Fin m → ℝ → S × ℝ} {r : ℝ}
    (h : IsPresentation I (verticalFraming k r) (verticalFraming l r)) (σ : Fin m → Bool → L) :
    SurfaceTangle I S L :=
  ⟨(Skein.bandSystemSet (verticalFraming k r) (verticalFraming l r),
    Skein.bandEnds (verticalFraming l r) σ), n, m, _, _, σ, h, rfl, rfl⟩

end Published2.SurfaceTangle
