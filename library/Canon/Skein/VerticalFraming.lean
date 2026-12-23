/-
The vertical framing of a link in a thickened surface.
-/
import Canon.Skein.FramedLink
import Canon.Skein.VerticalBand

/-!
# The vertical framing

Let `K` be a link in a thickened surface `F × ℝ` whose projection to the surface `F` is an
immersion: the link is nowhere vertical.  Then the vertical direction, the direction of the
factor `ℝ`, is transverse to `K` at each of its points, and `K` has a preferred framing, the
vertical one, which points upwards along this direction.

A framed link of this library is the union of the bands of its components, the band of a
component being swept out by a short segment in the direction of the framing, centred on the
component.  So the link `K` with its vertical framing is the union of short vertical segments
centred at the points of `K`.

## Main definitions

* `Skein.FramedLink.IsVerticalFramingOf L K`: the framed link `L` of `F × ℝ` is the link `K`
  with its vertical framing.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The framed link `L` of the thickened surface `F × ℝ` is the link `K` with its **vertical
framing**.  The link `K`, a subset of `F × ℝ`, is the union of finitely many closed curves
`t ↦ (γ i t, h i t)`, with `γ i t` the point of the surface `F` under the curve and `h i t` its
height.  For some length `r > 0`, the same for all components, the bands
`(t, s) ↦ (γ i t, h i t + r * s)`, for `s` in `[-1, 1]`, are pairwise disjoint smoothly embedded
annuli and `L` is their union.  The band of each component is thus swept out by the vertical
segment of length `2 * r` centred at the moving point of the component, the band parameter `s`
increasing with the height: the framing is everywhere parallel to the factor `ℝ` and points
upwards.  That the bands are embedded annuli includes that each curve is smooth, closed and
nowhere vertical, so that the projection of `K` to `F` is an immersion, and that `K` is a link.

See more: bonahon-wong-representations-I p.5
See more: takenov-small-surfaces p.2
Convention: a framed link of this library is the unoriented set swept out by its bands, so the upward direction is not recorded (`r` and `-r` give the same set); the thickened surface is `F × ℝ`, the line for the interval from 0 to 1; smooth setting; every length `r > 0` gives an isotopic framed link. -/
def FramedLink.IsVerticalFramingOf (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (K : Set (F × ℝ)) : Prop :=
  ∃ (n : ℕ) (γ : Fin n → ℝ → F) (h : Fin n → ℝ → ℝ) (r : ℝ), 0 < r ∧
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun i => verticalBand (γ i) (h i) r) ∧
    (L : Set (F × ℝ)) = bandSet (fun i => verticalBand (γ i) (h i) r) ∧
    K = ⋃ i, Set.range fun t => (γ i t, h i t)

end Skein
