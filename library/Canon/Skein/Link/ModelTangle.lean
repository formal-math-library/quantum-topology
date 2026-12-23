import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Skein.ModelTangle

/-- The parameter strip `[0, 1] × [0, 1]` of a band: the first coordinate runs along the band from
one end to the other, the second across it.
The sources do not define it. It is the strip whose images are drawn in Przytycki–Sikora,
Fig. 1 (p. 4), and in Przytycki, Fig. 2.1 (p. 5), which picture the fragments being compared.
The figures draw thick strands. That a strand is the image of a rectangle with these two
coordinates is a convention of this library (a framed link is a band, not a curve with a normal
field). -/
def strip : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- The core line `[0, 1] × {1/2}` of the parameter strip.
The sources do not name it: the figures (Przytycki–Sikora, Fig. 1, p. 4) draw strands and name
no core. The middle line of the strip is this library's way of saying "strand" for a band. -/
def stripCore : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {(1 / 2 : ℝ)}

/-- `f` restricted to the parameter strip is a smooth embedding of the strip into the cube
`[-1, 1]³`: `f` is smooth on the strip (derivatives within the strip), one-to-one on it, its
derivative at every point of the strip is one-to-one, and it maps the strip into the cube.
See more: Przytycki–Sikora, p. 4, which describes the fragments of links inside a ball.
Differences from the source:
(1) The source gives no regularity of the fragments and no parametrisation. Requiring a smooth
embedding of the strip is a convention of this library for one band of a fragment.
(2) Only the restriction of `f` to `strip` is used; its values elsewhere are not constrained.
(3) Since the strip is compact, such an `f` is a homeomorphism of the strip onto its image; this
is not a clause.
Not claimed here: where the band meets the boundary of the cube (this is stated separately for
the six strip maps of the models). -/
def IsSmoothBand (f : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  ContDiffOn ℝ ∞ f strip ∧ InjOn f strip ∧
    (∀ u ∈ strip, Function.Injective (fderivWithin ℝ f strip u)) ∧
    MapsTo f strip (Icc (-1 : ℝ × ℝ × ℝ) 1)

/-- A tangle in `ℝ³` given by its band and its core, as two sets. For the models below the band
is the union of two embedded strips in the cube and the core the union of their two core arcs.
See more: Przytycki–Sikora, p. 4, and Przytycki, p. 5, which picture the fragments of links in a
ball.
Differences from the source: the figures draw two thick strands in each picture and name no core.
Here a fragment is recorded together with the core arcs of its strands, because the band alone
does not say that a strand runs through the ball from end to end. A band of a link may reach
into the ball and back (a flap) and still fill the picture's band as a set. The pair is data
only: no clause says that `core ⊆ band` or that the sets lie in the cube. For the models these
facts are checked separately. -/
structure CubeTangle where
  /-- The band: the union of the strands as surfaces. -/
  band : Set (ℝ × ℝ × ℝ)
  /-- The core: the union of the middle lines of the strands. -/
  core : Set (ℝ × ℝ × ℝ)

/-- The tangle swept by two strip maps `f`, `g`: its band is the union of the two images of the
parameter strip, its core the union of the two images of the core line.
See more: Przytycki–Sikora, p. 4 (each picture of Fig. 1 shows two strands).
Differences from the source: the source gives pictures, not maps; the two maps are an encoding.
Nothing is asked of `f`, `g` here (smoothness and disjointness are checked separately for the
models). -/
def CubeTangle.ofStrips (f g : ℝ × ℝ → ℝ × ℝ × ℝ) : CubeTangle where
  band := f '' strip ∪ g '' strip
  core := f '' stripCore ∪ g '' stripCore

/-- The distance `3/8 + t/4` from the axis of a model at transverse parameter `t`: it runs over
`[3/8, 5/8]` for `t ∈ [0, 1]` and is `1/2` on the core line `t = 1/2`. So every band of the models
has half-width `1/8` about a core at distance `1/2` where it is straight, as the library's present
pictures have (`Kauffman.endSeg`: `|y − y₀| ≤ 1/8`, `y₀ = ±1/2`).
Not in the sources: an encoding of the thick strands of Przytycki–Sikora's Fig. 1 (p. 4). -/
def radius (t : ℝ) : ℝ := 3 / 8 + t / 4

/-- The plan of the over-strand of the crossing model: a smooth odd function with
`shift x = -1/2` for `x ≤ -1/2`, `shift x = x` for `|x| ≤ 1/4`, `shift x = 1/2` for `1/2 ≤ x`.
The over-strand has core `y = shift x`: it leaves the south-west end straight, crosses the
centre along the diagonal `y = x` and arrives straight at the north-east end.
Not in the sources: an encoding of the picture `L₊` of Przytycki–Sikora's Fig. 1 (p. 4), turned
a quarter turn about the third axis (see `crossing`). `Real.smoothTransition` is used because the
strand must be straight near the faces and diagonal at the centre, which no analytic function
is. -/
def shift (x : ℝ) : ℝ :=
  x + Real.smoothTransition (4 * x - 1) * (1 / 2 - x) -
    Real.smoothTransition (-4 * x - 1) * (1 / 2 + x)

/-- The height of the over-strand of the crossing model above the plane of the picture: a smooth
function with `lift x = 0` for `3/4 ≤ |x|`, `lift x = 1/2` for `|x| ≤ 1/2`, and `0 < lift x` for
`|x| < 3/4`. The under-strand has height `-lift x`.
See more: Przytycki–Sikora, p. 4, which describes the crossing of the fragments. The heights `±1/2`
are those of the library's present crossing picture at its centre; the profile is an encoding
(the source gives none). -/
def lift (x : ℝ) : ℝ :=
  1 / 2 * (Real.smoothTransition (4 * x + 3) * Real.smoothTransition (3 - 4 * x))

/-- A smooth positive even function with `roundedAbs τ = |τ|` for `3/4 ≤ |τ|`,
`roundedAbs τ = 3/4` for `|τ| ≤ 1/2`, and `max |τ| (1/2) ≤ roundedAbs τ` everywhere.
It shapes the caps of the A-smoothing model: the curve
`τ ↦ ((1 - τ²) / (2 roundedAbs τ), τ / roundedAbs τ)`, `τ ∈ [-1, 1]`, is a smooth arc from
`(0, -1)` to `(0, 1)` that is the straight segment `y = -1` near its first end and `y = 1` near
its last.
The source does not print this function. It encodes the round arcs of the picture `L₀` in
Przytycki–Sikora, Fig. 1 (p. 4). -/
def roundedAbs (τ : ℝ) : ℝ :=
  3 / 4 + Real.smoothTransition (4 * τ - 2) * (τ - 3 / 4) +
    Real.smoothTransition (-4 * τ - 2) * (-τ - 3 / 4)

/-- The over-strand of the crossing model: the band `(x, shift x + w, lift x)`, `x = 2s - 1 ∈
[-1, 1]`, `w = radius t - 1/2 ∈ [-1/8, 1/8]`, from the south-west end segment
`x = -1, |y + 1/2| ≤ 1/8, z = 0` to the north-east end segment `x = 1, |y - 1/2| ≤ 1/8, z = 0`,
raised to height `1/2` over the centre. Its framing is the blackboard framing: the band is a
graph over a strip of the plane of the picture.
Printed (Przytycki–Sikora, p. 4; Przytycki, p. 5): the over-strand of the crossing picture `L₊`.
What differs from the print: coordinates, widths, heights and the straight arrival at the faces
are an encoding (no page prints them); the figure's unbroken strand runs from upper left to lower
right, the encoding is the figure turned a quarter turn about the third axis (see `crossing`). -/
def crossingOver (u : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 * u.1 - 1, shift (2 * u.1 - 1) + (radius u.2 - 1 / 2), lift (2 * u.1 - 1))

/-- The under-strand of the crossing model: the band `(x, -shift x + w, -lift x)`, from the
north-west end segment `x = -1, |y - 1/2| ≤ 1/8, z = 0` to the south-east end segment
`x = 1, |y + 1/2| ≤ 1/8, z = 0`, lowered to height `-1/2` under the centre. As a set it is the
image of the over-strand under the half turn `(x, y, z) ↦ (x, -y, -z)` about the first axis.
Printed (Przytycki–Sikora, p. 4): the under-strand of the crossing picture `L₊`.
What differs from the print: as for `crossingOver`. -/
def crossingUnder (u : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 * u.1 - 1, -shift (2 * u.1 - 1) + (radius u.2 - 1 / 2), -lift (2 * u.1 - 1))

/-- The bottom strand of the B-smoothing model: the flat straight band `(x, -1/2 + w, 0)`,
`|w| ≤ 1/8`, from the south-west end segment to the south-east end segment.
Printed (Przytycki–Sikora, p. 4): the lower arc of the B-smoothing picture.
What differs from the print: the figure draws round arcs; the straight band is an encoding. As a
set, together with `bTop`, it is the library's present `Kauffman.bSmoothingRibbon`. -/
def bBottom (u : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 * u.1 - 1, -1 / 2 + (radius u.2 - 1 / 2), 0)

/-- The top strand of the B-smoothing model: the flat straight band `(x, 1/2 + w, 0)`,
`|w| ≤ 1/8`, from the north-west end segment to the north-east end segment.
Printed (Przytycki–Sikora, p. 4): the upper arc of the B-smoothing picture.
What differs from the print: as for `bBottom`. -/
def bTop (u : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 * u.1 - 1, 1 / 2 + (radius u.2 - 1 / 2), 0)

/-- The left cap of the A-smoothing model: the flat band
`(-1 + r (1 - τ²) / (2 roundedAbs τ), r τ / roundedAbs τ, 0)`, `τ = 2s - 1 ∈ [-1, 1]`,
`r = radius t ∈ [3/8, 5/8]`, from the south-west end segment (`τ = -1`) round to the north-west
end segment (`τ = 1`): the curves `r · k(τ)` about the face point `(-1, 0, 0)`, where `k` is the
arc described at `roundedAbs`. Near the face `x = -1` the cap is the two straight bands
`|y ∓ 1/2| ≤ 1/8`; its core `r = 1/2` passes through `(-2/3, 0, 0)`.
Printed (Przytycki–Sikora, p. 4): the left arc of the picture `L₀`.
What differs from the print: the figure draws a round arc and prints no formula; the shape of
the cap (straight near the face, so that the three models agree there) is an encoding. -/
def aLeft (u : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-1 + radius u.2 * (1 - (2 * u.1 - 1) ^ 2) / (2 * roundedAbs (2 * u.1 - 1)),
    radius u.2 * (2 * u.1 - 1) / roundedAbs (2 * u.1 - 1), 0)

/-- The right cap of the A-smoothing model: the image of the left cap under the reflection
`(x, y, z) ↦ (-x, y, z)` of the plane of the picture, from the south-east end segment (`τ = -1`)
round to the north-east end segment (`τ = 1`).
Printed (Przytycki–Sikora, p. 4): the right arc of the picture `L₀`.
What differs from the print: as for `aLeft`. -/
def aRight (u : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - radius u.2 * (1 - (2 * u.1 - 1) ^ 2) / (2 * roundedAbs (2 * u.1 - 1)),
    radius u.2 * (2 * u.1 - 1) / roundedAbs (2 * u.1 - 1), 0)

/-- The crossing model `L₊`: the over-strand from south-west to north-east over the under-strand
from north-west to south-east, each with its core arc.
Printed (Przytycki–Sikora, p. 4; Przytycki, p. 5): the crossing picture `L₊`.
What differs from the print, each an encoding of the figure and none printed.
(1) The ball `B′` is the cube `[-1, 1]³` with `v₁, v₂, v₃` the coordinate axes, the third towards
the reader (the library's `StandardBall.orientation`).
(2) The figures draw the unbroken strand from upper left to lower right. Here the over-strand
runs from lower left to upper right, as in the library's present picture
`Kauffman.crossingRibbon`: the encoding is the figure turned a quarter turn about `v₃`, which
preserves the orientation, and the two smoothings are turned with it.
(3) The four ends are the end segments of the library's present pictures (`Kauffman.endSW`,
`endNW`, `endSE`, `endNE`: `x = ±1`, `|y ∓ 1/2| ≤ 1/8`, `z = 0`); the strands arrive there
straight and at right angles to the faces, flat in the plane `z = 0`.
(4) The framing is the blackboard framing.
(5) The cores are part of the model (see `CubeTangle`). -/
def crossing : CubeTangle := CubeTangle.ofStrips crossingOver crossingUnder

/-- The A-smoothing model `L₀`: the left cap (south-west to north-west) and the right cap
(south-east to north-east), each with its core arc.
Printed (Kauffman, State models and the Jones polynomial, 1987, p. 396): the printed expression for
the crossing, in which `L₀` carries the coefficient `A`.
Which smoothing this is: the over line of `crossing` runs south-west to north-east; turned
counterclockwise onto the under line (north-west to south-east) it sweeps the north and the south
regions. The A-smoothing joins these two regions, so its strands are the two caps, west and east.
This is the picture `L₀` of Przytycki–Sikora's Fig. 1 (p. 4) and Przytycki's Fig. 2.1 (p. 5),
turned the same quarter turn as `crossing`: there the unbroken strand runs from upper left to lower
right and `L₀` is two arcs one above the other.
What differs from the print: as for `crossing`; the label `L₀` for the A-smoothing is the
coefficient `A` of `L₀` in the printed expression. Bonahon–Wong's figure carries the labels of the
two smoothings the other way round (recorded in this library at `IsVerticalSkeinTripleAt`). -/
def aSmoothing : CubeTangle := CubeTangle.ofStrips aLeft aRight

/-- The B-smoothing model `L∞`: the bottom band (south-west to south-east) and the top band
(north-west to north-east), each with its core arc.
Printed (Kauffman, 1987, p. 396): the page describes the A-smoothing by the regions it joins; the
other smoothing joins the two remaining regions (west and east), so its strands are the two
bands, south and north. It is the picture `L∞` of Przytycki–Sikora's Fig. 1 (p. 4) turned the
same quarter turn as `crossing`.
What differs from the print: as for `crossing` and `aSmoothing`. -/
def bSmoothing : CubeTangle := CubeTangle.ofStrips bBottom bTop

/-- `G` is a smooth isotopy of the cube `[-1, 1]³` that is the identity on a neighbourhood of its
boundary: `(t, p) ↦ G t p` is smooth on `[0, 1] × [-1, 1]³`, `G 0` is the identity of the cube,
every `G t` (`t ∈ [0, 1]`) maps the cube onto itself with a smooth inverse, and there is a single
open set `V` containing the boundary of the cube such that every `G t` fixes every point of `V` in
the cube.
Printed (Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, §1.7.1, p. 28): the
definition of when two tangles in a box are isotopic.
What differs from the print.
(1) The page does not say that the isotopy is smooth, nor whether the boundary is fixed point by
point or on a neighbourhood. Here it is smooth and the identity on a neighbourhood of the
boundary, one neighbourhood for all times: this is what lets the isotopy be carried into a
3-manifold by a smooth chart of a neighbourhood of the cube and extended by the identity to a
smooth isotopy.
(2) The page speaks of tangles whose ends lie on the top and bottom faces of a box, not of the
fragments of a skein relation; the pages on the skein relation (Przytycki–Sikora, p. 4) print no
isotopy.
(3) Only the values of `G` on `[0, 1] × [-1, 1]³` are read. The inverse of each `G t` is asked
smooth on the cube; that the inverses are smooth in `t` as well is not a clause. -/
def IsCubeIsotopy (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => G p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ × ℝ × ℝ) 1) ∧
    (∀ p ∈ Icc (-1 : ℝ × ℝ × ℝ) 1, G 0 p = p) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      MapsTo (G t) (Icc (-1 : ℝ × ℝ × ℝ) 1) (Icc (-1 : ℝ × ℝ × ℝ) 1) ∧
      ∃ H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiffOn ℝ ∞ H (Icc (-1 : ℝ × ℝ × ℝ) 1) ∧
        MapsTo H (Icc (-1 : ℝ × ℝ × ℝ) 1) (Icc (-1 : ℝ × ℝ × ℝ) 1) ∧
        (∀ p ∈ Icc (-1 : ℝ × ℝ × ℝ) 1, H (G t p) = p) ∧
        ∀ p ∈ Icc (-1 : ℝ × ℝ × ℝ) 1, G t (H p) = p) ∧
    ∃ V : Set (ℝ × ℝ × ℝ), IsOpen V ∧ frontier (Icc (-1 : ℝ × ℝ × ℝ) 1) ⊆ V ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ V ∩ Icc (-1 : ℝ × ℝ × ℝ) 1, G t p = p

/-- The tangle `S` is carried onto the tangle `T`, band onto band and core onto core, by the end
`G 1` of a smooth isotopy of the cube that is the identity near its boundary: `S` is `T` up to
isotopy relative to the boundary of the cube.
Printed (Chmutov–Duzhin–Mostovoy, §1.7.1, p. 28): the definition of isotopy of tangles.
What differs from the print: as for `IsCubeIsotopy`; and the print's tangles are curves, here a
tangle is a band with its core and both are carried. The relation is written in one direction
(`S` is the image of `T`); that it is an equivalence relation is not claimed here. -/
def CubeTangle.IsotopicRelBoundary (S T : CubeTangle) : Prop :=
  ∃ G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsCubeIsotopy G ∧ S.band = G 1 '' T.band ∧
    S.core = G 1 '' T.core

end Canon.Skein.ModelTangle
