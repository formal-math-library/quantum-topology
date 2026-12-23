/-
The Kauffman bracket skein module of an oriented 3-manifold.
-/
import Canon.Skein.FramedLink
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The Kauffman bracket skein module

For an oriented 3-manifold `M`, a commutative ring `R` and a unit `A` of `R`, the Kauffman
bracket skein module is the free `R`-module on the isotopy classes of framed links in `M`
divided by the skein relation `L₊ = A L₀ + A⁻¹ L∞` and the relation
`L ⊔ O = -(A² + A⁻²) L` removing a trivial component.

The three links of a skein relation agree outside a ball and are given inside it by three
standard pictures in `ℝ³`, transported by an orientation-preserving embedding.

## Main definitions

* `Skein.crossingTangle`, `Skein.zeroSmoothing`, `Skein.inftySmoothing`: the standard crossing
  and its two smoothings, as subsets of `ℝ³`; `Skein.overStrip`, `Skein.underStrip`: the two
  bands of the standard crossing, parametrised lengthwise.
* `Skein.IsOrientedBall o φ`: `φ` is an orientation-preserving smooth map of `ℝ³` to `M` which
  embeds the standard ball.
* `Skein.IsCrossStrip b φ σ`: the band `σ` of a standard picture is, through `φ`, a lengthwise
  piece of one of the bands `b i`.
* `Skein.IsSkeinTriple o L₊ L₀ L∞`: three framed links forming a skein triple.
* `Skein.IsTrivialUnion o L L'`: `L'` is `L` together with a trivial framed knot.
* `Skein.skeinSubmodule o R A`: the submodule of skein relations.
* `Skein.SkeinModule o R A`: the Kauffman bracket skein module, an `R`-module.
* `Skein.SkeinModule.mk o R A L`: the class of the framed link `L`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- A smooth even function equal to `|u|` for `u² ≥ 2` and at least `1` everywhere: the graph of
`|u|` with its corner rounded off. -/
def smoothAbs (u : ℝ) : ℝ :=
  Real.sqrt (u * u + Real.smoothTransition (2 - u * u))

/-- A smooth hill: a function with values in `[0, 1]`, positive exactly for `x² < 1` and equal to
`1` at `0`.  It gives the height at which the strands of the standard crossing pass each
other. -/
def hill (x : ℝ) : ℝ :=
  Real.smoothTransition (1 - x * x)

/-- The standard crossing in `ℝ³`, with coordinates `(x, y, z) = (p 0, p 1, p 2)`: two bands of
half-width `1/4`.  The upper band runs along the `x`-axis at height `z = hill x`; the lower band
runs along the `y`-axis at height `z = -hill y`.  Where `x² ≥ 1`, respectively `y² ≥ 1`, the
band lies in the plane `z = 0`. -/
def crossingTangle : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 1| ≤ 1 / 4 ∧ p 2 = hill (p 0)} ∪ {p | |p 0| ≤ 1 / 4 ∧ p 2 = -hill (p 1)}

/-- The upper band of the standard crossing, parametrised lengthwise: `overStrip (t, s)` is the
point `(t, s / 4, hill t)`.  The first variable `t` runs along the band, and the second variable
`s`, in `[-1, 1]`, runs across it. -/
def overStrip (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, p.2 / 4, hill p.1]

/-- The lower band of the standard crossing, parametrised lengthwise: `underStrip (t, s)` is the
point `(s / 4, t, -hill t)`.  The first variable `t` runs along the band, and the second variable
`s`, in `[-1, 1]`, runs across it. -/
def underStrip (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.2 / 4, p.1, -hill p.1]

/-- The standard `0`-smoothing of the standard crossing: two bands in the plane `z = 0`, around
the arcs `y - x = smoothAbs (x + y)` and `y - x = -smoothAbs (x + y)`.  The first arc joins the
negative `x`-axis to the positive `y`-axis, the second joins the negative `y`-axis to the
positive `x`-axis.  Where `(x + y)² ≥ 2` these are the bands of half-width `1/4` around the
coordinate axes. -/
def zeroSmoothing : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ |(|p 1 - p 0|) - smoothAbs (p 0 + p 1)| ≤ 1 / 2}

/-- The standard `∞`-smoothing of the standard crossing: two bands in the plane `z = 0`, around
the arcs `x + y = smoothAbs (y - x)` and `x + y = -smoothAbs (y - x)`.  The first arc joins the
positive `x`-axis to the positive `y`-axis, the second joins the negative `x`-axis to the
negative `y`-axis.  Where `(y - x)² ≥ 2` these are the bands of half-width `1/4` around the
coordinate axes. -/
def inftySmoothing : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ |(|p 0 + p 1|) - smoothAbs (p 1 - p 0)| ≤ 1 / 2}

/-- The standard flat annulus in `ℝ³`: the points of the plane `z = 0` at distance between `1`
and `2` from the origin. -/
def standardAnnulus : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ 1 ≤ p 0 * p 0 + p 1 * p 1 ∧ p 0 * p 0 + p 1 * p 1 ≤ 4}

/-- The standard ball of `ℝ³`: the closed cube of the points all of whose coordinates lie in
`[-3, 3]`, which is the closed ball of radius `3` about the origin for the maximum norm.  It
contains the part of the standard pictures where they differ, and the standard flat annulus; the
two bands of the standard crossing meet it in the rectangles `overStrip '' ([-3, 3] × [-1, 1])`
and `underStrip '' ([-3, 3] × [-1, 1])`. -/
def standardBall : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ k, |p k| ≤ 3}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The map `φ : ℝ³ → M` parametrises an oriented coordinate ball of the oriented manifold `M`:
it is smooth, at every point its differential is a linear isomorphism carrying the standard
orientation of `ℝ³` (`Manifold.Orientation.euclidean 3`) to the orientation of `M`, and it is
injective on the standard ball.  The image of the standard ball is then a smoothly embedded
closed cube, a closed ball with corners, in the interior of `M`. -/
def IsOrientedBall (o : Manifold.Orientation I M) (φ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ ∧
    (Manifold.Orientation.euclidean 3).Preserves o φ ∧ Set.InjOn φ standardBall

/-- The band `σ : ℝ × ℝ → ℝ³` of a standard picture, seen in `M` through the map `φ`, is a piece
of one of the bands `b i`, run through lengthwise: for some index `i`, some `t₀`, some speed
`c ≠ 0` and some sign `e`, the point `φ (σ (t, s))` is the point `b i (t₀ + c * t, e * s)` of
the `i`-th band, for all `t` in `[-3, 3]` and all `s` in `[-1, 1]`.  So the cross-sections of
`σ` are cross-sections of the band `b i`, and its two long edges lie on the two edges of
`b i`. -/
def IsCrossStrip {n : ℕ} (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M)
    (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (i : Fin n) (t₀ c e : ℝ), c ≠ 0 ∧ |e| = 1 ∧
    ∀ t ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1, b i (t₀ + c * t, e * s) = φ (σ (t, s))

/-- The framed links `Lp`, `L0`, `Li` in the oriented manifold `M` form a skein triple
`(L₊, L₀, L∞)`: there is an oriented coordinate ball `φ` of `M` such that the three links coincide
outside the image of the standard ball, and inside it they are the images of the standard
crossing, of its `0`-smoothing and of its `∞`-smoothing.  Moreover the two bands of the crossing
are pieces of bands of `L₊` run through lengthwise: `L₊` is swept out by a family of annuli `b`
of which the image of the upper band and the image of the lower band are such pieces
(`Skein.IsCrossStrip`).  This says that it is the link `L₊` itself which crosses inside the ball,
and excludes an annulus of `L₊` that only sends a tongue through the ball from its side.

See more: przytycki-fundamentals-kbsm p.5
See more: frohman-gelca-torus p.2
Convention: the strand along the first axis passes over the strand along the second, seen from positive third coordinate; the 0-smoothing joins each end of the upper strand to the end of the lower strand next clockwise, the ∞-smoothing to the other; the ball is a coordinate cube. -/
def IsSkeinTriple (o : Manifold.Orientation I M) (Lp L0 Li : FramedLink I M) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧
    (∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ (Lp : Set M) = bandSet b ∧
      IsCrossStrip b φ overStrip ∧ IsCrossStrip b φ underStrip) ∧
    (Lp : Set M) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
    (L0 : Set M) ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
    (Li : Set M) ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
    (Lp : Set M) \ φ '' standardBall = (L0 : Set M) \ φ '' standardBall ∧
    (Lp : Set M) \ φ '' standardBall = (Li : Set M) \ φ '' standardBall

/-- The framed link `L'` is the disjoint union of the framed link `L` and a trivial framed knot:
there is an oriented coordinate ball `φ` of `M` such that the image of the standard ball misses
`L`, and `L'` is the union of `L` and the image of the standard flat annulus. -/
def IsTrivialUnion (o : Manifold.Orientation I M) (L L' : FramedLink I M) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧
    Disjoint (φ '' standardBall) (L : Set M) ∧
    (L' : Set M) = (L : Set M) ∪ φ '' standardAnnulus

/-- The generators of the submodule of skein relations in the free module on isotopy classes of
framed links: the elements `L₊ - A L₀ - A⁻¹ L∞` for skein triples, and the elements
`L ⊔ O + (A² + A⁻²) L` for a framed link `L` and its union `L ⊔ O` with a trivial framed knot. -/
def skeinRelators (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) :
    Set (LinkClass I M →₀ R) :=
  {x | ∃ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li ∧
      x = Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) Lp) 1 -
        (A : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L0) 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) Li) 1} ∪
    {x | ∃ L L' : FramedLink I M, IsTrivialUnion o L L' ∧
      x = Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L') 1 +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1}

/-- The submodule of skein relations in the free `R`-module on the isotopy classes of framed
links of the oriented manifold `M`: the submodule generated by the skein expressions
`L₊ - A L₀ - A⁻¹ L∞`, one for each skein triple, and `L ⊔ O + (A² + A⁻²) L`, one for each framed
link `L` and each union of `L` with a trivial framed knot.

See more: przytycki-fundamentals-kbsm p.4
See more: przytycki-fundamentals-kbsm p.5 -/
def skeinSubmodule (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) :
    Submodule R (LinkClass I M →₀ R) :=
  Submodule.span R (skeinRelators o R A)

/-- The Kauffman bracket skein module of the oriented manifold `M` over the commutative ring `R`
at the unit `A`: the free `R`-module on the isotopy classes of unoriented framed links in `M`,
the empty link included, divided by the submodule of skein relations, which is generated by the
skein expressions `L₊ - A L₀ - A⁻¹ L∞`, one for each skein triple, and `L ⊔ O + (A² + A⁻²) L`,
one for each framed link `L` and each union of `L` with a trivial framed knot.

See more: przytycki-fundamentals-kbsm p.4
See more: przytycki-fundamentals-kbsm p.5
See more: frohman-gelca-torus p.2
Convention: the manifold is any oriented smooth manifold in Mathlib's sense, with or without boundary, and framed links lie in its interior; oriented coordinate balls, hence skein triples and trivial framed knots, exist only in dimension three. -/
def SkeinModule (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  (LinkClass I M →₀ R) ⧸ skeinSubmodule o R A
deriving AddCommGroup, Module R

namespace SkeinModule

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a framed link in the Kauffman bracket skein module.

See more: przytycki-fundamentals-kbsm p.5 -/
def mk (L : FramedLink I M) : SkeinModule o R A :=
  Submodule.Quotient.mk (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1)

end SkeinModule

end Skein
