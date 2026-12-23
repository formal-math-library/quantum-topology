/-
The Kauffman skein module of an oriented 3-manifold.
-/
import Canon.Skein.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Kauffman skein module

For an oriented 3-manifold `M`, a commutative ring `R` and units `a`, `x` of `R`, the Kauffman
skein module is the free `R`-module on the isotopy classes of unoriented framed links in `M`,
the empty link included, divided by three families of relations: the Kauffman skein relation
`L₊ + L₋ = x (L₀ + L∞)`, the framing relation `L⁽¹⁾ = a L` and the empty-link relation
`x T₁ = (a + a⁻¹ - x) ∅`, which ties the trivial framed knot `T₁` to the empty link.  It is the
skein module behind the two-variable Kauffman polynomial of links.  The first two relations
never involve the empty link: without the third the classes of the empty link and of the
trivial framed knot are independent.

The module is formed in two steps: `Skein.KauffmanLinkModule` is the quotient of the free module
by the first two relations, and the Kauffman skein module is that module reduced by the third:
its quotient by the submodule spanned by the empty-link relations.  The class of a framed link
in the reduced module is `kauffmanSkeinModule.toReduced`.

The relation `L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` removing a trivial component is, for the empty
link `L`, the empty-link relation.  For the other links it is not among the relations of the
module; the elements `[L ⊔ T₁] - ((a + a⁻¹) x⁻¹ - 1) [L]` span the submodule
`Skein.KauffmanSkeinModule.trivialComponentRelations`, which is zero when a trivial component
can be removed from every link, as in the 3-sphere.

The links of a relation agree outside a ball and are given inside it by standard pictures in
`ℝ³`, transported by an orientation-preserving embedding, as for the Kauffman bracket skein
module.

## Main definitions

* `Skein.IsKauffmanQuadruple o L₊ L₋ L₀ L∞`: four framed links forming a Kauffman quadruple.
* `Skein.IsFramingTwist o L L'`: `L'` is `L` with one positive twist of the framing.
* `Skein.IsTrivialKnot o T`: `T` is a trivial framed knot.
* `Skein.KauffmanLinkModule o R a x`: the module of the skein and framing relations, with the
  class `Skein.KauffmanLinkModule.mk o R a x L` of a framed link and the submodule
  `Skein.KauffmanLinkModule.emptyLinkRelations o R a x` of the empty-link relations.
* `Skein.KauffmanSkeinModule o R a x`: the Kauffman skein module, an `R`-module.
* `kauffmanSkeinModule.toReduced o R a x L`: the class of the framed link `L` in the Kauffman
  skein module.
* `Skein.KauffmanSkeinModule.trivialComponentRelations o R a x`: the submodule of the relations
  removing a trivial component.
* `Skein.IsKauffmanPolynomial o a x F`: `F` is the Kauffman polynomial of framed links.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The standard crossing with the other strand on top: two bands of half-width `1/4` in `ℝ³`,
the lower one along the `x`-axis at height `z = -hill x` and the upper one along the `y`-axis at
height `z = hill y`.  It is the standard crossing turned by a quarter turn about the `z`-axis. -/
def oppositeCrossingTangle : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 1| ≤ 1 / 4 ∧ p 2 = -hill (p 0)} ∪ {p | |p 0| ≤ 1 / 4 ∧ p 2 = hill (p 1)}

/-- The upper band of the crossing with the other strand on top, parametrised lengthwise:
`oppositeOverStrip (t, s)` is the point `(s / 4, t, hill t)`.  The first variable `t` runs along
the band, and the second variable `s`, in `[-1, 1]`, runs across it. -/
def oppositeOverStrip (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.2 / 4, p.1, hill p.1]

/-- The lower band of the crossing with the other strand on top, parametrised lengthwise:
`oppositeUnderStrip (t, s)` is the point `(t, s / 4, -hill t)`.  The first variable `t` runs along
the band, and the second variable `s`, in `[-1, 1]`, runs across it. -/
def oppositeUnderStrip (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, p.2 / 4, -hill p.1]

/-- The angle by which the twisted strip has turned at the point `t` of its axis: a smooth
nondecreasing function equal to `0` for `t ≤ -1` and to `2π`, a full turn, for `t ≥ 1`. -/
def twistAngle (t : ℝ) : ℝ :=
  2 * Real.pi * Real.smoothTransition ((t + 1) / 2)

/-- The flat strip: the band of half-width `1/4` along the `x`-axis in the plane `z = 0`,
parametrised by `t` along the band and `s ∈ [-1, 1]` across it. -/
def flatStrip (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1, q.2 / 4, 0]

/-- The twisted strip: the band of half-width `1/4` along the `x`-axis which makes one full
right-handed turn about the axis between `x = -1` and `x = 1` and agrees with the flat strip
elsewhere.  Its cross-section at the point `t` of the axis is the segment of the flat strip
turned about the `x`-axis by the angle `twistAngle t`, from the `y`-axis towards the `z`-axis. -/
def twistedStrip (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1, q.2 / 4 * Real.cos (twistAngle q.1), q.2 / 4 * Real.sin (twistAngle q.1)]

/-- The part of the parameter plane that sweeps out a band: all `(t, s)` with `|s| ≤ 1`. -/
def stripDomain : Set (ℝ × ℝ) :=
  {q | |q.2| ≤ 1}

/-- The flat ring: the band of half-width `1/2` around the circle of radius `3/2` about the
origin in the plane `z = 0`, parametrised by the angle `θ` along the band and `s ∈ [-1, 1]`
across it: `flatRing (θ, s)` is the point at the angle `θ` of the circle of radius `3/2 + s/2`
in that plane.  Over the strip `|s| ≤ 1` it sweeps out the points of the plane at distance
between `1` and `2` from the origin, each cross-section being a radial segment. -/
def flatRing (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(3 / 2 + q.2 / 2) * Real.cos q.1, (3 / 2 + q.2 / 2) * Real.sin q.1, 0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The framed links `Lp`, `Lm`, `L0`, `Li` in the oriented manifold `M` form a Kauffman
quadruple `(L₊, L₋, L₀, L∞)`: there is an oriented coordinate ball `φ` of `M` such that the four
links coincide outside the image of the standard ball, and inside it they are the images of the
standard crossing, of the crossing with the other strand on top, of the `0`-smoothing and of the
`∞`-smoothing.  Moreover the two bands of each crossing are pieces of bands of the link run
through lengthwise: `Lp` is swept out by a family of annuli of which the images of the upper and
of the lower band of the standard crossing are such pieces, and likewise `Lm` for the two bands
of the crossing with the other strand on top.  So it is the links themselves which cross inside
the ball, and not tongues sent through it by their bands.

See more: przytycki-skein-modules-handbook p.39
Convention: the links are unoriented: a quarter turn of the picture exchanges `L₊` with `L₋` and `L₀` with `L∞` and fixes the relation. In `L₊` the strand along the first axis is on top, and `L₀` joins each of its ends to the next end clockwise. Each crossing strand is a lengthwise piece of a band.
-/
def IsKauffmanQuadruple (o : Manifold.Orientation I M) (Lp Lm L0 Li : FramedLink I M) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧
    (∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ (Lp : Set M) = bandSet b ∧
      IsCrossStrip b φ overStrip ∧ IsCrossStrip b φ underStrip) ∧
    (∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ (Lm : Set M) = bandSet b ∧
      IsCrossStrip b φ oppositeOverStrip ∧ IsCrossStrip b φ oppositeUnderStrip) ∧
    (Lp : Set M) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
    (Lm : Set M) ∩ φ '' standardBall = φ '' (oppositeCrossingTangle ∩ standardBall) ∧
    (L0 : Set M) ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
    (Li : Set M) ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
    (Lp : Set M) \ φ '' standardBall = (Lm : Set M) \ φ '' standardBall ∧
    (Lp : Set M) \ φ '' standardBall = (L0 : Set M) \ φ '' standardBall ∧
    (Lp : Set M) \ φ '' standardBall = (Li : Set M) \ φ '' standardBall

/-- The framed link `L'` is obtained from the framed link `L` by one positive twist of the
framing: there is an oriented coordinate ball `φ` of `M` such that the two links coincide outside
the image of the standard ball, inside it `L` is the image of the flat strip and `L'` the image
of the twisted strip, and the flat strip is a piece of a band of `L` run through lengthwise.

See more: przytycki-skein-modules-handbook p.8
Convention: a positive twist is one full right-handed turn of the band about its core, for the orientation of the manifold; it adds `1` to the linking number of the core with an edge of the band. The twist is made on a lengthwise piece of a band of the link.
-/
def IsFramingTwist (o : Manifold.Orientation I M) (L L' : FramedLink I M) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧
    (∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ (L : Set M) = bandSet b ∧
      IsCrossStrip b φ flatStrip) ∧
    (L : Set M) ∩ φ '' standardBall = φ '' (flatStrip '' stripDomain ∩ standardBall) ∧
    (L' : Set M) ∩ φ '' standardBall = φ '' (twistedStrip '' stripDomain ∩ standardBall) ∧
    (L : Set M) \ φ '' standardBall = (L' : Set M) \ φ '' standardBall

/-- The framed link `T` is a trivial framed knot in the oriented manifold `M`: it is the image of
the flat ring, the band between the circles of radius `1` and `2` in the plane `z = 0` of `ℝ³`,
under an oriented coordinate ball of `M`.  So it is an unknotted circle in a coordinate ball,
with the framing given by a flat disc that it bounds there.

See more: przytycki-skein-modules-handbook p.39
Convention: the trivial framed knot `T₁` is an unknotted circle in an oriented coordinate ball, framed by a flat disc that it bounds there (its blackboard framing, the zero framing); the ball is a coordinate cube.
-/
def IsTrivialKnot (o : Manifold.Orientation I M) (T : FramedLink I M) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧
    (T : Set M) = φ '' (flatRing '' stripDomain)

/-- The generators of the submodule of Kauffman skein relations in the free module on isotopy
classes of framed links: the elements `L₊ + L₋ - x (L₀ + L∞)` for Kauffman quadruples, and the
elements `L⁽¹⁾ - a L` for a framed link `L` and the link `L⁽¹⁾` obtained from it by a positive
twist of the framing. -/
def kauffmanRelators (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (a x : Rˣ) :
    Set (LinkClass I M →₀ R) :=
  {r | ∃ Lp Lm L0 Li : FramedLink I M, IsKauffmanQuadruple o Lp Lm L0 Li ∧
      r = Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) Lp) 1 +
        Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) Lm) 1 -
        (x : R) • (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L0) 1 +
          Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) Li) 1)} ∪
    {r | ∃ L L' : FramedLink I M, IsFramingTwist o L L' ∧
      r = Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L') 1 -
        (a : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1}

/-- The module of the skein and framing relations of the oriented manifold `M` over the
commutative ring `R` at the units `a` and `x`: the free `R`-module on the isotopy classes of
unoriented framed links in `M`, the empty link included, divided by the submodule generated by
the expressions `L₊ + L₋ - x (L₀ + L∞)`, one for each Kauffman quadruple, and `L⁽¹⁾ - a L`, one
for each framed link `L` and each link `L⁽¹⁾` obtained from it by a positive twist of the
framing.  The Kauffman skein module is its quotient by the empty-link relations. -/
def KauffmanLinkModule (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (a x : Rˣ) :
    Type _ :=
  (LinkClass I M →₀ R) ⧸ Submodule.span R (kauffmanRelators o R a x)
deriving AddCommGroup, Module R

namespace KauffmanLinkModule

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (a x : Rˣ)

/-- The class of a framed link in the module of the skein and framing relations. -/
def mk (L : FramedLink I M) : KauffmanLinkModule o R a x :=
  Submodule.Quotient.mk (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1)

/-- The empty-link relations, in the module of the skein and framing relations: the submodule
spanned by the elements `(a + a⁻¹ - x) [∅] - x [T₁]`, one for each trivial framed knot `T₁`. -/
def emptyLinkRelations [T2Space M] : Submodule R (KauffmanLinkModule o R a x) :=
  Submodule.span R {r | ∃ T : FramedLink I M, IsTrivialKnot o T ∧
    r = ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • mk o R a x ∅ - (x : R) • mk o R a x T}

end KauffmanLinkModule

/-- The Kauffman skein module of the oriented manifold `M` over the commutative ring `R` at the
units `a` and `x`: the free `R`-module on the isotopy classes of unoriented framed links in `M`,
the empty link included, divided by the submodule generated by three families of elements:
`L₊ + L₋ - x (L₀ + L∞)`, one for each Kauffman quadruple; `L⁽¹⁾ - a L`, one for each framed link
`L` and each link `L⁽¹⁾` obtained from it by a positive twist of the framing; and
`(a + a⁻¹ - x) ∅ - x T₁`, one for each trivial framed knot `T₁`.  The first two are divided out
in `Skein.KauffmanLinkModule`, and the module is the quotient of that module by the submodule
spanned by the third.  The manifold may have any dimension; the pictures of the relations are in
`ℝ³`, so that there are no relations unless the dimension is three.

See more: przytycki-skein-modules-handbook p.39
See more: ohtsuki-problems-invariants p.76
See more: przytycki-skein-modules-handbook p.39
Convention: any commutative ring `R` with units `a`, `x`, the source's ring being `ℤ[a^{±1}, x^{±1}]`; the empty-link relation is imposed for every trivial framed knot `T₁`; there are no relations in dimensions other than 3.
-/
def KauffmanSkeinModule [T2Space M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
    (a x : Rˣ) :
    Type _ :=
  KauffmanLinkModule o R a x ⧸ KauffmanLinkModule.emptyLinkRelations o R a x
deriving AddCommGroup, Module R

/-- The class `[L]` of the framed link `L` in the Kauffman skein module: the image of the basis
element of the isotopy class of `L` under the quotient of the free module on the isotopy classes
of framed links by the skein and framing relations, reduced by the empty-link relations.
Isotopic framed links have the same class, and the classes of the framed links span the module.

See more: przytycki-skein-modules-handbook p.39
See more: ohtsuki-problems-invariants p.76
-/
def _root_.kauffmanSkeinModule.toReduced [T2Space M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
    (a x : Rˣ) (L : FramedLink I M) : KauffmanSkeinModule o R a x :=
  Submodule.Quotient.mk (KauffmanLinkModule.mk o R a x L)

namespace KauffmanSkeinModule

open kauffmanSkeinModule (toReduced)

variable [T2Space M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (a x : Rˣ)

/-- The relations removing a trivial component, in the Kauffman skein module: the submodule
spanned by the elements `[L ⊔ T₁] - δ [L]`, where `δ = (a + a⁻¹) x⁻¹ - 1` is the factor by which
the class of the empty link is multiplied to give that of `T₁`, one for each framed link `L`, the
empty link included, and each union `L ⊔ T₁` of `L` with a trivial framed knot in a coordinate
ball that misses `L`.  A trivial component can be removed from every framed link at the cost of
the factor `δ` exactly when this submodule is zero, as it is in the 3-sphere, and the quotient of
the module by it is the module of the isotopy classes of framed links modulo the skein relation,
the framing relation and the relation `L ⊔ T₁ = δ L` for every `L`.

See more: przytycki-skein-modules-handbook p.39
See more: cdm-vassiliev-book p.63
Convention: the relators of `L ⊔ T₁ = ((a + a⁻¹)/x - 1) L` for every framed link `L`, in the module of `L₊ + L₋ = x (L₀ + L∞)` and `L⁽¹⁾ = a L`; for the empty link it is the handbook's value `T₁ = ((a + a⁻¹ - x)/x) ∅`, and for links in the 3-sphere the split union formula (3) of Exercise 2.7.9.
-/
def trivialComponentRelations : Submodule R (KauffmanSkeinModule o R a x) :=
  Submodule.span R {r | ∃ L L' : FramedLink I M, IsTrivialUnion o L L' ∧
    r = toReduced o R a x L' -
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • toReduced o R a x L}

end KauffmanSkeinModule

/-- The function `F` on framed links in the oriented manifold `M`, with values in the commutative
ring `R`, is the Kauffman polynomial at the units `a` and `x`, in its form for framed links:
isotopic framed links have the same value; a trivial framed knot has the value `1`; a positive
twist of the framing multiplies the value by `a`; and for every Kauffman quadruple
`F L₊ + F L₋ = x (F L₀ + F L∞)`.

See more: cdm-vassiliev-book p.59
Convention: the polynomial in its form for framed links: a diagram with its blackboard framing is a framed link, regular isotopy is isotopy of framed links, a positive curl is a positive twist of the framing; any commutative ring with units `a`, `x`; the empty link is not constrained.
-/
def IsKauffmanPolynomial (o : Manifold.Orientation I M) {R : Type*} [CommRing R] (a x : Rˣ)
    (F : FramedLink I M → R) : Prop :=
  (∀ L L' : FramedLink I M, L.IsotopicB L' → F L = F L') ∧
  (∀ T : FramedLink I M, IsTrivialKnot o T → F T = 1) ∧
  (∀ L L' : FramedLink I M, IsFramingTwist o L L' → F L' = (a : R) * F L) ∧
  ∀ Lp Lm L0 Li : FramedLink I M, IsKauffmanQuadruple o Lp Lm L0 Li →
    F Lp + F Lm = (x : R) * (F L0 + F Li)

end Skein
