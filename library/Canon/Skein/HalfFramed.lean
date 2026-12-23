/-
The Kauffman bracket skein module with half-integer framings.
-/
import Canon.Skein.AmbientIsotopyB
import Canon.Skein.Kauffman
import Canon.Skein.TwistedBand

/-!
# The Kauffman bracket skein module with half-integer framings

To treat the thickenings of orientable and of non-orientable surfaces at once, Przytycki lets the
bands of a framed link be Möbius bands as well as annuli; a Möbius band around a curve is a
half-integer framing of it.  For an oriented 3-manifold `M`, a commutative ring `R` and a unit
`Ā` of `R`, with `A = -Ā²`, the skein module is the free `R`-module on the ambient isotopy
classes of such links, the empty one included, divided by three families of relations: the
crossing relation `L₊ = A L₀ + A⁻¹ L∞`, the half-twist relation `L_{1/2} = Ā³ L` and the value
`T₁ = (-A² - A⁻²) ∅` of the trivial framed knot.

The links of a relation agree outside a ball and are given inside it by standard pictures in
`ℝ³`, transported by an orientation-preserving embedding, as for the Kauffman bracket skein
module (`Skein.SkeinModule`).  Two half twists make the full twist of `Skein.IsFramingTwist`,
and `Ā⁶ = -A³` is the factor of the framing relation of that module.

## Main definitions

* `Skein.HalfSkeinModule o R Ā`: the skein module, an `R`-module, with the class
  `Skein.HalfSkeinModule.mk o R Ā L` of a link.

Its ingredients, in the namespace `Skein.HalfSkeinModule`:

* `Link I M`: the finite disjoint unions of embedded annuli and Möbius bands in `M`;
  `LinkClass I M`: their ambient isotopy classes, `L.classOf` being the class of `L`.
* `halfTwistedStrip`: the band along the first axis of `ℝ³` making half a right-handed turn.
* `IsSkeinTriple o L₊ L₀ L∞`, `IsHalfTwist o L L'`, `IsTrivialKnot o T`: the links of the three
  relations.
* `crossingUnit Ā`: the unit `A = -Ā²`; `relators o R Ā`: the generators of the relations.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace HalfSkeinModule

/-- The angle by which the half-twisted strip has turned at the point `t` of its axis: half the
angle of the twisted strip, a smooth nondecreasing function equal to `0` for `t ≤ -1` and to
`π`, a half turn, for `t ≥ 1`. -/
def halfTwistAngle (t : ℝ) : ℝ :=
  twistAngle t / 2

/-- The half-twisted strip: the band of half-width `1/4` along the `x`-axis which makes half a
right-handed turn about the axis between `x = -1` and `x = 1`.  Its cross-section at the point
`t` of the axis is the segment of the flat strip turned about the `x`-axis by the angle
`halfTwistAngle t`, from the `y`-axis towards the `z`-axis.  For `t ≤ -1` it is the cross-section
of the flat strip, and for `t ≥ 1` the same segment turned over. -/
def halfTwistedStrip (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, p.2 / 4 * Real.cos (halfTwistAngle p.1), p.2 / 4 * Real.sin (halfTwistAngle p.1)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- A framed link with half-integer framings in the manifold `M`: a subset of `M` which is the
union of finitely many (possibly zero) pairwise disjoint smoothly embedded closed bands lying in
the interior of `M`, each of them an annulus or a Möbius band (`Skein.IsTwistedBandFamily`).
Such a link is unoriented and its bands are not ordered; the empty set is the empty link. -/
def Link : Type _ :=
  {S : Set M // ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsTwistedBandFamily I b ∧ S = bandSet b}

namespace Link

variable {I M}

instance : SetLike (Link I M) M where
  coe L := L.1
  coe_injective _ _ h := Subtype.ext h

/-- The empty link, the link with no bands, is written `∅`. -/
instance : EmptyCollection (Link I M) where
  emptyCollection :=
    ⟨∅, 0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun x hx => x.1.elim0, fun i => i.elim0⟩, by
        ext x
        simp only [Set.mem_empty_iff_false, bandSet, Set.mem_ofPred_eq, false_iff]
        rintro ⟨i, -⟩
        exact i.elim0⟩

variable (I M) in
/-- Ambient isotopy of framed links with half-integer framings, as an equivalence relation: two
links are related when a smooth isotopy of `M` with compact support, starting at the identity,
carries the one onto the other (`Skein.AmbientIsotopic`). -/
def isotopySetoid : Setoid (Link I M) where
  r L L' := AmbientIsotopic I (L : Set M) (L' : Set M)
  iseqv := ⟨fun _ => AmbientIsotopic.refl _, fun h => h.symm, fun h h' => h.trans h'⟩

end Link

/-- The set of ambient isotopy classes of framed links with half-integer framings in `M`, the
class of the empty link included. -/
def LinkClass : Type _ :=
  Quotient (Link.isotopySetoid I M)

variable {I M}

/-- The ambient isotopy class of a framed link with half-integer framings. -/
def Link.classOf (L : Link I M) : LinkClass I M :=
  Quotient.mk (Link.isotopySetoid I M) L

/-- The links `Lp`, `L0`, `Li` with half-integer framings in the oriented manifold `M` form a
skein triple `(L₊, L₀, L∞)`: there is an oriented coordinate ball `φ` of `M` such that the three
links coincide outside the image of the standard ball, and inside it they are the images of the
standard crossing, of its `0`-smoothing and of its `∞`-smoothing, whose bands lie flat on the
plane of projection away from the crossing.  Moreover the two bands of the crossing are pieces
of bands of `L₊` run through lengthwise: `L₊` is swept out by a family of annuli and Möbius
bands of which the image of the upper band and the image of the lower band are such pieces
(`Skein.IsCrossStrip`). -/
def IsSkeinTriple (o : Manifold.Orientation I M) (Lp L0 Li : Link I M) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧
    (∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsTwistedBandFamily I b ∧ (Lp : Set M) = bandSet b ∧
      IsCrossStrip b φ overStrip ∧ IsCrossStrip b φ underStrip) ∧
    (Lp : Set M) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
    (L0 : Set M) ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
    (Li : Set M) ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
    (Lp : Set M) \ φ '' standardBall = (L0 : Set M) \ φ '' standardBall ∧
    (Lp : Set M) \ φ '' standardBall = (Li : Set M) \ φ '' standardBall

/-- The link `L'` is obtained from the link `L` by inserting one positive half twist into a
band: there is an oriented coordinate ball `φ` of `M` such that the two links coincide outside
the image of the standard ball, inside it `L` is the image of the flat strip and `L'` the image
of the half-twisted strip, and the flat strip is a piece of a band of `L` run through
lengthwise. -/
def IsHalfTwist (o : Manifold.Orientation I M) (L L' : Link I M) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧
    (∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsTwistedBandFamily I b ∧ (L : Set M) = bandSet b ∧
      IsCrossStrip b φ flatStrip) ∧
    (L : Set M) ∩ φ '' standardBall = φ '' (flatStrip '' stripDomain ∩ standardBall) ∧
    (L' : Set M) ∩ φ '' standardBall = φ '' (halfTwistedStrip '' stripDomain ∩ standardBall) ∧
    (L : Set M) \ φ '' standardBall = (L' : Set M) \ φ '' standardBall

/-- The link `T` is a trivial framed knot of the oriented manifold `M`: it is the image of the
standard flat annulus, the points of the plane `z = 0` of `ℝ³` at distance between `1` and `2`
from the origin, under an oriented coordinate ball of `M`.  So it is one annulus, around an
unknotted circle in a coordinate ball, flat on a disc that the circle bounds there. -/
def IsTrivialKnot (o : Manifold.Orientation I M) (T : Link I M) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧ (T : Set M) = φ '' standardAnnulus

/-- The parameter `A = -Ā²` of the crossing relation, a unit, for the chosen unit `Ā`, which is
then a square root of `-A`. -/
def crossingUnit {R : Type*} [CommRing R] (Ab : Rˣ) : Rˣ :=
  -(Ab * Ab)

/-- The generators of the submodule of relations in the free module on the ambient isotopy
classes of links with half-integer framings, with `A = -Ā²`: the elements
`L₊ - A L₀ - A⁻¹ L∞` for skein triples, the elements `L_{1/2} - Ā³ L` for a link `L` and the
link `L_{1/2}` obtained from it by a positive half twist of a band, and the elements
`T₁ - (-A² - A⁻²) ∅` for trivial framed knots `T₁`. -/
def relators (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (Ab : Rˣ) :
    Set (LinkClass I M →₀ R) :=
  {x | ∃ Lp L0 Li : Link I M, IsSkeinTriple o Lp L0 Li ∧
      x = Finsupp.single Lp.classOf 1 - (crossingUnit Ab : R) • Finsupp.single L0.classOf 1 -
        (((crossingUnit Ab)⁻¹ : Rˣ) : R) • Finsupp.single Li.classOf 1} ∪
    {x | ∃ L L' : Link I M, IsHalfTwist o L L' ∧
      x = Finsupp.single L'.classOf 1 -
        ((Ab : R) * (Ab : R) * (Ab : R)) • Finsupp.single L.classOf 1} ∪
    {x | ∃ T : Link I M, IsTrivialKnot o T ∧
      x = Finsupp.single T.classOf 1 -
        (-((crossingUnit Ab : R) * (crossingUnit Ab : R)) -
            (((crossingUnit Ab)⁻¹ : Rˣ) : R) * (((crossingUnit Ab)⁻¹ : Rˣ) : R)) •
          Finsupp.single (∅ : Link I M).classOf 1}

end HalfSkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- The Kauffman bracket skein module with half-integer framings of the oriented manifold `M`
over the commutative ring `R` at the unit `Ā`, with `A = -Ā²`: the free `R`-module on the
ambient isotopy classes of the finite disjoint unions of embedded annuli and Möbius bands in
`M`, the empty one included, divided by the submodule generated by three families of elements:
`L₊ - A L₀ - A⁻¹ L∞`, one for each skein triple, the bands lying flat on the plane of projection;
`L_{1/2} - Ā³ L`, one for each link `L` and each link `L_{1/2}` obtained from it by inserting one
positive half twist into a band; and `T₁ - (-A² - A⁻²) ∅`, one for each trivial framed knot `T₁`.

See more: przytycki-fundamentals-kbsm p.11
See more: przytycki-skein-modules-handbook p.28
See more: przytycki-fundamentals-kbsm p.11
See more: przytycki-skein-modules-handbook p.28
Convention: `Ā = √-A` is the given unit and `A = -Ā²`; in the crossing the strand along the first axis passes over the strand along the second, and the 0-smoothing, with coefficient `A`, joins each end of the upper strand to the end of the lower strand next clockwise; a positive half twist is half a right-handed turn, two of them making the twist of the framing relation `L⁽¹⁾ = -A³ L`; the relation of the trivial knot is imposed for every trivial framed knot; no relations unless the dimension is 3.
-/
def HalfSkeinModule (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (Ab : Rˣ) :
    Type _ :=
  (HalfSkeinModule.LinkClass I M →₀ R) ⧸ Submodule.span R (HalfSkeinModule.relators o R Ab)
deriving AddCommGroup, Module R

namespace HalfSkeinModule

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (Ab : Rˣ)

/-- The class of a link with half-integer framings in the skein module: the image of the basis
element of its ambient isotopy class.

See more: przytycki-fundamentals-kbsm p.11
See more: przytycki-skein-modules-handbook p.28 -/
def mk (L : Link I M) : HalfSkeinModule o R Ab :=
  Submodule.Quotient.mk (Finsupp.single L.classOf 1)

end HalfSkeinModule

end Skein
