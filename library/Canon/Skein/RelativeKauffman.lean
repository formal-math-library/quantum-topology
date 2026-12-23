/-
The relative Kauffman skein module of an oriented 3-manifold with framed points on its boundary.
-/
import Canon.Skein.Kauffman
import Canon.Skein.Relative

/-!
# The relative Kauffman skein module

Let `M` be an oriented 3-manifold with framed points on its boundary.  The relative Kauffman
skein module is the free module on the isotopy classes of relative framed links, that is, of
framed links some of whose components are arcs ending on the framed points, divided by the
Kauffman skein relation `L₊ + L₋ = x (L₀ + L∞)`, the framing relation `L⁽¹⁾ = a L` and, when
there are no framed points, the relation `x T₁ = (a + a⁻¹ - x) ∅` between the trivial framed knot
and the empty link.

A band of a relative framed link may run through each of its two end intervals in either direction.
The framed points may also be given with directions which the bands respect
(`Skein.IsDirectedRelLink`), as those of the tangles drawn in a square do.  The links with this
property have a module of their own.  For the cylinder `D² × I`, seen as a cube with `n` framed
points on its top and `n` on its bottom, this module is an algebra, the product of two tangles being
the first stacked on the second: the Birman–Murakami–Wenzl algebra.

As for the relative Kauffman bracket skein module, the manifold is given as a region `N` of a
manifold `W`, and the links of a relation agree outside a ball in the interior of `N`, in which
they are the standard pictures of the Kauffman skein module.

## Main definitions

* `Skein.IsRelKauffmanQuadruple o N ξ L₊ L₋ L₀ L∞`: a Kauffman quadruple of relative framed links.
* `Skein.IsRelFramingTwist o N ξ L L'`: `L'` is `L` with one positive twist of the framing.
* `Skein.RelLinkOf I N ξ directed`, `Skein.RelLinkClassOf I N ξ directed`: the type of relative
  framed links, which respect the directions of the framed points if `directed` holds, and the type
  of their isotopy classes.
* `Skein.RelKauffmanSkeinModule.trivialComponentRelations o N ξ R a x directed`: the relations
  between the trivial framed knots and the empty link.
* `Skein.RelKauffmanSkeinModule o N ξ R a x directed`: the relative Kauffman skein module, an
  `R`-module.  By default the framed points have no directions.
* `Skein.RelKauffmanSkeinModule.mk o N ξ R a x L`: the class of the relative framed link `L`.
* `Skein.IsStacking ξ₁ ξ₂ L₁ L₂ L`: in the cylinder `D² × I`, the tangle `L` is the tangle `L₁`
  stacked on the tangle `L₂`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- The relative framed links `Lp`, `Lm`, `L0`, `Li` in the region `N` of the oriented manifold
`W`, with the framed points `ξ`, form a Kauffman quadruple `(L₊, L₋, L₀, L∞)`: there is an
oriented coordinate ball `φ` of `W` whose image lies in the interior of `N`, such that the four
links coincide outside the image of the standard ball, and inside it they are the images of the
standard crossing, of the crossing with the other strand on top, of the `0`-smoothing and of the
`∞`-smoothing.  Moreover each of the two bands of either crossing is a piece cut across a band of
the link, an annulus or a rectangle, for some parametrisation of its bands: the crossing is a
crossing of the link and not of a side lobe of one of its bands.

See more: przytycki-skein-modules-handbook p.39
See more: przytycki-skein-modules-handbook p.31
Convention: the pictures and their conventions are those of `Skein.IsKauffmanQuadruple`, in a coordinate cube inside the region; the links are unoriented, and a quarter turn of the picture exchanges `L₊` with `L₋` and `L₀` with `L∞`. Each crossing strand is a lengthwise piece of a band of the link.
-/
def IsRelKauffmanQuadruple (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
    (Lp Lm L0 Li : Set W) : Prop :=
  IsRelLink I N ξ L0 ∧ IsRelLink I N ξ Li ∧
  ∃ φ : EuclideanSpace ℝ (Fin 3) → W, IsOrientedBall o φ ∧ φ '' standardBall ⊆ interior N ∧
    (∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelBandSystem I N ξ b a ∧ Lp = bandSet b ∪ arcSet a ∧
      (IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip) ∧
      (IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip)) ∧
    (∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelBandSystem I N ξ b a ∧ Lm = bandSet b ∪ arcSet a ∧
      (IsCrossStrip b φ oppositeOverStrip ∨ IsArcCrossStrip a φ oppositeOverStrip) ∧
      (IsCrossStrip b φ oppositeUnderStrip ∨ IsArcCrossStrip a φ oppositeUnderStrip)) ∧
    Lp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
    Lm ∩ φ '' standardBall = φ '' (oppositeCrossingTangle ∩ standardBall) ∧
    L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
    Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
    Lp \ φ '' standardBall = Lm \ φ '' standardBall ∧
    Lp \ φ '' standardBall = L0 \ φ '' standardBall ∧
    Lp \ φ '' standardBall = Li \ φ '' standardBall

/-- The relative framed link `L'` is obtained from the relative framed link `L`, in the region
`N` of the oriented manifold `W` with the framed points `ξ`, by one positive twist of the
framing: there is an oriented coordinate ball `φ` of `W` whose image lies in the interior of `N`,
such that the two links coincide outside the image of the standard ball, inside it `L` is the
image of the flat strip and `L'` the image of the twisted strip, and the flat strip is a piece
cut across a band of `L`, an annulus or a rectangle, for some parametrisation of its bands.

See more: przytycki-skein-modules-handbook p.8
See more: przytycki-skein-modules-handbook p.31
Convention: a positive twist is one full right-handed turn of the band about its core, for the orientation of the manifold, as in `Skein.IsFramingTwist`; it is made in a coordinate cube inside the region, on a lengthwise piece of a band of the link, which may be a component with end points.
-/
def IsRelFramingTwist (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
    (L L' : Set W) : Prop :=
  IsRelLink I N ξ L' ∧
  ∃ φ : EuclideanSpace ℝ (Fin 3) → W, IsOrientedBall o φ ∧ φ '' standardBall ⊆ interior N ∧
    (∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelBandSystem I N ξ b a ∧ L = bandSet b ∪ arcSet a ∧
      (IsCrossStrip b φ flatStrip ∨ IsArcCrossStrip a φ flatStrip)) ∧
    L ∩ φ '' standardBall = φ '' (flatStrip '' stripDomain ∩ standardBall) ∧
    L' ∩ φ '' standardBall = φ '' (twistedStrip '' stripDomain ∩ standardBall) ∧
    L \ φ '' standardBall = L' \ φ '' standardBall

/-- A relative framed link that respects the directions of the framed points is a relative framed
link. -/
theorem IsDirectedRelLink.isRelLink {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {L : Set W}
    (h : IsDirectedRelLink I N ξ L) : IsRelLink I N ξ L :=
  h.1

variable (I) in
/-- The type of relative framed links in the region `N` that respect the directions of the framed
points `ξ`. -/
abbrev DirectedRelLink (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W) : Type _ :=
  {L : Set W // IsDirectedRelLink I N ξ L}

variable (I) in
/-- The set of isotopy classes of the relative framed links in the region `N` that respect the
directions of the framed points `ξ`. -/
abbrev DirectedRelLinkClass (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W) : Type _ :=
  Quot fun L L' : DirectedRelLink I N ξ => RelIsotopic I N ξ ⟨L.1, L.2.1⟩ ⟨L'.1, L'.2.1⟩

variable (I) in
/-- The type of relative framed links in the region `N` with the framed points `ξ`; if `directed`
holds, only the links that respect the directions of the framed points belong to it. -/
abbrev RelLinkOf (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W) (directed : Prop) : Type _ :=
  {L : Set W // IsRelLink I N ξ L ∧ (directed → IsDirectedRelLink I N ξ L)}

variable (I) in
/-- The set of isotopy classes of the relative framed links in the region `N` with the framed points
`ξ` or, if `directed` holds, of those that respect the directions of the framed points. -/
abbrev RelLinkClassOf (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W) (directed : Prop) : Type _ :=
  Quot fun L L' : RelLinkOf I N ξ directed => RelIsotopic I N ξ ⟨L.1, L.2.1⟩ ⟨L'.1, L'.2.1⟩

/-- The relations between the trivial framed knots and the empty link, in the free module on the
isotopy classes of relative framed links: the elements `(a + a⁻¹ - x) ∅ - x T₁`, one for each
trivial framed knot `T₁`, the union of the empty link `∅` with the image of the standard flat
annulus in an oriented coordinate ball.  When there are framed points, the empty link is no relative
framed link and there are no such relations.

See more: przytycki-skein-modules-handbook p.39
See more: przytycki-skein-modules-handbook p.39
See more: ohtsuki-problems-invariants p.76
Convention: the handbook gives the value `T₁ = ((a + a⁻¹ - x)/x) ∅` with its theorem on the 3-sphere, not among the two defining relations; region, framed points, `directed`, ring and units as for `Skein.RelKauffmanSkeinModule`.
-/
def RelKauffmanSkeinModule.trivialComponentRelations (o : Manifold.Orientation I W) (N : Set W)
    {k : ℕ} (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R] (a x : Rˣ) (directed : Prop := False) :
    Set (RelLinkClassOf I N ξ directed →₀ R) :=
  {r | ∃ L T : RelLinkOf I N ξ directed, L.1 = ∅ ∧ IsRelTrivialUnion o N ξ L.1 T.1 ∧
    r = ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • Finsupp.single (Quot.mk _ L) 1 -
      (x : R) • Finsupp.single (Quot.mk _ T) 1}

/-- The generators of the submodule of Kauffman skein relations in the free module on isotopy
classes of relative framed links, which respect the directions of the framed points if `directed`
holds: the elements `L₊ + L₋ - x (L₀ + L∞)` for Kauffman quadruples of such links, the elements
`L⁽¹⁾ - a L` for such a link `L` and the link `L⁽¹⁾` obtained from it by a positive twist of the
framing, and the elements `(a + a⁻¹ - x) ∅ - x T₁` for the empty link `∅`, if it is a relative
framed link, and a trivial framed knot `T₁`. -/
def relKauffmanRelators (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
    (R : Type*) [CommRing R] (a x : Rˣ) (directed : Prop) :
    Set (RelLinkClassOf I N ξ directed →₀ R) :=
  {r | ∃ Lp Lm L0 Li : RelLinkOf I N ξ directed,
      IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1 ∧
      r = Finsupp.single (Quot.mk _ Lp) 1 + Finsupp.single (Quot.mk _ Lm) 1 -
        (x : R) • (Finsupp.single (Quot.mk _ L0) 1 + Finsupp.single (Quot.mk _ Li) 1)} ∪
    ({r | ∃ L L' : RelLinkOf I N ξ directed, IsRelFramingTwist o N ξ L.1 L'.1 ∧
      r = Finsupp.single (Quot.mk _ L') 1 - (a : R) • Finsupp.single (Quot.mk _ L) 1} ∪
    RelKauffmanSkeinModule.trivialComponentRelations o N ξ R a x directed)

/-- The relative Kauffman skein module of the region `N` of the oriented manifold `W` with the
framed points `ξ` on its boundary, over the commutative ring `R` at the units `a` and `x`: the
free `R`-module on the isotopy classes of relative framed links, divided by the submodule
generated by three families of elements: `L₊ + L₋ - x (L₀ + L∞)`, one for each Kauffman quadruple
of relative framed links; `L⁽¹⁾ - a L`, one for each relative framed link `L` and each link
`L⁽¹⁾` obtained from it by a positive twist of the framing; and `(a + a⁻¹ - x) ∅ - x T₁`, one
for each trivial framed knot `T₁`, when the empty link `∅` is a relative framed link, that is,
when there are no framed points.

A band may run through each of its two end intervals in either direction, so the bands from one
framed point to another have half twists of both parities.  If the framed points are `directed`, the
bands of all links, those of the relations too, respect the directions of the framed points
(`Skein.IsDirectedRelLink`), as the bands of tangles drawn in a square do, and have half twists of
one parity.

See more: przytycki-skein-modules-handbook p.39
See more: ohtsuki-problems-invariants p.76
See more: przytycki-skein-modules-handbook p.39
See more: przytycki-skein-modules-handbook p.31
Convention: source: `N = W`, `k = 0`. Wider: region `N` of `W`; relative links on `k` framed points `ξ` of its boundary (Definition IX.7.8); option `directed`: bands respect directions of `ξ`, without it, Theorem IX.10.3(i), read in this wider setting, fails; relation (3) void for `k > 0`; any commutative ring with units `a`, `x`. Relations only in dimension three.
-/
def RelKauffmanSkeinModule (o : Manifold.Orientation I W) (N : Set W) {k : ℕ}
    (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R] (a x : Rˣ) (directed : Prop := False) : Type _ :=
  (RelLinkClassOf I N ξ directed →₀ R) ⧸
    Submodule.span R (relKauffmanRelators o N ξ R a x directed)
deriving AddCommGroup, Module R

/-- The class of a relative framed link in the relative Kauffman skein module; if the framed points
are `directed`, of one that respects their directions.

See more: przytycki-skein-modules-handbook p.39 -/
def RelKauffmanSkeinModule.mk (o : Manifold.Orientation I W) (N : Set W) {k : ℕ}
    (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R] (a x : Rˣ) {directed : Prop}
    (L : RelLinkOf I N ξ directed) : RelKauffmanSkeinModule o N ξ R a x directed :=
  Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1)

/-- The point at depth `s` on the chord through the point `p` of `ℝ³` parallel to the second
coordinate axis: the second coordinate of `p` is multiplied by `1 - s`.  Depth `1` is the middle
of the chord, in the plane `y = 0`, and depth `2` is the mirror image of `p` in that plane. -/
def chordPoint (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, (1 - s) * p 1, p 2]

/-- The upper copy of half the size of the cylinder `x² + y² ≤ 1`, `0 ≤ z ≤ 1` of `ℝ³`: the
affine map `(x, y, z) ↦ (x / 2, (y + 1) / 2, z)` carries the cylinder onto the cylinder over the
disc of radius `1 / 2` about `(0, 1 / 2)`.  It fixes the line `x = 0`, `y = 1` and carries the
line `x = 0`, `y = -1` to the axis `x = y = 0`. -/
def stackUp (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 / 2, (p 1 + 1) / 2, p 2]

/-- The lower copy of half the size of the cylinder `x² + y² ≤ 1`, `0 ≤ z ≤ 1` of `ℝ³`: the
affine map `(x, y, z) ↦ (x / 2, (y - 1) / 2, z)` carries the cylinder onto the cylinder over the
disc of radius `1 / 2` about `(0, -1 / 2)`.  It fixes the line `x = 0`, `y = -1` and carries the
line `x = 0`, `y = 1` to the axis `x = y = 0`. -/
def stackDown (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 / 2, (p 1 - 1) / 2, p 2]

/-- The rectangles `a j` run along the chords over their two ends, to the depth `d`: for
`0 ≤ s ≤ d` the point `a j (s, t)` is the point at depth `s` on the chord through the point
`a j (0, t)` of the first end, and `a j (1 - s, t)` is the point at depth `s` on the chord
through the point `a j (1, t)` of the second end (`Skein.chordPoint`).  A rectangle that ends on the
line `x = 0`, `y = 1` or on the line `x = 0`, `y = -1` leaves it at unit speed, straight towards
the plane `y = 0`. -/
def IsStraight (d : ℝ) {m : ℕ} (a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ j, ∀ s ∈ Icc (0 : ℝ) d, ∀ t ∈ Icc (-1 : ℝ) 1,
    a j (s, t) = chordPoint s (a j (0, t)) ∧ a j (1 - s, t) = chordPoint s (a j (1, t))

/-- The subset `L` of `ℝ³` is a relative framed link in the cylinder `x² + y² ≤ 1`, `0 ≤ z ≤ 1`
with the framed points `ξ` which is straight near its ends, to the depth `d`: it is swept out by
annuli and rectangles as in `Skein.IsRelLinkParam`, and the rectangles run along the chords over
their ends to the depth `d` (`Skein.IsStraight`). -/
def IsStraightLink {k : ℕ} (ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) (d : ℝ)
    (L : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ b a ∧
      IsStraight d a ∧ L = bandSet b ∪ arcSet a

/-- The subset `L` of `ℝ³` is the tangle `L₁` *stacked* on the tangle `L₂`, in the cylinder
`x² + y² ≤ 1`, `0 ≤ z ≤ 1` inscribed in the box `|x| ≤ 1`, `|y| ≤ 1`, `0 ≤ z ≤ 1` of height `y`.
The framed points `ξ₁` and `ξ₂`, embedded and pairwise disjoint in each family, lie on its top
line `x = 0`, `y = 1` and on its bottom line `x = 0`, `y = -1`.  The lower framed points of
`ξ₁`, moved up by `2` and run through backwards, are exactly the upper framed points of `ξ₂`: a
ribbon leaves a framed point against its direction and arrives along it
(`Skein.IsRelLinkParam`), so the end of a ribbon of `L₁` is the start of one of `L₂`.  The
tangles are relative framed links of the cylinder, `L₁` with `ξ₁`, `L₂` with `ξ₂`, straight
near their ends to a positive depth (`Skein.IsStraightLink`).  The copies of `L₁` in the upper
half (`Skein.stackUp`) and of `L₂` in the lower half (`Skein.stackDown`), halved in `x` and
`y`, meet the middle plane `y = 0` in the same set, and `L` is their union.

The source's tangles in `A² × I` are those that miss a chord `x = 0`, `z = c₀` of the cylinder,
the flagpole: a stack misses it exactly when both tangles do.

See more: goodman-hauschild-affine-bmw p.4
Convention: `S = ℝ²` (ordinary tangles) as the box in `(z, x, y)`: `0 ≤ z ≤ 1`, `|x| ≤ 1`,
`|y| ≤ 1`, height last; tangles in its inscribed cylinder end on lines `x = 0`, `y = ±1`,
straight at ends. Glued ends agree as oriented intervals: a ribbon starts against, ends along
its framed point.
-/
def IsStacking {k₁ k₂ : ℕ} (ξ₁ : Fin k₁ → ℝ → EuclideanSpace ℝ (Fin 3))
    (ξ₂ : Fin k₂ → ℝ → EuclideanSpace ℝ (Fin 3)) (L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))) :
    Prop :=
  (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ₁ i t 0 = 0 ∧ |ξ₁ i t 1| = 1) ∧
    (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ₂ i t 0 = 0 ∧ |ξ₂ i t 1| = 1) ∧
    (∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1, ξ₁ i t = ξ₁ j t' → i = j ∧ t = t') ∧
    (∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1, ξ₂ i t = ξ₂ j t' → i = j ∧ t = t') ∧
    (∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, ξ₁ i t 1 = -1) →
      ∃ j, ∀ t ∈ Icc (-1 : ℝ) 1, ξ₂ j t = !₂[0, 1, ξ₁ i (-t) 2]) ∧
    (∀ j, (∀ t ∈ Icc (-1 : ℝ) 1, ξ₂ j t 1 = 1) →
      ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ₁ i t = !₂[0, -1, ξ₂ j (-t) 2]) ∧
    (∃ d : ℝ, 0 < d ∧ IsStraightLink ξ₁ d L₁) ∧ (∃ d : ℝ, 0 < d ∧ IsStraightLink ξ₂ d L₂) ∧
    stackUp '' L₁ ∩ {p | p 1 = 0} = stackDown '' L₂ ∩ {p | p 1 = 0} ∧
    L = stackUp '' L₁ ∪ stackDown '' L₂

end Skein
