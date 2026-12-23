/-
Tests for the relative Kauffman skein module.
-/
import Canon.Skein.RelativeKauffman
import Canon.Skein.Kauffman.Sanity
import Canon.Skein.Relative.Sanity
import Canon.Lemmas.FurtherNotions.TransverseEnds.FramingRelation
import Canon.Lemmas.FurtherNotions.TransverseEnds.ModuleMap
import Canon.Lemmas.Skein.RelKauffman.ArcCrossing
import Canon.Lemmas.Skein.RelKauffman.FlagpoleTransverse
import Canon.Lemmas.Skein.RelKauffman.StackBandSlant
import Canon.Lemmas.Skein.RelKauffman.StackBandTurned
import Canon.Lemmas.Skein.RelKauffman.StackCup
import Canon.Lemmas.Skein.RelKauffman.TurnedBand
import Canon.Lemmas.Skein.Relative.ArcTwist
import Canon.Lemmas.Skein.Relative.FramedEnds
import Canon.Lemmas.Skein.Relative.TransverseExamples
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Main
import Canon.Lemmas.Skein.RelativeKauffman.SplitRegion
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Main
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.NotionExamples
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackIsotopy
import Canon.Lemmas.Skein.RelativeKauffman.StraightTransverse
import Canon.Lemmas.Skein.RelativeKauffman.TrivialComponent
import Canon.Lemmas.Skein.RelativeKauffman.WithoutFramedPoints
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.BallStandard
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.Kink.Mirror

/-!
# Tests for the relative Kauffman skein module

The predicates of the relative Kauffman skein module are compared with those of the Kauffman
skein module and of the relative Kauffman bracket skein module: with no framed points and the
whole manifold as region, Kauffman quadruples and twists of the framing of relative framed links
are those of framed links, and the relative Kauffman skein module is the Kauffman skein module
of framed links;
in general a Kauffman quadruple of relative framed links consists of four relative framed links,
contains a skein triple, and stays one when `L₊`, `L₋` and `L₀`, `L∞` are exchanged.  The
defining relations hold in the module, which has the expected universal property and an
augmentation at `a = x = 1`.  The relation between the trivial
framed knot and the empty link does not follow from the other two: a linear functional on the
free module vanishes on the elements of the Kauffman relation and of the framing relation and
takes the value `a + a⁻¹ - x` on those of the third family.  Without the third family the module
of `ℝ³` would not be free of rank one, as the source's theorem on the 3-sphere says.  The module is
compared with the
relative Kauffman bracket skein module `Skein.RelSkeinModule`, a different module in one
variable `A`: the Kauffman skein relation holds there at `x = A + A⁻¹`, and a linear map sending
each class to the bracket class of the same link exists exactly when the framing relation and the
empty-link relation hold for the bracket classes, as they do at `a = -A³` for the framed points on
the boundary of a manifold.  Kauffman quadruples and twists of the
framing can be placed beside any relative framed link; in a slab of `ℝ³` with two framed points
this gives a Kauffman quadruple of relative framed links with end points, and the straight band
between the two framed points and the same band twisted once are related by a positive twist of
the framing.  The twist is one full right-handed turn: without framed points it raises the total
framing in `ℝ³` by exactly `1`, and every twist of the straight band of the slab multiplies its
Kauffman bracket class by `-A³`.

The generators of the module are the isotopy classes of relative framed links or, if the framed
points are directed, of those whose bands respect the directions.  An isotopy keeps these directions
and a half twist of a band reverses them: in the slab the straight band is a generator in either
case, and the band with a half twist only if the framed points are not directed.  A band tangent to
the boundary is not even a relative framed link, and two framed points on sharp edges of a region
are joined by no generator.

The section on the value of the source treats the case without framed points: in `ℝ³` there is
exactly one relation between the trivial framed knots and the empty link, and for every commutative
ring and all units `a`, `x` the relative Kauffman skein module is free of rank one on the class of
the empty link, the class of a trivial framed knot being `(a + a⁻¹) x⁻¹ - 1` times this class and no
other multiple of it.

The next section gives a Kauffman quadruple whose crossing is a crossing of two arcs: in a
column of `ℝ³` with four framed points on its faces, the two crossings of two arcs joining
opposite faces and the two pairs of arcs without crossing.  Every parametrisation of these
links consists of rectangles only, so that the strands of the crossing are pieces of rectangles
and not of closed annuli.

A further section is about stacking tangles in the cylinder `D² × I`.  The two copies of half the
size are the cylinders over the two discs of radius `1 / 2` in the unit disc, one above the
other, and touch along its axis; the two tangles of a stack are recovered from it as its parts
in the two copies, and they contain the chords over their framed points near their ends; their
framed points lie on the top line and on the bottom line, strictly between the two lids; the
framed points of the first tangle on the bottom line are those of the second on the top line,
and the stack meets the boundary of the cylinder in the upper framed points of the first tangle
and the lower framed points of the second.
Without framed points any two framed links of the cylinder can be stacked, and a trivial framed
knot stacked on the empty tangle differs from the empty tangle stacked on it.  With two framed
points, the flat band between an interval of the top line and the interval below it, the
identity tangle on one strand, stacked on itself is itself; a bent band between the same framed
points cannot be stacked, nor can two flat bands at different heights, nor the band and the empty
tangle in either order, nor the band and the same band with its framed points run through the
other way, nor the band with one of its framed points listed a second time at half the length:
the framed points of each tangle of a stack are framed points of the cylinder, embedded and
pairwise disjoint.  The two tangles of a stack need not have the same framed points: a slanted
band from one height on the top line to another on the bottom line is stacked on a slanted band
to a third height exactly when the second starts under the end of the first, the stack is then
a tangle between the upper framed point of the first and the lower framed point of the second,
and a slanted band between two different heights is not stacked on itself.  Nor need the two
tangles have the same number of ends: a cup, a band with both ends on the top line, is stacked
on every framed link of the cylinder without framed points, and its stack on the empty tangle is
a tangle with the two framed points of the cup; the cup beside a strand, a tangle with three
upper ends and one lower end, is stacked on the strand; the cup and the strand alone are not
stacked in either order.  Every stack of two
tangles with the same framed points is again a relative framed link of the cylinder with these
framed points, straight near its ends; stacks of isotopic
tangles are isotopic, so that stacking is an operation on isotopy classes; it is associative up
to isotopy; and the chords over the framed points are a unit on both sides up to isotopy.  For
framed points on the two lines which the mirror in the plane `y = 0` carries to themselves, and
there are `2 n` of them for every `n`, any two tangles that are straight near their ends have a
stack, and every tangle is isotopic to one that is, so that every two tangles can be stacked
after an isotopy; the chords over the framed points form the identity tangle, which stacked on
itself is itself.

The source's second case, the affine tangles in `A² × I` for an annulus `A²`, is tested as the
case of the tangles of the cylinder that do not meet a flagpole, a chord `x = 0`, `z = c₀`: a
stack misses the flagpole exactly when both of its tangles do, and then the two tangles and the
stack are relative framed links of the cylinder without the flagpole.  The flat band is such a
tangle exactly when the flagpole does not pass through it, and the closed band around the
flagpole is one, which can be stacked on the empty tangle and on itself.  Stacked on the empty
tangle it is exactly the ring of half the width at the height `y = 1 / 2`, and the empty tangle
stacked on it is the same ring at the height `y = -1 / 2`.

The last two sections compare the modules of directed and of undirected framed points and treat the
source's theorem for the cylinder.  The module of all relative framed links is spanned by the images
of the modules for the various choices of directions, and for two framed points it is the product of
two of them, one for each parity of half twists.  In a convex region of `ℝ³` a trivial component is
removed at the cost of the factor `(a + a⁻¹) x⁻¹ - 1`, which is false in a region in two pieces.
The module of the cylinder with `2n` directed framed points on its lateral surface is free of rank
`(2n - 1)!!`.  Without directions the module for two framed points has rank two, not one.  For two
directed framed points all tangles of the cylinder have the same class at `a = x = 1`.
-/

namespace Skein

open scoped Manifold ContDiff Topology

open Set

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-! ### Kauffman quadruples of relative framed links -/

/-- The four members of a Kauffman quadruple of relative framed links are relative framed
links. -/
theorem IsRelKauffmanQuadruple.isRelLink {o : Manifold.Orientation I W} {N : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {Lp Lm L0 Li : Set W} (h : IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li) :
    IsRelLink I N ξ Lp ∧ IsRelLink I N ξ Lm ∧ IsRelLink I N ξ L0 ∧ IsRelLink I N ξ Li := by
  obtain ⟨h0, hi, φ, -, -, ⟨n, m, b, a, hp, hL, -⟩, ⟨n', m', b', a', hp', hL', -⟩, -⟩ := h
  exact ⟨⟨n, m, b, a, hp, hL⟩, ⟨n', m', b', a', hp', hL'⟩, h0, hi⟩

/-- Exchanging `L₊` with `L₋` and `L₀` with `L∞` in a Kauffman quadruple of relative framed links
gives a Kauffman quadruple: turn the coordinate ball by a quarter turn. -/
theorem IsRelKauffmanQuadruple.symm {o : Manifold.Orientation I W} {N : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {Lp Lm L0 Li : Set W} (h : IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li) :
    IsRelKauffmanQuadruple o N ξ Lm Lp Li L0 := by
  obtain ⟨hL0, hLi, φ, hφ, hN, ⟨n, m, b, a, hb, hLp, hov, hun⟩,
    ⟨n', m', b', a', hb', hLm, hov', hun'⟩, hp, hm, h0, hi, hpm, hp0, hpi⟩ := h
  have hball := image_comp_quarterTurn_standardBall φ
  refine ⟨hLi, hL0, φ ∘ quarterTurn, hφ.comp_quarterTurn, by rwa [hball],
    ⟨n', m', b', a', hb', hLm, ?_, ?_⟩, ⟨n, m, b, a, hb, hLp, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hov'.imp
      (fun h => h.of_eq_flip fun t s => by rw [Function.comp_apply, quarterTurn_overStrip])
      (fun h => h.congr_flip fun t s => by rw [Function.comp_apply, quarterTurn_overStrip])
  · exact hun'.imp
      (fun h => h.of_eq_reverse fun t s => by rw [Function.comp_apply, quarterTurn_underStrip])
      (fun h => h.congr_reverse fun t s => by rw [Function.comp_apply, quarterTurn_underStrip])
  · exact hov.imp
      (fun h => h.of_eq_reverse fun t s => by
        rw [Function.comp_apply, quarterTurn_oppositeOverStrip])
      (fun h => h.congr_reverse fun t s => by
        rw [Function.comp_apply, quarterTurn_oppositeOverStrip])
  · exact hun.imp
      (fun h => h.of_eq_flip fun t s => by
        rw [Function.comp_apply, quarterTurn_oppositeUnderStrip])
      (fun h => h.congr_flip fun t s => by
        rw [Function.comp_apply, quarterTurn_oppositeUnderStrip])
  · rw [hball, hm, image_comp_quarterTurn, ← oppositeCrossingTangle_eq_image_quarterTurn]
  · rw [hball, hp, image_comp_quarterTurn, ← crossingTangle_eq_image_quarterTurn]
  · rw [hball, hi, image_comp_quarterTurn, ← inftySmoothing_eq_image_quarterTurn]
  · rw [hball, h0, image_comp_quarterTurn, ← zeroSmoothing_eq_image_quarterTurn]
  · rw [hball]
    exact hpm.symm
  · rw [hball]
    exact hpm.symm.trans hpi
  · rw [hball]
    exact hpm.symm.trans hp0

/-- **The relative Kauffman relation does not see which strand is on top.**  Four relative framed
links form a Kauffman quadruple `(L₊, L₋, L₀, L∞)` exactly when they form the Kauffman quadruple
`(L₋, L₊, L∞, L₀)`. -/
theorem isRelKauffmanQuadruple_comm (o : Manifold.Orientation I W) (N : Set W) {k : ℕ}
    (ξ : Fin k → ℝ → W) (Lp Lm L0 Li : Set W) :
    IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li ↔ IsRelKauffmanQuadruple o N ξ Lm Lp Li L0 :=
  ⟨IsRelKauffmanQuadruple.symm, IsRelKauffmanQuadruple.symm⟩

/-- The first, third and fourth link of a Kauffman quadruple of relative framed links form a
skein triple `(L₊, L₀, L∞)` of relative framed links. -/
theorem IsRelKauffmanQuadruple.isRelSkeinTriple {o : Manifold.Orientation I W} {N : Set W}
    {k : ℕ} {ξ : Fin k → ℝ → W} {Lp Lm L0 Li : Set W}
    (h : IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li) : IsRelSkeinTriple o N ξ Lp L0 Li := by
  obtain ⟨hL0, hLi, φ, hφ, hN, hb, -, hp, -, h0, hi, -, hp0, hpi⟩ := h
  exact ⟨hL0, hLi, φ, hφ, hN, hb, hp, h0, hi, hp0, hpi⟩

/-- The second, fourth and third link of a Kauffman quadruple of relative framed links form a
skein triple: seen after a quarter turn, `L₋` is the crossing whose smoothings are `L∞` and
`L₀`, in this order. -/
theorem IsRelKauffmanQuadruple.isRelSkeinTriple_opposite {o : Manifold.Orientation I W}
    {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {Lp Lm L0 Li : Set W}
    (h : IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li) : IsRelSkeinTriple o N ξ Lm Li L0 :=
  h.symm.isRelSkeinTriple

/-- The Kauffman skein relation holds in the relative Kauffman bracket skein module at
`x = A + A⁻¹`: for a Kauffman quadruple of relative framed links the bracket classes satisfy
`[L₊] + [L₋] = (A + A⁻¹) ([L₀] + [L∞])`, the sum of the bracket relations of the crossing and of
the opposite crossing. -/
theorem IsRelKauffmanQuadruple.relSkeinModule_mk {o : Manifold.Orientation I W} {N : Set W}
    {k : ℕ} {ξ : Fin k → ℝ → W} {Lp Lm L0 Li : Set W}
    (h : IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li) (R : Type*) [CommRing R] (A : Rˣ) :
    RelSkeinModule.mk o N ξ R A Lp + RelSkeinModule.mk o N ξ R A Lm =
      ((A : R) + ((A⁻¹ : Rˣ) : R)) •
        (RelSkeinModule.mk o N ξ R A L0 + RelSkeinModule.mk o N ξ R A Li) := by
  rw [RelSkeinModule.mk_skeinTriple o N ξ R A h.isRelSkeinTriple,
    RelSkeinModule.mk_skeinTriple o N ξ R A h.isRelSkeinTriple_opposite]
  module

/-- The links `L₊` and `L₋` of a Kauffman quadruple of relative framed links are different: they
differ at the image of the point `(1/2, 0, hill (1/2))` of the upper band of the standard
crossing. -/
theorem IsRelKauffmanQuadruple.ne {o : Manifold.Orientation I W} {N : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {Lp Lm L0 Li : Set W} (h : IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li) :
    Lp ≠ Lm := by
  obtain ⟨-, -, φ, hφ, -, -, -, hp, hm, -⟩ := h
  intro heq
  obtain ⟨hmem, hnot⟩ := overStrip_notMem_oppositeCrossingTangle
  have h1 : φ (overStrip (1 / 2, 0)) ∈ Lp ∩ φ '' standardBall := by
    rw [hp]
    exact mem_image_of_mem φ hmem
  rw [heq, hm] at h1
  obtain ⟨q, ⟨hq, hqB⟩, hqe⟩ := h1
  exact hnot (hφ.2.2 hqB hmem.2 hqe ▸ hq)

/-- With no framed points and the whole manifold as region, the Kauffman quadruples of relative
framed links are the Kauffman quadruples of `Skein.IsKauffmanQuadruple`. -/
theorem isRelKauffmanQuadruple_fin_zero_iff (o : Manifold.Orientation I W) {ξ : Fin 0 → ℝ → W}
    (Lp Lm L0 Li : FramedLink I W) :
    IsRelKauffmanQuadruple o univ ξ (Lp : Set W) (Lm : Set W) (L0 : Set W) (Li : Set W) ↔
      IsKauffmanQuadruple o Lp Lm L0 Li := by
  constructor
  · rintro ⟨-, -, φ, hφ, -, ⟨n, m, b, a, hp, hL, hover, hunder⟩,
      ⟨n', m', b', a', hp', hL', hover', hunder'⟩, h1, h2, h3, h4, h5, h6, h7⟩
    rw [isRelBandSystem_fin_zero_iff] at hp hp'
    obtain rfl := hp.eq_zero_of_fin_zero
    obtain rfl := hp'.eq_zero_of_fin_zero
    refine ⟨φ, hφ, ⟨n, b, hp.1, ?_, ?_, ?_⟩, ⟨n', b', hp'.1, ?_, ?_, ?_⟩, h1, h2, h3, h4, h5, h6,
      h7⟩
    · rw [hL, arcSet_fin_zero, union_empty]
    · exact hover.resolve_right fun ⟨j, _⟩ => j.elim0
    · exact hunder.resolve_right fun ⟨j, _⟩ => j.elim0
    · rw [hL', arcSet_fin_zero, union_empty]
    · exact hover'.resolve_right fun ⟨j, _⟩ => j.elim0
    · exact hunder'.resolve_right fun ⟨j, _⟩ => j.elim0
  · rintro ⟨φ, hφ, ⟨n, b, hb, hL, hover, hunder⟩, ⟨n', b', hb', hL', hover', hunder'⟩, h1, h2,
      h3, h4, h5, h6, h7⟩
    refine ⟨isRelLink_fin_zero_iff.2 ⟨L0, rfl⟩, isRelLink_fin_zero_iff.2 ⟨Li, rfl⟩, φ, hφ,
      by simp, ⟨n, 0, b, fun j => j.elim0,
        hb.isRelBandSystem_univ ξ, ?_, Or.inl hover,
        Or.inl hunder⟩, ⟨n', 0, b', fun j => j.elim0,
        hb'.isRelBandSystem_univ ξ, ?_,
        Or.inl hover', Or.inl hunder'⟩, h1, h2, h3, h4, h5, h6, h7⟩
    · rw [arcSet_fin_zero, union_empty]
      exact hL
    · rw [arcSet_fin_zero, union_empty]
      exact hL'

open HopfTriple in
/-- **A Kauffman quadruple of relative framed links.**  The two Hopf links on a torus in `ℝ³`
and the two knots obtained by smoothing their crossing form a Kauffman quadruple of relative
framed links of `ℝ³`, without framed points. -/
theorem isRelKauffmanQuadruple_hopf (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsRelKauffmanQuadruple (Manifold.Orientation.euclidean 3) univ ξ
      (plusLink : Set (EuclideanSpace ℝ (Fin 3))) (minusLink : Set (EuclideanSpace ℝ (Fin 3)))
      (zeroLink : Set (EuclideanSpace ℝ (Fin 3))) (inftyLink : Set (EuclideanSpace ℝ (Fin 3))) :=
  (isRelKauffmanQuadruple_fin_zero_iff _ _ _ _ _).2 isKauffmanQuadruple_hopf

/-- The coordinate cube of a Kauffman quadruple lies in the interior of the region.  In the
complement of the skew line through the crossing of the kink, the two kinks and the two
smoothings of the kink are no Kauffman quadruple, although they are one in `ℝ³` and all four miss
the line: the kink and its smoothings are no skein triple there. -/
theorem not_isRelKauffmanQuadruple_kink_compl_skewLine
    (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsRelKauffmanQuadruple (Manifold.Orientation.euclidean 3) Kink.skewLineᶜ ξ
      (Kink.kink : Set (EuclideanSpace ℝ (Fin 3)))
      (Kink.kinkMirror : Set (EuclideanSpace ℝ (Fin 3)))
      (Kink.kinkZero : Set (EuclideanSpace ℝ (Fin 3)))
      (Kink.kinkInfty : Set (EuclideanSpace ℝ (Fin 3))) :=
  fun h => not_isRelSkeinTriple_kink_compl_skewLine ξ h.isRelSkeinTriple

/-! ### Twists of the framing of relative framed links -/

/-- The two links of a twist of the framing of relative framed links are relative framed
links. -/
theorem IsRelFramingTwist.isRelLink {o : Manifold.Orientation I W} {N : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {L L' : Set W} (h : IsRelFramingTwist o N ξ L L') :
    IsRelLink I N ξ L ∧ IsRelLink I N ξ L' := by
  obtain ⟨hL', φ, -, -, ⟨n, m, b, a, hp, hL, -⟩, -⟩ := h
  exact ⟨⟨n, m, b, a, hp, hL⟩, hL'⟩

/-- The two links of a twist of the framing of relative framed links are different: the twisted
strip leaves the plane of the flat strip. -/
theorem IsRelFramingTwist.ne {o : Manifold.Orientation I W} {N : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {L L' : Set W} (h : IsRelFramingTwist o N ξ L L') : L ≠ L' := by
  obtain ⟨-, φ, hφ, -, -, hL, hL', -⟩ := h
  intro heq
  obtain ⟨hmem, hnot⟩ := twistedStrip_notMem_image_flatStrip
  have h1 : φ (twistedStrip (-1 / 2, 1)) ∈ L' ∩ φ '' standardBall := by
    rw [hL']
    exact mem_image_of_mem φ hmem
  rw [← heq, hL] at h1
  obtain ⟨q, ⟨hq, hqB⟩, hqe⟩ := h1
  exact hnot (hφ.2.2 hqB hmem.2 hqe ▸ hq)

/-- With no framed points and the whole manifold as region, the twists of the framing of relative
framed links are the twists of the framing of `Skein.IsFramingTwist`. -/
theorem isRelFramingTwist_fin_zero_iff (o : Manifold.Orientation I W) {ξ : Fin 0 → ℝ → W}
    (L L' : FramedLink I W) :
    IsRelFramingTwist o univ ξ (L : Set W) (L' : Set W) ↔ IsFramingTwist o L L' := by
  constructor
  · rintro ⟨-, φ, hφ, -, ⟨n, m, b, a, hp, hL, hflat⟩, h1, h2, h3⟩
    rw [isRelBandSystem_fin_zero_iff] at hp
    obtain rfl := hp.eq_zero_of_fin_zero
    refine ⟨φ, hφ, ⟨n, b, hp.1, ?_, hflat.resolve_right fun ⟨j, _⟩ => j.elim0⟩, h1, h2, h3⟩
    rw [hL, arcSet_fin_zero, union_empty]
  · rintro ⟨φ, hφ, ⟨n, b, hb, hL, hflat⟩, h1, h2, h3⟩
    refine ⟨isRelLink_fin_zero_iff.2 ⟨L', rfl⟩, φ, hφ, by simp, ⟨n, 0, b, fun j => j.elim0,
      hb.isRelBandSystem_univ ξ, ?_, Or.inl hflat⟩,
      h1, h2, h3⟩
    rw [arcSet_fin_zero, union_empty]
    exact hL

/-- **A positive twist of the framing of relative framed links.**  There are relative framed
links of `ℝ³`, without framed points, related by a positive twist of the framing: the flat band
around a meridian of a torus and the same band with one full right-handed turn. -/
theorem exists_isRelFramingTwist (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    ∃ L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsFramingTwist (Manifold.Orientation.euclidean 3) L L' ∧
      IsRelFramingTwist (Manifold.Orientation.euclidean 3) univ ξ
        (L : Set (EuclideanSpace ℝ (Fin 3))) (L' : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨L, L', -, -, h⟩ := exists_isFramingTwist_torusChart
  exact ⟨L, L', h, (isRelFramingTwist_fin_zero_iff _ _ _).2 h⟩

end Predicates

section Embeddings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' M'}

/-- Closed bands carried into the interior of the region by a smooth injective
orientation-preserving map `j`, away from a relative framed link, can be added to it: if `b`, `a`
parametrise a relative framed link which the range of `j` misses, and `c` is a family of bands,
then the bands `j ∘ c` together with `b`, and the rectangles `a`, parametrise a relative framed
link, which sweeps out the image of the bands `c` together with the given link. -/
theorem IsRelLinkParam.append_comp {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a)
    {j : M' → W} (hj : ContMDiff I' I ∞ j) (hinj : Function.Injective j)
    (ho : o'.Preserves o j) (hN : range j ⊆ interior N)
    (hdisj : Disjoint (range j) (bandSet b ∪ arcSet a))
    {n' : ℕ} {c : Fin n' → ℝ × ℝ → M'} (hc : IsBandFamily I' c) :
    IsRelLinkParam I N ξ (Fin.append (fun i p => j (c i p)) b) a ∧
      bandSet (Fin.append (fun i p => j (c i p)) b) ∪ arcSet a =
        j '' bandSet c ∪ (bandSet b ∪ arcSet a) := by
  obtain ⟨hb, hint, hsm, hder, hinjA, hba, hNA, hend, hall⟩ := h
  have hcomp := hc.comp_append hj hinj ho hb (hdisj.mono_right subset_union_left)
  refine ⟨⟨hcomp.1, ?_, hsm, hder, hinjA, ?_, hNA, hend, hall⟩, by rw [hcomp.2, union_assoc]⟩
  · intro i s t ht
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact hN (mem_range_self _)
    · rw [Fin.append_right]
      exact hint i s t ht
  · intro i j' s t ht p hp
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      intro heq
      have hmem : a j' p ∈ bandSet b ∪ arcSet a :=
        Or.inr ⟨j', p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩
      exact Set.disjoint_left.1 hdisj (mem_range_self _) (heq ▸ hmem)
    · rw [Fin.append_right]
      exact hba i j' s t ht p hp

/-- Closed bands can be added in this way to the bands of a relative framed link, met by the framed
points in either direction: the rectangles stay the same, and so does the way in which they leave
the boundary. -/
theorem IsRelBandSystem.append_comp {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelBandSystem I N ξ b a)
    {j : M' → W} (hj : ContMDiff I' I ∞ j) (hinj : Function.Injective j)
    (ho : o'.Preserves o j) (hN : range j ⊆ interior N)
    (hdisj : Disjoint (range j) (bandSet b ∪ arcSet a))
    {n' : ℕ} {c : Fin n' → ℝ × ℝ → M'} (hc : IsBandFamily I' c) :
    IsRelBandSystem I N ξ (Fin.append (fun i p => j (c i p)) b) a ∧
      bandSet (Fin.append (fun i p => j (c i p)) b) ∪ arcSet a =
        j '' bandSet c ∪ (bandSet b ∪ arcSet a) := by
  obtain ⟨⟨δ, hδ, hp⟩, ht⟩ := h
  obtain ⟨hp', heq⟩ := hp.append_comp hj hinj ho hN hdisj hc
  exact ⟨⟨⟨δ, hδ, hp'⟩, ht⟩, heq⟩

/-- **A framed link beside a relative framed link.**  Let `b`, `a` parametrise a relative framed
link `L` in the region `N` which respects the directions of the framed points, and let `j` be a
smooth injective orientation-preserving map into the interior of `N` whose range misses `L`.  The
image under `j` of a framed link, together with `L`, is again such a relative framed link. -/
theorem isDirectedRelLink_image_union {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a)
    (ht : IsTransverseToBoundary I N a)
    {j : M' → W} (hj : ContMDiff I' I ∞ j) (hinj : Function.Injective j)
    (ho : o'.Preserves o j) (hN : range j ⊆ interior N)
    (hdisj : Disjoint (range j) (bandSet b ∪ arcSet a)) (K : FramedLink I' M') :
    IsDirectedRelLink I N ξ (j '' (K : Set M') ∪ (bandSet b ∪ arcSet a)) := by
  obtain ⟨n', c, hc, hK⟩ := K.exists_bands
  have hK : (K : Set M') = bandSet c := hK
  obtain ⟨hp, heq⟩ := h.append_comp hj hinj ho hN hdisj hc
  rw [hK, ← heq]
  exact hp.isDirectedRelLink ht

/-- **A Kauffman quadruple beside a relative framed link.**  Let `b`, `a` parametrise a relative
framed link `L` in the region `N`, and let `j` be a smooth injective orientation-preserving map
into the interior of `N` whose range misses `L`.  The images under `j` of the four links of a
Kauffman quadruple, each together with `L`, form a Kauffman quadruple of relative framed links
with the framed points of `L`. -/
theorem isRelKauffmanQuadruple_image_union {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelBandSystem I N ξ b a)
    {j : M' → W} (hj : ContMDiff I' I ∞ j) (hinj : Function.Injective j)
    (ho : o'.Preserves o j) (hN : range j ⊆ interior N)
    (hdisj : Disjoint (range j) (bandSet b ∪ arcSet a))
    {Kp Km K0 Ki : FramedLink I' M'} (hK : IsKauffmanQuadruple o' Kp Km K0 Ki) :
    IsRelKauffmanQuadruple o N ξ (j '' (Kp : Set M') ∪ (bandSet b ∪ arcSet a))
      (j '' (Km : Set M') ∪ (bandSet b ∪ arcSet a)) (j '' (K0 : Set M') ∪ (bandSet b ∪ arcSet a))
      (j '' (Ki : Set M') ∪ (bandSet b ∪ arcSet a)) := by
  obtain ⟨φ, hφ, ⟨np, bp, hbp, hLp, hover, hunder⟩, ⟨nm, bm, hbm, hLm, hover', hunder'⟩,
    e1, e2, e3, e4, e5, e6, e7⟩ := hK
  obtain ⟨n0, b0, hb0, hL0⟩ := K0.exists_bands
  obtain ⟨ni, bi, hbi, hLi⟩ := Ki.exists_bands
  have hL0 : (K0 : Set M') = bandSet b0 := hL0
  have hLi : (Ki : Set M') = bandSet bi := hLi
  have hp := h.append_comp hj hinj ho hN hdisj hbp
  have hm := h.append_comp hj hinj ho hN hdisj hbm
  have h0 := h.append_comp hj hinj ho hN hdisj hb0
  have hi := h.append_comp hj hinj ho hN hdisj hbi
  refine ⟨⟨_, _, _, _, h0.1, by rw [h0.2, hL0]⟩, ⟨_, _, _, _, hi.1, by rw [hi.2, hLi]⟩, j ∘ φ,
    hφ.comp hj hinj ho, ?_,
    ⟨_, _, _, _, hp.1, by rw [hp.2, hLp], Or.inl (hover.comp_append j b),
      Or.inl (hunder.comp_append j b)⟩,
    ⟨_, _, _, _, hm.1, by rw [hm.2, hLm], Or.inl (hover'.comp_append j b),
      Or.inl (hunder'.comp_append j b)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp]
    exact (image_subset_range _ _).trans hN
  · rw [image_comp, image_comp, image_union_inter_image hinj hdisj, e1]
  · rw [image_comp, image_comp, image_union_inter_image hinj hdisj, e2]
  · rw [image_comp, image_comp, image_union_inter_image hinj hdisj, e3]
  · rw [image_comp, image_comp, image_union_inter_image hinj hdisj, e4]
  · rw [image_comp, image_union_diff_image hinj hdisj, image_union_diff_image hinj hdisj, e5]
  · rw [image_comp, image_union_diff_image hinj hdisj, image_union_diff_image hinj hdisj, e6]
  · rw [image_comp, image_union_diff_image hinj hdisj, image_union_diff_image hinj hdisj, e7]

/-- **A twist of the framing beside a relative framed link.**  Let `b`, `a` parametrise a
relative framed link `L` in the region `N`, and let `j` be a smooth injective
orientation-preserving map into the interior of `N` whose range misses `L`.  The images under `j`
of two framed links related by a positive twist of the framing, each together with `L`, are
relative framed links related by a positive twist of the framing. -/
theorem isRelFramingTwist_image_union {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelBandSystem I N ξ b a)
    {j : M' → W} (hj : ContMDiff I' I ∞ j) (hinj : Function.Injective j)
    (ho : o'.Preserves o j) (hN : range j ⊆ interior N)
    (hdisj : Disjoint (range j) (bandSet b ∪ arcSet a))
    {K K₁ : FramedLink I' M'} (hK : IsFramingTwist o' K K₁) :
    IsRelFramingTwist o N ξ (j '' (K : Set M') ∪ (bandSet b ∪ arcSet a))
      (j '' (K₁ : Set M') ∪ (bandSet b ∪ arcSet a)) := by
  obtain ⟨φ, hφ, ⟨n0, b0, hb0, hL0, hflat⟩, e1, e2, e3⟩ := hK
  obtain ⟨n1, b1, hb1, hL1⟩ := K₁.exists_bands
  have hL1 : (K₁ : Set M') = bandSet b1 := hL1
  have h0 := h.append_comp hj hinj ho hN hdisj hb0
  have h1 := h.append_comp hj hinj ho hN hdisj hb1
  refine ⟨⟨_, _, _, _, h1.1, by rw [h1.2, hL1]⟩, j ∘ φ, hφ.comp hj hinj ho, ?_,
    ⟨_, _, _, _, h0.1, by rw [h0.2, hL0], Or.inl (hflat.comp_append j b)⟩, ?_, ?_, ?_⟩
  · rw [image_comp]
    exact (image_subset_range _ _).trans hN
  · rw [image_comp, image_comp, image_union_inter_image hinj hdisj, e1]
  · rw [image_comp, image_comp, image_union_inter_image hinj hdisj, e2]
  · rw [image_comp, image_union_diff_image hinj hdisj, image_union_diff_image hinj hdisj, e3]

end Embeddings

section Slab

open SlabBand HopfTriple

/-- **A Kauffman quadruple of relative framed links with two framed points.**  In the slab
`|x| ≤ 4` of `ℝ³`, with the two framed points in the planes `x = ±4`, there is a smooth injective
map `φ` of `ℝ³` into the part `z > 1` of the slab such that the images of the two Hopf links and
of the two knots obtained by smoothing their crossing, each together with the straight band from
one framed point to the other, form a Kauffman quadruple of relative framed links.  The image of
every framed link, together with the straight band, is a relative framed link which respects the
directions of the framed points. -/
theorem exists_isRelKauffmanQuadruple_slab :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), Function.Injective φ ∧
      (∀ p, 1 < φ p 2) ∧
      (∀ K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points
          (φ '' (K : Set (EuclideanSpace ℝ (Fin 3))) ∪ SlabBand.band fun _ => 0)) ∧
      IsRelKauffmanQuadruple (Manifold.Orientation.euclidean 3) slab points
        (φ '' (plusLink : Set (EuclideanSpace ℝ (Fin 3))) ∪ SlabBand.band fun _ => 0)
        (φ '' (minusLink : Set (EuclideanSpace ℝ (Fin 3))) ∪ SlabBand.band fun _ => 0)
        (φ '' (zeroLink : Set (EuclideanSpace ℝ (Fin 3))) ∪ SlabBand.band fun _ => 0)
        (φ '' (inftyLink : Set (EuclideanSpace ℝ (Fin 3))) ∪ SlabBand.band fun _ => 0) := by
  have hU : IsOpen {p : EuclideanSpace ℝ (Fin 3) | |p 0| < 4 ∧ 1 < p 2} :=
    isOpen_openSlab.inter (isOpen_lt continuous_const (SlabBand.continuous_apply 2))
  have hx : (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) ∈
      {p : EuclideanSpace ℝ (Fin 3) | |p 0| < 4 ∧ 1 < p 2} := by
    constructor <;> simp
  obtain ⟨φ, h1, h2, h3, -, h5⟩ := exists_contMDiff_injective_preserves
    (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))))
    (hU.mem_nhds hx)
  have hparam := isRelLinkParam_slabBand_slab (f := fun _ => 0) contDiff_const rfl rfl
  have htrans := isTransverseToBoundary_slab hparam.2.2.1 fun _ p => slabBand_apply_zero _ p
  have hset := bandSet_union_arcSet_slabBand fun _ => 0
  have hN : range φ ⊆ interior slab :=
    h5.trans (interior_maximal (fun p hp => le_of_lt hp.1) hU)
  have hdisj : Disjoint (range φ)
      (bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) ∪
        arcSet fun _ : Fin 1 => slabBand fun _ => 0) := by
    rw [hset]
    refine Set.disjoint_left.2 fun p hp hb => ?_
    have h := (h5 hp).2
    rw [hb.2.2] at h
    norm_num at h
  have hdir := isDirectedRelLink_image_union hparam htrans h1 h2 h3 hN hdisj
  have key := isRelKauffmanQuadruple_image_union (hparam.isRelBandSystem htrans) h1 h2 h3 hN hdisj
    isKauffmanQuadruple_hopf
  rw [hset] at hdir key
  exact ⟨φ, h2, fun p => (h5 (mem_range_self p)).2, hdir, key⟩

/-- The straight band twisted once parametrises a relative framed link in the slab, with the
same two framed points as the straight band. -/
theorem isRelLinkParam_twistedStrip_slab :
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => fun p : ℝ × ℝ =>
        twistedStrip (8 * p.1 - 4, p.2)) := by
  have h4 : twistAngle 4 = 2 * Real.pi := twistAngle_of_ge (by norm_num)
  have h := isRelLinkParam_turnedBand contDiff_twistAngle (twistAngle_of_le (by norm_num))
    (ε := 1) (by rw [h4, Real.cos_two_pi]) (by rw [h4, Real.sin_two_pi])
  simp only [one_mul] at h
  exact h

/-- The straight band twisted once is transverse to the boundary of the slab. -/
theorem isTransverseToBoundary_twistedStrip_slab :
    IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab
      (fun _ : Fin 1 => fun p : ℝ × ℝ => twistedStrip (8 * p.1 - 4, p.2)) :=
  isTransverseToBoundary_turnedBand contDiff_twistAngle

/-- The straight band of the slab, and the same band twisted once, respect the directions of the two
framed points. -/
theorem isDirectedRelLink_band_slab :
    IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points (SlabBand.band fun _ => 0) ∧
      IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points
        ((fun p : ℝ × ℝ => twistedStrip (8 * p.1 - 4, p.2)) ''
          (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
  constructor
  · have h := isRelLinkParam_slabBand_slab (f := fun _ => 0) contDiff_const rfl rfl
    rw [← bandSet_union_arcSet_slabBand]
    exact h.isDirectedRelLink
      (isTransverseToBoundary_slab h.2.2.1 fun _ p => slabBand_apply_zero _ p)
  · have hb : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) = ∅ := by
      ext x
      simp [bandSet]
    have h := isRelLinkParam_twistedStrip_slab.isDirectedRelLink
      isTransverseToBoundary_twistedStrip_slab
    rwa [hb, empty_union, arcSet_fin_one] at h

/-- **A positive twist of the framing of a component with end points.**  In the slab `|x| ≤ 4`
of `ℝ³`, with the two framed points in the planes `x = ±4`, the straight band from one framed
point to the other, and the same band with one full right-handed turn about its core, are
relative framed links related by a positive twist of the framing.  The twist is made in the
standard cube on the rectangle itself. -/
theorem isRelFramingTwist_band :
    IsRelFramingTwist (Manifold.Orientation.euclidean 3) slab points (SlabBand.band fun _ => 0)
      ((fun p : ℝ × ℝ => twistedStrip (8 * p.1 - 4, p.2)) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
  have hb : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) = ∅ := by
    ext x
    simp [bandSet]
  have hcube : ∀ p : EuclideanSpace ℝ (Fin 3), |p 1| ≤ 1 / 4 → |p 2| ≤ 1 / 4 →
      (p ∈ standardBall ↔ |p 0| ≤ 3) := fun p h1 h2 => by
    constructor
    · exact fun h => h 0
    · intro h k
      fin_cases k
      · exact h
      · exact h1.trans (by norm_num)
      · exact h2.trans (by norm_num)
  have htw : ∀ x t : ℝ, |t| ≤ 1 →
      |twistedStrip (x, t) 1| ≤ 1 / 4 ∧ |twistedStrip (x, t) 2| ≤ 1 / 4 := fun x t ht => by
    have h := (twistedStrip_dist_axis x t).2
    have ht2 : (t / 4) ^ 2 ≤ (1 / 4) ^ 2 := by
      have := abs_le.1 ht
      nlinarith
    constructor
    · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (twistedStrip (x, t) 2)]) (by norm_num)
        |> abs_le.2
    · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (twistedStrip (x, t) 1)]) (by norm_num)
        |> abs_le.2
  have hparam := isRelLinkParam_slabBand_slab (f := fun _ => 0) contDiff_const rfl rfl
  refine ⟨⟨0, 1, _, _, isRelLinkParam_twistedStrip_slab.isRelBandSystem
      isTransverseToBoundary_twistedStrip_slab, by rw [hb, empty_union, arcSet_fin_one]⟩,
    id, isOrientedBall_id, ?_,
    ⟨0, 1, _, _, hparam.isRelBandSystem
      (isTransverseToBoundary_slab hparam.2.2.1 fun _ p => slabBand_apply_zero _ p),
      (bandSet_union_arcSet_slabBand _).symm,
      Or.inr ⟨0, 1 / 2, 1 / 8, 1, by norm_num, abs_one, fun t ht s _ => ⟨?_, ?_, ?_⟩⟩⟩, ?_, ?_, ?_⟩
  · rw [image_id]
    have hsub : {q : EuclideanSpace ℝ (Fin 3) | |q 0| < 4} ⊆ slab :=
      fun q (hq : |q 0| < 4) => show |q 0| ≤ 4 from le_of_lt hq
    intro p hp
    exact interior_maximal hsub isOpen_openSlab (lt_of_le_of_lt (hp 0) (by norm_num))
  · linarith [ht.1]
  · linarith [ht.2]
  · ext k
    fin_cases k
    · simp [slabBand, flatStrip]
      ring
    · simp [slabBand, flatStrip]
    · simp [slabBand, flatStrip]
  · rw [image_id, image_id, image_flatStrip_stripDomain]
    ext p
    simp only [SlabBand.band, mem_inter_iff, mem_ofPred_eq, sub_zero]
    constructor
    · rintro ⟨⟨-, h1, h2⟩, hB⟩
      exact ⟨⟨h1, h2⟩, hB⟩
    · rintro ⟨⟨h1, h2⟩, hB⟩
      exact ⟨⟨(hB 0).trans (by norm_num), h1, h2⟩, hB⟩
  · rw [image_id, image_id]
    ext p
    simp only [mem_inter_iff, mem_image, Prod.exists, mem_prod, mem_Icc]
    constructor
    · rintro ⟨⟨s, t, ⟨-, ht⟩, rfl⟩, hB⟩
      exact ⟨⟨8 * s - 4, t, abs_le.2 ht, rfl⟩, hB⟩
    · rintro ⟨⟨x, t, ht, rfl⟩, hB⟩
      have hx : |x| ≤ 3 := by
        have := hB 0
        rwa [(twistedStrip_dist_axis x t).1] at this
      have hx' := abs_le.1 hx
      refine ⟨⟨(x + 4) / 8, t, ⟨⟨by linarith, by linarith⟩, abs_le.1 ht⟩, ?_⟩, hB⟩
      rw [show 8 * ((x + 4) / 8) - 4 = x by ring]
  · rw [image_id]
    ext p
    simp only [mem_sdiff, mem_image, Prod.exists, mem_prod, mem_Icc, SlabBand.band,
      mem_ofPred_eq, sub_zero]
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, hB⟩
      have h3 : 3 < |p 0| := by
        by_contra hle
        exact hB ((hcube p h1 (by rw [h2]; norm_num)).2 (not_lt.1 hle))
      have h0' := abs_le.1 h0
      have h1' := abs_le.1 h1
      refine ⟨⟨(p 0 + 4) / 8, 4 * p 1, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
        ?_⟩, hB⟩
      rw [show 8 * ((p 0 + 4) / 8) - 4 = p 0 by ring,
        twistedStrip_eq_flatStrip (by linarith : (1 : ℝ) ≤ |p 0|)]
      ext k
      fin_cases k <;> simp [flatStrip, h2]
    · rintro ⟨⟨s, t, ⟨⟨hs0, hs1⟩, ht⟩, rfl⟩, hB⟩
      have hbd := htw (8 * s - 4) t (abs_le.2 ht)
      have h3 : 3 < |8 * s - 4| := by
        by_contra hle
        refine hB ((hcube _ hbd.1 hbd.2).2 ?_)
        rw [(twistedStrip_dist_axis _ _).1]
        exact not_lt.1 hle
      refine ⟨?_, hB⟩
      rw [twistedStrip_eq_flatStrip (by linarith : (1 : ℝ) ≤ |8 * s - 4|)]
      have e0 : flatStrip (8 * s - 4, t) 0 = 8 * s - 4 := by simp [flatStrip]
      have e1 : flatStrip (8 * s - 4, t) 1 = t / 4 := by simp [flatStrip]
      have e2 : flatStrip (8 * s - 4, t) 2 = 0 := by simp [flatStrip]
      rw [e0, e1, e2]
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩,
        abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩

end Slab

section TwistSense

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- Without framed points a twist of the framing inside a region is a twist of the framing of
framed links of the whole manifold. -/
theorem isFramingTwist_of_isRelFramingTwist {o : Manifold.Orientation I W} {N : Set W}
    {ξ : Fin 0 → ℝ → W} {L L' : FramedLink I W}
    (h : IsRelFramingTwist o N ξ (L : Set W) (L' : Set W)) : IsFramingTwist o L L' := by
  obtain ⟨-, φ, hφ, -, ⟨n, m, b, a, hp, hL, hflat⟩, h1, h2, h3⟩ := h
  rw [isRelBandSystem_fin_zero_iff] at hp
  obtain rfl := hp.eq_zero_of_fin_zero
  refine ⟨φ, hφ, ⟨n, b, hp.1, ?_, hflat.resolve_right fun ⟨j, _⟩ => j.elim0⟩, h1, h2, h3⟩
  rw [hL, arcSet_fin_zero, union_empty]

/-- **A positive twist is one full right-handed turn.**  For a twist of the framing inside any
region of `ℝ³`, without framed points, the total framing rises by exactly `1`: a left-handed turn
would lower it by `1`, and two turns would raise it by `2`. -/
theorem IsRelFramingTwist.framing_eq {N : Set (EuclideanSpace ℝ (Fin 3))}
    {ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)}
    {L L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : IsRelFramingTwist (Manifold.Orientation.euclidean 3) N ξ
      (L : Set (EuclideanSpace ℝ (Fin 3))) (L' : Set (EuclideanSpace ℝ (Fin 3)))) :
    L'.framing = L.framing + 1 :=
  (isFramingTwist_of_isRelFramingTwist h).framing_eq

open SlabBand in
/-- **The twist of a component with end points is a whole turn.**  There is an angle that rises
continuously and monotonically from `0` to `2π` such that the straight band of the slab, and the
band between the same framed points whose cross-section at `x` lies at this angle from the
`y`-axis towards the `z`-axis, are related by a positive twist of the framing. -/
theorem isRelFramingTwist_band_turns :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ Monotone θ ∧ (∀ t ≤ (-1 : ℝ), θ t = 0) ∧
      (∀ t, 1 ≤ t → θ t = 2 * Real.pi) ∧
      IsRelFramingTwist (Manifold.Orientation.euclidean 3) slab points (SlabBand.band fun _ => 0)
        ((fun p : ℝ × ℝ => (!₂[8 * p.1 - 4, p.2 / 4 * Real.cos (θ (8 * p.1 - 4)),
            p.2 / 4 * Real.sin (θ (8 * p.1 - 4))] : EuclideanSpace ℝ (Fin 3))) ''
          (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
  ⟨twistAngle, contDiff_twistAngle.continuous, monotone_twistAngle, fun _ => twistAngle_of_le,
    fun _ => twistAngle_of_ge, isRelFramingTwist_band⟩

open SlabBand in
/-- Every parametrisation of the straight band of the slab as a relative framed link consists of
rectangles only: the band is connected and has an end on a framed point. -/
theorem eq_zero_of_bandSet_union_arcSet_eq_band {n m : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hp : IsRelBandSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points b a)
    (hL : SlabBand.band (fun _ => 0) = bandSet b ∪ arcSet a) : n = 0 := by
  obtain ⟨⟨δ, -, hb, -, hsm, -, -, hba, -, -, hall⟩, -⟩ := hp
  by_contra hn
  have hcb : IsClosed (bandSet b) := by
    rw [bandSet_eq_iUnion]
    exact isClosed_iUnion_of_finite fun i => (hb.isCompact_band i).isClosed
  have hca : IsClosed (arcSet a) := by
    have e : arcSet a = ⋃ j, a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
      ext x
      simp only [arcSet, mem_iUnion, mem_image, mem_prod, mem_Icc, Prod.exists, mem_ofPred_eq,
        abs_le]
      constructor
      · rintro ⟨j, s, t, h0, h1, ht, rfl⟩
        exact ⟨j, s, t, ⟨⟨h0, h1⟩, ht⟩, rfl⟩
      · rintro ⟨j, s, t, ⟨⟨h0, h1⟩, ht⟩, rfl⟩
        exact ⟨j, s, t, h0, h1, ht, rfl⟩
    rw [e]
    exact isClosed_iUnion_of_finite fun j =>
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hsm j).continuousOn).isClosed
  have hpre : IsPreconnected (SlabBand.band fun _ => 0) := by
    have h : IsPreconnected (slabBand (fun _ => 0) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
      (isPreconnected_Icc.prod isPreconnected_Icc).image _
        (contDiff_slabBand contDiff_const).continuous.continuousOn
    rwa [image_slabBand] at h
  obtain ⟨j, hj⟩ := hall ⟨0, by norm_num⟩
  have h1 : (SlabBand.band (fun _ => 0) ∩ bandSet b).Nonempty := by
    refine ⟨b ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 0), ?_, ⟨_, 0, 0, by norm_num, rfl⟩⟩
    rw [hL]
    exact Or.inl ⟨_, 0, 0, by norm_num, rfl⟩
  have h2 : (SlabBand.band (fun _ => 0) ∩ arcSet a).Nonempty := by
    refine ⟨a j (0, 0), ?_, ⟨j, 0, 0, le_rfl, zero_le_one, by norm_num, rfl⟩⟩
    rw [hL]
    exact Or.inr ⟨j, 0, 0, le_rfl, zero_le_one, by norm_num, rfl⟩
  obtain ⟨x, -, ⟨i, s, t, ht, rfl⟩, ⟨j', s', t', h0, h1, ht', heq⟩⟩ :=
    isPreconnected_closed_iff.1 hpre _ _ hcb hca hL.subset h1 h2
  exact hba i j' s t ht (s', t') ⟨⟨h0, h1⟩, abs_le.1 ht'⟩ heq.symm

open SlabBand in
/-- **The sense of a twist of a component with end points, measured by the Kauffman bracket.**
Whatever coordinate ball is used, a link obtained from the straight band of the slab by a positive
twist has bracket class `-A³` times that of the band, the factor of a positive kink; a negative
kink would give `-A⁻³`. -/
theorem relSkeinModule_mk_framingTwist_band (R : Type*) [CommRing R] (A : Rˣ)
    {L' : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsRelFramingTwist (Manifold.Orientation.euclidean 3) slab points
      (SlabBand.band fun _ => 0) L') :
    RelSkeinModule.mk (Manifold.Orientation.euclidean 3) slab points R A L' =
      -((A : R) ^ 3 • RelSkeinModule.mk (Manifold.Orientation.euclidean 3) slab points R A
        (SlabBand.band fun _ => 0)) := by
  obtain ⟨-, n, m, b, a, hp, -⟩ := isDirectedRelLink_band_slab.1
  have hconv : Convex ℝ slab := by
    have hpre : slab = (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ⁻¹' Icc (-4) 4 :=
      Set.ext fun p => show |p 0| ≤ 4 ↔ _ from abs_le
    rw [hpre]
    exact (convex_Icc _ _).linear_preimage _
  have hzero : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior slab :=
    mem_interior.2 ⟨{p | |p 0| < 4}, fun p (h : |p 0| < 4) => show |p 0| ≤ 4 from h.le,
      isOpen_openSlab, by simp⟩
  exact (FurtherNotions.TransverseEnds.isPushable_of_convex hconv ⟨0, hzero⟩).mk_eq_neg_pow_three_smul
    (hp.isFramedPoints fun _ _ h => (points_eq_imp h).1) (fun i t _ => points_mem_slab i t) h R A

end TwistSense

section Generators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- **The classes of the generators are isotopy classes.**  Two relative framed links have the same
class exactly when they are isotopic, whether the framed points are directed or not. -/
theorem relLinkClassOf_mk_eq_iff {directed : Prop} {L L' : RelLinkOf I N ξ directed} :
    (Quot.mk _ L : RelLinkClassOf I N ξ directed) = Quot.mk _ L' ↔
      RelIsotopic I N ξ ⟨L.1, L.2.1⟩ ⟨L'.1, L'.2.1⟩ :=
  Quot.eq.trans (Equivalence.eqvGen_iff
    ⟨fun _ => .refl _, fun h => .symm _ _ h, fun h h' => .trans _ _ _ h h'⟩)

/-- **Isotopy of the generators is ambient isotopy fixing the boundary.**  In a 3-manifold with
boundary two generators have the same class exactly when one is carried to the other by the end of a
smooth family of diffeomorphisms which starts at the identity and fixes every point of the
boundary. -/
theorem relLinkClassOf_mk_eq_iff_ambient {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 3) W] [T2Space W] [IsManifold (𝓡∂ 3) ∞ W] {k : ℕ}
    {ξ : Fin k → ℝ → W} {directed : Prop} {L L' : RelLinkOf (𝓡∂ 3) (univ : Set W) ξ directed} :
    (Quot.mk _ L : RelLinkClassOf (𝓡∂ 3) univ ξ directed) = Quot.mk _ L' ↔
      ∃ Φ : ℝ → W ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ W,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun z : ℝ × W => Φ z.1 z.2) ∧
        (∀ x, Φ 0 x = x) ∧ (∀ u, ∀ x ∈ (𝓡∂ 3).boundary W, Φ u x = x) ∧ Φ 1 '' L.1 = L'.1 :=
  relLinkClassOf_mk_eq_iff.trans relIsotopic_iff_ambient

/-- An isotopy keeps the directions: of two isotopic relative framed links both respect the
directions of the framed points or neither does.  So for directed framed points the classes of the
generators are isotopy classes of all relative framed links. -/
theorem RelIsotopic.isDirectedRelLink_iff (hξ : IsFramedPoints I N ξ) {L L' : RelLink I N ξ}
    (h : RelIsotopic I N ξ L L') :
    IsDirectedRelLink I N ξ L.1 ↔ IsDirectedRelLink I N ξ L'.1 := by
  induction h with
  | rel L L' h =>
    exact ⟨fun hL => ⟨L'.2, (h.toDirected hξ hL.2).isRelLink.2⟩,
      fun hL => ⟨L.2, (h.reverse.toDirected hξ hL.2).isRelLink.2⟩⟩
  | refl L => exact Iff.rfl
  | symm L L' _ ih => exact ih.symm
  | trans L L' L'' _ _ ih ih' => exact ih.trans ih'

/-- **A half twist is a matter of directions.**  There is an angle that rises continuously and
monotonically from `0` to `π` such that the band across the slab with this angle between its
cross-sections and the `y`-axis is a relative framed link with the two framed points of the straight
band, so a generator of the module, and no generator for the directed framed points: it runs through
the second one in the wrong direction. -/
theorem exists_halfTwist_forall_ne :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ Monotone θ ∧ (∀ t ≤ (-1 : ℝ), θ t = 0) ∧
      (∀ t, 1 ≤ t → θ t = Real.pi) ∧
      (∃ L : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) SlabBand.slab SlabBand.points False,
        L.1 = (fun p : ℝ × ℝ => (!₂[8 * p.1 - 4, p.2 / 4 * Real.cos (θ (8 * p.1 - 4)),
            p.2 / 4 * Real.sin (θ (8 * p.1 - 4))] : EuclideanSpace ℝ (Fin 3))) ''
          (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      ∀ L : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) SlabBand.slab SlabBand.points True,
        L.1 ≠ (fun p : ℝ × ℝ => (!₂[8 * p.1 - 4, p.2 / 4 * Real.cos (θ (8 * p.1 - 4)),
            p.2 / 4 * Real.sin (θ (8 * p.1 - 4))] : EuclideanSpace ℝ (Fin 3))) ''
          (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hθ : ContDiff ℝ ∞ fun t => twistAngle t / 2 := contDiff_twistAngle.div_const 2
  have h4 : twistAngle 4 / 2 = Real.pi := by
    rw [twistAngle_of_ge (by norm_num)]
    ring
  have hp := SlabBand.isRelLinkParam_turnedBand hθ (by simp [twistAngle_of_le]) (ε := -1)
    (by rw [h4, Real.cos_pi]) (by rw [h4, Real.sin_pi])
  have hd := hp.isDirectedRelLink (SlabBand.isTransverseToBoundary_turnedBand hθ)
  rw [HalfPlaneBand.bandSet_elim0, empty_union, arcSet_fin_one] at hd
  have hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) SlabBand.slab SlabBand.points := by
    obtain ⟨-, n, m, b, a, hp, -⟩ := isDirectedRelLink_band_slab.1
    exact hp.isFramedPoints fun _ _ h => (SlabBand.points_eq_imp h).1
  have hred : (fun (i : Fin 2) t => SlabBand.points i ((![1, -1] : Fin 2 → ℝ) i * t)) =
      ![SlabBand.leftPoint, fun t => SlabBand.rightPoint (-1 * t)] := by
    ext i t
    fin_cases i <;> simp [SlabBand.points]
  have hL := hd.1
  rw [← hred, isRelLink_redirect_iff fun i => by fin_cases i <;> simp] at hL
  refine ⟨fun t => twistAngle t / 2, hθ.continuous,
    fun t t' h => div_le_div_of_nonneg_right (monotone_twistAngle h) two_pos.le, fun t h => ?_,
    fun t h => ?_, ⟨⟨_, hL, False.elim⟩, rfl⟩, fun L h => ?_⟩
  · simp [twistAngle_of_le h]
  · simp only [twistAngle_of_ge h]
    ring
  · have hneg : (fun (i : Fin 2) (t : ℝ) =>
        (![SlabBand.leftPoint, fun t => SlabBand.rightPoint (-1 * t)] : Fin 2 → ℝ → _) i (-t)) =
        ![fun t => SlabBand.points 0 (-t), SlabBand.points 1] := by
      ext i t
      fin_cases i <;> simp [SlabBand.points]
    rw [← isDirectedRelLink_comp_neg, hneg] at hd
    exact (hL.isDirectedRelLink_iff_not hξ).1 (h ▸ L.2.2 trivial) hd

attribute [local instance] HalfPlaneBand.t2Space_euclideanHalfSpace in
/-- **A tangent band is excluded.**  In the thickened half-plane there are two framed points and a
band between them which satisfies every condition on the bands of a relative framed link except for
transversality to the boundary, and it is no generator. -/
theorem exists_tangentBand_forall_ne (directed : Prop) :
    ∃ (ξ : Fin 2 → ℝ → EuclideanHalfSpace 2 × ℝ) (a : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ),
      IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ ∧
      IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ Fin.elim0 (fun _ : Fin 1 => a) ∧
      ∀ L : RelLinkOf ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ directed,
        L.1 ≠ bandSet Fin.elim0 ∪ arcSet fun _ : Fin 1 => a :=
  ⟨HalfPlaneBand.tangentPoints, HalfPlaneBand.tangentBand, isFramedPoints_tangentPoints,
    isRelLinkParam_tangentBand, fun L h => not_isRelLink_tangentBand (by
      have h1 := L.2.1
      rwa [h, HalfPlaneBand.bandSet_elim0, empty_union, arcSet_fin_one] at h1)⟩

/-- **No generator ends on a sharp edge.**  The region `|x| ≤ 4`, `|z| ≤ (16 - x²)²` of `ℝ³` has
sharp edges along the lines `x = ±4`, `z = 0`.  Every band in it which ends on one of them is
tangent to the boundary, so there is no generator with one framed point on each edge. -/
theorem isEmpty_relLinkOf_sharpEdge (directed : Prop) :
    IsEmpty (RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | |p 0| ≤ 4 ∧ |p 2| ≤ (16 - p 0 ^ 2) ^ 2} SlabBand.points
      directed) := by
  refine ⟨fun L => ?_⟩
  obtain ⟨n, m, b, a, ⟨⟨δ, -, hp⟩, ht⟩, -⟩ := L.2.1
  obtain ⟨-, -, hsm, -, -, -, hN, -, hall⟩ := hp
  obtain ⟨j, hj⟩ := hall 0
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  -- the end `s = c` of the band `j` lies on the edge `x = -4`, and `(ε, 0)` points into the band
  obtain ⟨c, ε, hc, hε, hcε, h0⟩ : ∃ c ε : ℝ, (c = 0 ∨ c = 1) ∧ ε ≠ 0 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (c + u * ε, (0 : ℝ)) ∈ S) ∧ a j (c, 0) = SlabBand.points 0 0 := by
    rcases hj with h | h
    · exact ⟨0, 1, Or.inl rfl, one_ne_zero, fun u hu => ⟨by simpa using hu, by simp⟩,
        by simpa using h⟩
    · exact ⟨1, -1, Or.inr rfl, by norm_num,
        fun u hu => ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩, by simp⟩, by simpa using h⟩
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hq : (c, (0 : ℝ)) ∈ S := by simpa using hcε 0 hz
  have hsj : ContDiffOn ℝ ∞ (a j) S := contMDiffOn_iff_contDiffOn.1 (hsm j)
  -- the path `g` along the middle of the band, and the height `s` of the boundary above it
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => a j (c + u * ε, 0)
  let w : ℝ → ℝ := fun u => 16 - g u 0 ^ 2
  let s : ℝ → ℝ := fun u => w u ^ 2 - g u 2
  have hgs : ContDiffOn ℝ ∞ g (Icc 0 1) := hsj.comp (by fun_prop) hcε
  have hws : ContDiffOn ℝ ∞ w (Icc 0 1) :=
    contDiffOn_const.sub (((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hgs).pow 2)
  have hss : ContDiffOn ℝ ∞ s (Icc 0 1) :=
    (hws.pow 2).sub ((EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hgs)
  have hgN : ∀ u ∈ Icc (0 : ℝ) 1, |g u 0| ≤ 4 ∧ |g u 2| ≤ w u ^ 2 := fun u hu =>
    (hN j _ (hcε u hu)).1
  have hg0 : g 0 = a j (c, 0) := by simp [g]
  have hw0 : w 0 = 0 := by
    have h1 : g 0 0 = -4 := by
      rw [hg0, h0]
      simp [SlabBand.points]
    simp only [w, h1]
    norm_num
  have hs0 : s 0 = 0 := by
    have h1 := (hgN 0 hz).2
    rw [hw0] at h1
    have h2 : g 0 2 = 0 := by simpa using h1
    simp [s, hw0, h2]
  -- the boundary leaves the band with velocity zero
  have hs' : HasDerivWithinAt s 0 (Icc 0 1) 0 := by
    have hw' : HasDerivWithinAt (fun u => w u ^ 2) 0 (Icc 0 1) 0 := by
      simpa [hw0] using (hws.differentiableOn (by simp) 0 hz).hasDerivWithinAt.fun_pow 2
    rw [hasDerivWithinAt_iff_isLittleO] at hw' ⊢
    simp only [hw0, hs0, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hw' ⊢
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 2 ?_) hw'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h1 := abs_le.1 (hgN u hu).2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (w u)), abs_le]
    constructor <;> simp only [s] <;> linarith [h1.1, h1.2, sq_nonneg (w u)]
  have hsl : HasDerivWithinAt g (fderivWithin ℝ (a j) S (c, 0) (ε, 0)) (Icc 0 1) 0 := by
    have h1 : HasDerivWithinAt (fun u : ℝ => (c + u * ε, (0 : ℝ))) (ε, 0) (Icc 0 1) 0 := by
      refine HasDerivWithinAt.prodMk ?_ (hasDerivWithinAt_const _ _ _)
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ε).const_add c).hasDerivWithinAt
    exact (hsj.differentiableOn (by simp) _ hq).hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0 h1
      hcε (by simp)
  have hd := hsl.fun_add (hs'.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  rw [zero_smul, add_zero] at hd
  refine ht j (c, 0) hq hc (c + 1 * ε, 0) (hcε 1 ⟨zero_le_one, le_rfl⟩) (by simpa using hε)
    (fun u => g u + s u • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ?_ (fun u hu => ?_) ?_ ?_
  · exact contMDiffOn_iff_contDiffOn.2 (hgs.add (hss.smul contDiffOn_const))
  · -- the points of the path are boundary points: the region ends above them
    rw [regionBoundary_of_boundaryless]
    have e0 : ∀ t : ℝ, (g u + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = g u 0 := by simp
    have e2 : ∀ t : ℝ, (g u + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = g u 2 + t := by
      simp
    have hmem : ∀ t : ℝ, g u + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
        {p : EuclideanSpace ℝ (Fin 3) | |p 0| ≤ 4 ∧ |p 2| ≤ (16 - p 0 ^ 2) ^ 2} ↔
          |g u 2 + t| ≤ w u ^ 2 := fun t => by
      rw [mem_ofPred_eq, e0, e2]
      exact and_iff_right (hgN u hu).1
    refine ⟨subset_closure ((hmem _).2 ?_), fun hint => ?_⟩
    · simp only [s, add_sub_cancel, abs_pow, sq_abs, le_refl]
    · have hcont : Continuous fun t : ℝ => g u + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        fun_prop
      obtain ⟨t, h1, h2⟩ := ((hcont.tendsto (s u)).mono_left nhdsWithin_le_nhds |>.eventually
        (mem_interior_iff_mem_nhds.1 hint) |>.and (self_mem_nhdsWithin (s := Ioi (s u)))).exists
      have h3 := (abs_le.1 ((hmem t).1 h1)).2
      have h4 : s u < t := h2
      simp only [s] at h4
      linarith
  · simp only [hs0, zero_smul, add_zero, hg0]
  · have hv := congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => D 1)
      (hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc one_pos 0 hz))
    rw [mfderivWithin_eq_fderivWithin, mfderivWithin_eq_fderivWithin]
    refine hv.trans ?_
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, Prod.mk_sub_mk, one_mul,
      add_sub_cancel_left, sub_zero]
    rfl

end Generators

section Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- The framed link underlying a relative framed link without framed points in the whole
manifold. -/
def RelLinkOf.toFramedLink {ξ : Fin 0 → ℝ → W} {directed : Prop} (L : RelLinkOf I univ ξ directed) :
    FramedLink I W :=
  RelLink.toFramedLink ⟨L.1, L.2.1⟩

/-- Without framed points and with the whole manifold as region, the isotopy classes of relative
framed links are the isotopy classes of framed links of `Skein.LinkClass`. -/
def relLinkClassOfEquiv (ξ : Fin 0 → ℝ → W) (directed : Prop) :
    RelLinkClassOf I univ ξ directed ≃ LinkClass I W :=
  (Quot.congr (Equiv.subtypeEquivRight fun _ =>
    and_iff_left_of_imp fun h _ => isDirectedRelLink_fin_zero_iff.2 h)
    fun _ _ => Iff.rfl).trans (relLinkClassEquiv ξ)

namespace RelKauffmanSkeinModule

variable (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
  (R : Type*) [CommRing R] (a x : Rˣ) {directed : Prop}

/-- The quotient map onto the relative Kauffman skein module kills the Kauffman relators. -/
theorem mkQ_eq_zero {r : RelLinkClassOf I N ξ directed →₀ R}
    (hr : r ∈ relKauffmanRelators o N ξ R a x directed) :
    (Submodule.span R (relKauffmanRelators o N ξ R a x directed)).mkQ r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hr)

/-- Isotopic relative framed links have the same class in the relative Kauffman skein module. -/
theorem mk_eq_of_relIsotopic {L L' : RelLinkOf I N ξ directed}
    (h : RelIsotopic I N ξ ⟨L.1, L.2.1⟩ ⟨L'.1, L'.2.1⟩) :
    mk o N ξ R a x L = mk o N ξ R a x L' :=
  congrArg (fun c : RelLinkClassOf I N ξ directed =>
    (Submodule.span R (relKauffmanRelators o N ξ R a x directed)).mkQ (Finsupp.single c (1 : R)))
    (Quot.sound h)

/-- The Kauffman skein relation in the module: `[L₊] + [L₋] = x ([L₀] + [L∞])` for a Kauffman
quadruple of relative framed links. -/
theorem mk_quadruple {Lp Lm L0 Li : RelLinkOf I N ξ directed}
    (h : IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1) :
    mk o N ξ R a x Lp + mk o N ξ R a x Lm =
      (x : R) • (mk o N ξ R a x L0 + mk o N ξ R a x Li) := by
  have h0 := mkQ_eq_zero o N ξ R a x (Or.inl ⟨Lp, Lm, L0, Li, h, rfl⟩)
  rw [map_sub, map_add, map_smul, map_add, sub_eq_zero] at h0
  exact h0

/-- The framing relation in the module: `[L⁽¹⁾] = a [L]` for a positive twist of the framing of
relative framed links. -/
theorem mk_framingTwist {L L' : RelLinkOf I N ξ directed} (h : IsRelFramingTwist o N ξ L.1 L'.1) :
    mk o N ξ R a x L' = (a : R) • mk o N ξ R a x L := by
  have h0 := mkQ_eq_zero o N ξ R a x (Or.inr (Or.inl ⟨L, L', h, rfl⟩))
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact h0

/-- The empty-link relation in the module: `x [T₁] = (a + a⁻¹ - x) [∅]` for the empty link and
every trivial framed knot `T₁`, its union with a trivial framed knot.  The empty set is a
relative framed link only when there are no framed points. -/
theorem smul_mk_trivialKnot {L T : RelLinkOf I N ξ directed} (hL : L.1 = ∅)
    (h : IsRelTrivialUnion o N ξ L.1 T.1) :
    (x : R) • mk o N ξ R a x T =
      ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • mk o N ξ R a x L := by
  have h0 := mkQ_eq_zero o N ξ R a x (Or.inr (Or.inr ⟨L, T, hL, h, rfl⟩))
  rw [map_sub, map_smul, map_smul, sub_eq_zero] at h0
  exact h0.symm

/-- With framed points there are no relations between trivial framed knots and the empty link, which
is then no relative framed link. -/
theorem trivialComponentRelations_eq_empty (ξ : Fin (k + 1) → ℝ → W) (directed : Prop) :
    trivialComponentRelations o N ξ R a x directed = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨L, _, hL, _⟩ => not_isRelLink_empty N ξ (hL ▸ L.2.1)

/-- The value of the trivial framed knot in the module: `[T₁] = ((a + a⁻¹) x⁻¹ - 1) [∅]`, that
is `T₁ = ((a + a⁻¹ - x) / x) ∅`. -/
theorem mk_trivialKnot {L T : RelLinkOf I N ξ directed} (hL : L.1 = ∅)
    (h : IsRelTrivialUnion o N ξ L.1 T.1) :
    mk o N ξ R a x T =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o N ξ R a x L := by
  have h0 := congrArg (fun v => ((x⁻¹ : Rˣ) : R) • v) (smul_mk_trivialKnot o N ξ R a x hL h)
  simp only [smul_smul] at h0
  rw [Units.inv_mul, one_smul] at h0
  rw [h0]
  congr 1
  have hx : ((x⁻¹ : Rˣ) : R) * (x : R) = 1 := Units.inv_mul x
  linear_combination (-1 : R) * hx

variable (directed) in
/-- The classes of relative framed links span the relative Kauffman skein module. -/
theorem span_range_mk :
    Submodule.span R (Set.range (mk o N ξ R a x (directed := directed))) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨v, rfl⟩ :=
    Submodule.mkQ_surjective (Submodule.span R (relKauffmanRelators o N ξ R a x directed)) y
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add v w hv hw =>
    rw [map_add]
    exact Submodule.add_mem _ hv hw
  | single c r =>
    obtain ⟨L⟩ := c
    have : (Submodule.span R (relKauffmanRelators o N ξ R a x directed)).mkQ
        (Finsupp.single (Quot.mk _ L) r) = r • mk o N ξ R a x L := by
      show _ = r • (Submodule.span R (relKauffmanRelators o N ξ R a x directed)).mkQ
        (Finsupp.single (Quot.mk _ L) 1)
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, rfl⟩)

/-- **Universal property of the relative Kauffman skein module.**  A function `f` on relative
framed links with values in an `R`-module which takes the same value on isotopic links and
satisfies `f L₊ + f L₋ = x • (f L₀ + f L∞)` for every Kauffman quadruple and `f L⁽¹⁾ = a • f L`
for every positive twist of the framing, and `x • f T₁ = (a + a⁻¹ - x) • f ∅` for the empty
link and every trivial framed knot `T₁`, is induced by exactly one linear map on the relative
Kauffman skein module. -/
theorem existsUnique_lift {P : Type*} [AddCommGroup P] [Module R P]
    (f : RelLinkOf I N ξ directed → P)
    (hiso : ∀ L L' : RelLinkOf I N ξ directed,
      RelIsotopic I N ξ ⟨L.1, L.2.1⟩ ⟨L'.1, L'.2.1⟩ → f L = f L')
    (hquad : ∀ Lp Lm L0 Li : RelLinkOf I N ξ directed,
      IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1 → f Lp + f Lm = (x : R) • (f L0 + f Li))
    (htwist : ∀ L L' : RelLinkOf I N ξ directed,
      IsRelFramingTwist o N ξ L.1 L'.1 → f L' = (a : R) • f L)
    (hempty : ∀ L T : RelLinkOf I N ξ directed, L.1 = ∅ → IsRelTrivialUnion o N ξ L.1 T.1 →
      (x : R) • f T = ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • f L) :
    ∃! Φ : RelKauffmanSkeinModule o N ξ R a x directed →ₗ[R] P,
      ∀ L, Φ (mk o N ξ R a x L) = f L := by
  let F : (RelLinkClassOf I N ξ directed →₀ R) →ₗ[R] P :=
    Finsupp.linearCombination R (Quot.lift f hiso)
  have hs : ∀ L : RelLinkOf I N ξ directed, F (Finsupp.single (Quot.mk _ L) 1) = f L := fun L => by
    simp only [F, Finsupp.linearCombination_single, one_smul]
  have hker : Submodule.span R (relKauffmanRelators o N ξ R a x directed) ≤ LinearMap.ker F := by
    rw [Submodule.span_le]
    rintro r (⟨Lp, Lm, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩ | ⟨L, T, hL, h, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, map_smul, map_add, hs, hs, hs,
        hs, hquad Lp Lm L0 Li h, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hs, hs, htwist L L' h, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, map_smul, hs, hs,
        hempty L T hL h, sub_self]
  refine ⟨(Submodule.span R (relKauffmanRelators o N ξ R a x directed)).liftQ F hker, hs, ?_⟩
  intro Φ hΦ
  apply LinearMap.ext_on_range (span_range_mk o N ξ R a x directed)
  intro L
  rw [hΦ L]
  exact (hs L).symm

variable (directed) in
/-- **The augmentation at `a = x = 1`.**  For `a = x = 1` there is a linear functional on the
relative Kauffman skein module which takes the value `1` on the class of every relative framed
link. -/
theorem exists_augmentation :
    ∃ ε : RelKauffmanSkeinModule o N ξ R 1 1 directed →ₗ[R] R, ∀ L, ε (mk o N ξ R 1 1 L) = 1 := by
  obtain ⟨ε, hε, -⟩ := existsUnique_lift o N ξ R 1 1 (fun _ : RelLinkOf I N ξ directed => (1 : R))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ _ => by simp)
  exact ⟨ε, hε⟩

/-- For `a = x = 1` and a non-trivial ring, no relative framed link has class zero. -/
theorem mk_ne_zero [Nontrivial R] (L : RelLinkOf I N ξ directed) : mk o N ξ R 1 1 L ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_augmentation o N ξ R directed
  intro h
  have := hε L
  rw [h, map_zero] at this
  exact zero_ne_one this

open SlabBand in
variable (directed) in
/-- **The framing relation between relative framed links with end points.**  In the relative
Kauffman skein module of the slab `|x| ≤ 4` of `ℝ³` with its two framed points, the class of the
straight band twisted once is `a` times the class of the straight band. -/
theorem exists_twist_relation_slab :
    ∃ L L' : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points directed,
      L.1 = SlabBand.band (fun _ => 0) ∧
      L'.1 = (fun p : ℝ × ℝ => twistedStrip (8 * p.1 - 4, p.2)) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      mk (Manifold.Orientation.euclidean 3) slab points R a x L' =
        (a : R) • mk (Manifold.Orientation.euclidean 3) slab points R a x L := by
  obtain ⟨h, h'⟩ := isDirectedRelLink_band_slab
  exact ⟨⟨_, h.1, fun _ => h⟩, ⟨_, h'.1, fun _ => h'⟩, rfl, rfl,
    mk_framingTwist (Manifold.Orientation.euclidean 3) slab points R a x
      (L := ⟨_, h.1, fun _ => h⟩) (L' := ⟨_, h'.1, fun _ => h'⟩) isRelFramingTwist_band⟩

open SlabBand HopfTriple in
variable (directed) in
/-- **The Kauffman relation between relative framed links with end points.**  In the relative
Kauffman skein module of the slab `|x| ≤ 4` of `ℝ³` with its two framed points, the classes of
the two Hopf links and of the two knots obtained by smoothing their crossing, each placed beside
the straight band, satisfy `[L₊] + [L₋] = x ([L₀] + [L∞])`. -/
theorem exists_quadruple_relation_slab :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Lp Lm L0 Li : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points directed),
      Function.Injective φ ∧
      Lp.1 = φ '' (plusLink : Set (EuclideanSpace ℝ (Fin 3))) ∪ SlabBand.band (fun _ => 0) ∧
      Lm.1 = φ '' (minusLink : Set (EuclideanSpace ℝ (Fin 3))) ∪ SlabBand.band (fun _ => 0) ∧
      L0.1 = φ '' (zeroLink : Set (EuclideanSpace ℝ (Fin 3))) ∪ SlabBand.band (fun _ => 0) ∧
      Li.1 = φ '' (inftyLink : Set (EuclideanSpace ℝ (Fin 3))) ∪ SlabBand.band (fun _ => 0) ∧
      mk (Manifold.Orientation.euclidean 3) slab points R a x Lp +
          mk (Manifold.Orientation.euclidean 3) slab points R a x Lm =
        (x : R) • (mk (Manifold.Orientation.euclidean 3) slab points R a x L0 +
          mk (Manifold.Orientation.euclidean 3) slab points R a x Li) := by
  obtain ⟨φ, hφ, -, h, hq⟩ := exists_isRelKauffmanQuadruple_slab
  let L (K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
      RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points directed := ⟨_, (h K).1, fun _ => h K⟩
  exact ⟨φ, L plusLink, L minusLink, L zeroLink, L inftyLink, hφ, rfl, rfl, rfl, rfl,
    mk_quadruple (Manifold.Orientation.euclidean 3) slab points R a x (Lp := L plusLink)
      (Lm := L minusLink) (L0 := L zeroLink) (Li := L inftyLink) hq⟩

/-- **Without framed points the relative Kauffman skein module is the Kauffman skein module of
framed links.**  With no framed points and the whole manifold as region, there is a linear
isomorphism from the relative Kauffman skein module onto the Kauffman skein module
`Skein.KauffmanSkeinModule` of framed links, the module of framed links modulo the Kauffman
skein relation, the framing relation and the empty-link relation.  It sends the class of each
relative framed link to the class of the same link.  There are no framed points to be directed, so
the module is the same for either value of `directed`. -/
theorem exists_linearEquiv_kauffmanSkeinModule (directed : Prop) (ξ : Fin 0 → ℝ → W) :
    ∃ e : RelKauffmanSkeinModule o univ ξ R a x directed ≃ₗ[R] KauffmanSkeinModule o R a x,
      ∀ L : RelLinkOf I univ ξ directed, e (mk o univ ξ R a x L) =
        kauffmanSkeinModule.toReduced o R a x (RelLinkOf.toFramedLink L) := by
  let f : (RelLinkClassOf I univ ξ directed →₀ R) ≃ₗ[R] (LinkClass I W →₀ R) :=
    Finsupp.domLCongr (relLinkClassOfEquiv ξ directed)
  have hf : ∀ (L : RelLinkOf I univ ξ directed) (r : R), f (Finsupp.single (Quot.mk _ L) r) =
      Finsupp.single
        (Quotient.mk (FramedLink.isotopySetoid I W) (RelLinkOf.toFramedLink L)) r :=
    fun L r => Finsupp.domLCongr_single _ _ _
  have hrel : ∀ L : FramedLink I W, IsRelLink I univ ξ (L : Set W) ∧
      (directed → IsDirectedRelLink I univ ξ (L : Set W)) := fun L =>
    have h := isRelLink_fin_zero_iff.2 ⟨L, rfl⟩
    ⟨h, fun _ => isDirectedRelLink_fin_zero_iff.2 h⟩
  let E₀ : Set (LinkClass I W →₀ R) := {r | ∃ T : FramedLink I W, IsTrivialKnot o T ∧
    r = ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) •
        Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I W) ∅) 1 -
      (x : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I W) T) 1}
  have hmap : (Submodule.span R (relKauffmanRelators o univ ξ R a x directed)).map
      (f : (RelLinkClassOf I univ ξ directed →₀ R) →ₗ[R] (LinkClass I W →₀ R)) =
      Submodule.span R (kauffmanRelators o R a x ∪ E₀) := by
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨r, ⟨Lp, Lm, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩ | ⟨L, T, hL, h, rfl⟩, rfl⟩
      · refine Or.inl (Or.inl ⟨RelLinkOf.toFramedLink Lp, RelLinkOf.toFramedLink Lm,
          RelLinkOf.toFramedLink L0, RelLinkOf.toFramedLink Li,
          (isRelKauffmanQuadruple_fin_zero_iff o _ _ _ _).1 h, ?_⟩)
        simp only [LinearEquiv.coe_coe, map_sub, map_add, map_smul, hf]
        rfl
      · refine Or.inl (Or.inr ⟨RelLinkOf.toFramedLink L, RelLinkOf.toFramedLink L',
          (isRelFramingTwist_fin_zero_iff o _ _).1 h, ?_⟩)
        simp only [LinearEquiv.coe_coe, map_sub, map_smul, hf]
        rfl
      · have hL' : RelLinkOf.toFramedLink L = ∅ := (FramedLink.eq_empty_iff _).2 hL
        refine Or.inr ⟨RelLinkOf.toFramedLink T, ?_, ?_⟩
        · rw [isTrivialKnot_iff_isTrivialUnion_empty, ← hL']
          exact (isRelTrivialUnion_fin_zero_iff o (RelLinkOf.toFramedLink L)
            (RelLinkOf.toFramedLink T)).1 h
        · simp only [LinearEquiv.coe_coe, map_sub, map_smul, hf, hL']
          rfl
    · rintro ((⟨Lp, Lm, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩) | ⟨T, hT, rfl⟩)
      · refine ⟨_, Or.inl ⟨⟨(Lp : Set W), hrel Lp⟩, ⟨(Lm : Set W), hrel Lm⟩,
          ⟨(L0 : Set W), hrel L0⟩, ⟨(Li : Set W), hrel Li⟩,
          (isRelKauffmanQuadruple_fin_zero_iff o _ _ _ _).2 h, rfl⟩, ?_⟩
        simp only [LinearEquiv.coe_coe, map_sub, map_add, map_smul, hf]
        rfl
      · refine ⟨_, Or.inr (Or.inl ⟨⟨(L : Set W), hrel L⟩, ⟨(L' : Set W), hrel L'⟩,
          (isRelFramingTwist_fin_zero_iff o _ _).2 h, rfl⟩), ?_⟩
        simp only [LinearEquiv.coe_coe, map_sub, map_smul, hf]
        rfl
      · have h := (isRelTrivialUnion_fin_zero_iff o (ξ := ξ) ∅ T).2
          (isTrivialKnot_iff_isTrivialUnion_empty.mp hT)
        refine ⟨_, Or.inr (Or.inr ⟨⟨_, hrel ∅⟩, ⟨_, hrel T⟩, FramedLink.coe_empty, h, rfl⟩), ?_⟩
        simp only [LinearEquiv.coe_coe, map_sub, map_smul, hf]
        rfl
  have hle : Submodule.span R (kauffmanRelators o R a x) ≤
      Submodule.span R (kauffmanRelators o R a x ∪ E₀) :=
    Submodule.span_mono Set.subset_union_left
  have hE : (Submodule.span R (kauffmanRelators o R a x ∪ E₀)).map
      (Submodule.span R (kauffmanRelators o R a x)).mkQ =
      Submodule.span R {r : KauffmanLinkModule o R a x | ∃ T : FramedLink I W,
        IsTrivialKnot o T ∧ r = ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) •
          KauffmanLinkModule.mk o R a x ∅ - (x : R) • KauffmanLinkModule.mk o R a x T} := by
    rw [Submodule.span_union, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq,
      Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨r, ⟨T, hT, rfl⟩, rfl⟩
      exact ⟨T, hT, by simp only [map_sub]; rfl⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨_, ⟨T, hT, rfl⟩, by simp only [map_sub]; rfl⟩
  let e : RelKauffmanSkeinModule o univ ξ R a x directed ≃ₗ[R]
      (KauffmanLinkModule o R a x ⧸ Submodule.span R {r | ∃ T : FramedLink I W,
        IsTrivialKnot o T ∧ r = ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) •
          KauffmanLinkModule.mk o R a x ∅ - (x : R) • KauffmanLinkModule.mk o R a x T}) :=
    (Submodule.Quotient.equiv _ _ f hmap).trans
      ((Submodule.quotientQuotientEquivQuotient _ _ hle).symm.trans
        (Submodule.quotEquivOfEq _ _ hE))
  have he : ∀ L : RelLinkOf I univ ξ directed, e (mk o univ ξ R a x L) =
      Submodule.Quotient.mk (KauffmanLinkModule.mk o R a x (RelLinkOf.toFramedLink L)) := by
    intro L
    have h1 : Submodule.Quotient.equiv _ _ f hmap (mk o univ ξ R a x L) =
        Submodule.Quotient.mk (Finsupp.single
          (Quotient.mk (FramedLink.isotopySetoid I W) (RelLinkOf.toFramedLink L)) 1) :=
      congrArg Submodule.Quotient.mk (hf L 1)
    show Submodule.quotEquivOfEq _ _ hE ((Submodule.quotientQuotientEquivQuotient _ _ hle).symm
      (Submodule.Quotient.equiv _ _ f hmap (mk o univ ξ R a x L))) = _
    rw [h1]
    rfl
  exact ⟨e, he⟩

/-! ### Comparison with the relative Kauffman bracket skein module -/

/-- **Comparison with the relative Kauffman bracket skein module.**  Let `A` be a unit with
`x = A + A⁻¹`.  There is a linear map from the relative Kauffman skein module at `a`, `x` to the
relative Kauffman bracket skein module `Skein.RelSkeinModule` at `A` sending the class of every
relative framed link to its bracket class if and only if a positive twist of the framing
multiplies every bracket class by `a` and the bracket classes of the empty link and of a trivial
framed knot `T₁` satisfy `x ⟨T₁⟩ = (a + a⁻¹ - x) ⟨∅⟩`: the Kauffman skein relation holds in the
bracket module, and the framing relation and the empty-link relation are the only conditions. -/
theorem exists_linearMap_relSkeinModule_iff (directed : Prop) (A : Rˣ)
    (hx : (x : R) = (A : R) + ((A⁻¹ : Rˣ) : R)) :
    (∃ Φ : RelKauffmanSkeinModule o N ξ R a x directed →ₗ[R] RelSkeinModule o N ξ R A,
        ∀ L : RelLinkOf I N ξ directed, Φ (mk o N ξ R a x L) = RelSkeinModule.mk o N ξ R A L.1) ↔
      (∀ L L' : RelLinkOf I N ξ directed, IsRelFramingTwist o N ξ L.1 L'.1 →
        RelSkeinModule.mk o N ξ R A L'.1 = (a : R) • RelSkeinModule.mk o N ξ R A L.1) ∧
      ∀ L T : RelLinkOf I N ξ directed, L.1 = ∅ → IsRelTrivialUnion o N ξ L.1 T.1 →
        (x : R) • RelSkeinModule.mk o N ξ R A T.1 =
          ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • RelSkeinModule.mk o N ξ R A L.1 := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    refine ⟨fun L L' h => ?_, fun L T hL h => ?_⟩
    · rw [← hΦ L', ← hΦ L, mk_framingTwist o N ξ R a x h, map_smul]
    · rw [← hΦ T, ← hΦ L, ← map_smul, ← map_smul, smul_mk_trivialKnot o N ξ R a x hL h]
  · rintro ⟨htwist, hempty⟩
    obtain ⟨Φ, hΦ, -⟩ := existsUnique_lift o N ξ R a x
      (fun L : RelLinkOf I N ξ directed => RelSkeinModule.mk o N ξ R A L.1)
      (fun L L' h => RelSkeinModule.mk_eq_of_relIsotopic o N ξ R A h)
      (fun Lp Lm L0 Li h => by rw [hx]; exact h.relSkeinModule_mk R A) htwist hempty
    exact ⟨Φ, hΦ⟩

/-- In a manifold with framed points on its boundary the comparison map exists at `a = -A³` and
`x = A + A⁻¹`: a linear map from the relative Kauffman skein module to the relative Kauffman bracket
skein module sending the class of every link to its bracket class.  The two classes of a link are
elements of different modules, the first with the relations `L₊ + L₋ = x (L₀ + L∞)`, `L⁽¹⁾ = a L`
and `x T₁ = (a + a⁻¹ - x) ∅`, the second with `L₊ = A L₀ + A⁻¹ L∞` and `L ⊔ O = -(A² + A⁻²) L`. -/
theorem exists_linearMap_relSkeinModule [FiniteDimensional ℝ E] (hξ : IsFramedPoints I univ ξ)
    (directed : Prop) (A : Rˣ) (hx : (x : R) = (A : R) + ((A⁻¹ : Rˣ) : R)) :
    ∃ Φ : RelKauffmanSkeinModule o univ ξ R (-A ^ 3) x directed →ₗ[R] RelSkeinModule o univ ξ R A,
      ∀ L : RelLinkOf I univ ξ directed,
        Φ (mk o univ ξ R (-A ^ 3) x L) = RelSkeinModule.mk o univ ξ R A L.1 := by
  refine (exists_linearMap_relSkeinModule_iff o univ ξ R (-A ^ 3) x directed A hx).2
    ⟨fun L L' h => ?_, fun L T _ h => ?_⟩
  · rw [FurtherNotions.TransverseEnds.mk_eq_neg_pow_three_smul_univ hξ h R A, Units.val_neg,
      Units.val_pow_eq_pow_val, neg_smul]
  · rw [RelSkeinModule.mk_trivialUnion o univ ξ R A h, smul_neg, smul_smul, ← neg_smul, hx]
    congr 1
    have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
    have hinv : (((-A ^ 3)⁻¹ : Rˣ) : R) = -((A⁻¹ : Rˣ) : R) ^ 3 := by
      rw [inv_neg, Units.val_neg, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [hinv, Units.val_neg, Units.val_pow_eq_pow_val]
    linear_combination (-((A : R) + ((A⁻¹ : Rˣ) : R))) * hA

end RelKauffmanSkeinModule

end Module

section SourceValue

namespace RelKauffmanSkeinModule

variable (R : Type*) [CommRing R] (a x : Rˣ) (directed : Prop)

/-- **The relation of the source.**  In `ℝ³` without framed points there is one relation between the
trivial framed knots and the empty link: the element `(a + a⁻¹ - x) ∅ - x T₁` for the standard flat
annulus `T₁`, to which all trivial framed knots are isotopic. -/
theorem trivialComponentRelations_euclidean (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    ∃ L T : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) univ ξ directed,
      L.1 = ∅ ∧ T.1 = standardAnnulus ∧
      trivialComponentRelations (Manifold.Orientation.euclidean 3) univ ξ R a x directed =
        {((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • Finsupp.single (Quot.mk _ L) 1 -
          (x : R) • Finsupp.single (Quot.mk _ T) 1} := by
  obtain ⟨T, hT, h⟩ := exists_isTrivialKnot_standardAnnulus
  have hu := (isRelTrivialUnion_fin_zero_iff (Manifold.Orientation.euclidean 3) (ξ := ξ) ∅ T).2
    (isTrivialUnion_empty_iff.2 h)
  rw [FramedLink.coe_empty] at hu
  let L₀ : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) univ ξ directed :=
    ⟨∅, hu.1, fun _ => isDirectedRelLink_fin_zero_iff.2 hu.1⟩
  let T₀ : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) univ ξ directed :=
    ⟨T, hu.2.1, fun _ => isDirectedRelLink_fin_zero_iff.2 hu.2.1⟩
  refine ⟨L₀, T₀, rfl, hT, eq_singleton_iff_unique_mem.2 ⟨⟨L₀, T₀, rfl, hu, rfl⟩, ?_⟩⟩
  rintro _ ⟨L', T', hL', h', rfl⟩
  obtain rfl : L' = L₀ := Subtype.ext hL'
  obtain ⟨-, -, φ, hφ, -, -, hT'⟩ := id h'
  obtain ⟨J, hJ, hJφ⟩ := BallStandard.exists_isSlide_comp_eq hφ
  have hTJ : T'.toFramedLink.map J = T₀.toFramedLink := SetLike.coe_injective <| by
    refine (hJ.coe_map _).trans (Eq.trans ?_ hT.symm)
    refine (congrArg (J '' ·) (hT'.trans (empty_union _))).trans ?_
    rw [image_image]
    exact (image_congr fun x hx => hJφ x (standardAnnulus_subset_standardBall hx)).trans
      (image_id' _)
  have h2 : (Quot.mk _ T' : RelLinkClassOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) univ ξ directed) =
      Quot.mk _ T₀ := (relLinkClassOfEquiv ξ directed).injective
    (Quotient.sound (show T'.toFramedLink.IsotopicB T₀.toFramedLink from hTJ ▸ hJ.2.2.2.1 _))
  rw [h2]

/-- **The relative Kauffman skein module of `ℝ³` is free of rank one.**  Without framed points
and with all of `ℝ³` as region, the relative Kauffman skein module is free of rank one on the
class of the empty link, for every commutative ring and all units `a`, `x`: the value of the
Kauffman skein module of the 3-sphere in the source. -/
theorem exists_basis_euclidean (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    ∃ (E : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) univ ξ directed)
      (b : Module.Basis (Fin 1) R
        (RelKauffmanSkeinModule (Manifold.Orientation.euclidean 3) univ ξ R a x directed)),
      E.1 = ∅ ∧ b 0 = mk (Manifold.Orientation.euclidean 3) univ ξ R a x E := by
  obtain ⟨e, he⟩ :=
    exists_linearEquiv_kauffmanSkeinModule (Manifold.Orientation.euclidean 3) R a x directed ξ
  obtain ⟨⟨b, hb⟩, -⟩ := KauffmanSkeinModule.free_euclidean R a x
  have hE : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) univ ξ
      (∅ : Set (EuclideanSpace ℝ (Fin 3))) := isRelLink_fin_zero_iff.2 ⟨∅, FramedLink.coe_empty⟩
  refine ⟨⟨∅, hE, fun _ => isDirectedRelLink_fin_zero_iff.2 hE⟩, b.map e.symm, rfl, ?_⟩
  rw [Module.Basis.map_apply, hb, LinearEquiv.symm_apply_eq, he]
  exact congrArg _ ((FramedLink.eq_empty_iff _).2 rfl).symm

/-- **In `ℝ³` a trivial component is removed at the cost of the factor `(a + a⁻¹) x⁻¹ - 1`.**
Without framed points and with all of `ℝ³` as region, in the relative Kauffman skein module the
class of the union of a relative framed link `L` with a trivial framed knot is
`(a + a⁻¹) x⁻¹ - 1` times the class of `L`: for the empty link this is the empty-link relation,
and for a nonempty link it follows from the Kauffman relation and the framing relation. -/
theorem mk_trivialUnion_euclidean (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3))
    {L L' : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) univ ξ directed}
    (h : IsRelTrivialUnion (Manifold.Orientation.euclidean 3) univ ξ L.1 L'.1) :
    mk (Manifold.Orientation.euclidean 3) univ ξ R a x L' =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
        mk (Manifold.Orientation.euclidean 3) univ ξ R a x L := by
  rcases L.1.eq_empty_or_nonempty with hL | hL
  · exact mk_trivialKnot (Manifold.Orientation.euclidean 3) univ ξ R a x hL h
  · obtain ⟨e, he⟩ :=
      exists_linearEquiv_kauffmanSkeinModule (Manifold.Orientation.euclidean 3) R a x directed ξ
    apply e.injective
    rw [map_smul, he, he]
    exact congrArg Submodule.Quotient.mk (KauffmanLinkModule.mk_trivialUnion_euclidean R a x
      (L := RelLinkOf.toFramedLink L) hL
      ((isRelTrivialUnion_fin_zero_iff (Manifold.Orientation.euclidean 3)
        (RelLinkOf.toFramedLink L) (RelLinkOf.toFramedLink L')).1 h))

/-- **The value of the trivial framed knot is forced.**  Without framed points and with all of
`ℝ³` as region, the class of a trivial framed knot is `c` times the class of the empty link
only for `c = (a + a⁻¹) x⁻¹ - 1`, that is, `T₁ = ((a + a⁻¹ - x) / x) ∅` and no other multiple. -/
theorem mk_trivialKnot_eq_smul_iff_euclidean (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3))
    {L T : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) univ ξ directed} (hL : L.1 = ∅)
    (h : IsRelTrivialUnion (Manifold.Orientation.euclidean 3) univ ξ L.1 T.1) (c : R) :
    mk (Manifold.Orientation.euclidean 3) univ ξ R a x T =
        c • mk (Manifold.Orientation.euclidean 3) univ ξ R a x L ↔
      c = ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1 := by
  obtain ⟨E, b, hE, hb⟩ := exists_basis_euclidean R a x directed ξ
  have hLE : L = E := Subtype.ext (hL.trans hE.symm)
  rw [mk_trivialKnot (Manifold.Orientation.euclidean 3) univ ξ R a x hL h, hLE, ← hb]
  constructor
  · intro h1
    have h2 := congrArg (fun v => b.repr v 0) h1
    simpa using h2.symm
  · rintro rfl
    rfl

end RelKauffmanSkeinModule

end SourceValue

section ArcCrossing

open ColumnBand

/-- The two bands of the crossing with the other strand on top, cut off by the column
`|x| ≤ 4`, `|y| ≤ 4` of `ℝ³`, parametrise a relative framed link with the four intervals on the
faces as framed points: the lower band joins the faces `x = -4` and `x = 4`, the upper band the
faces `y = -4` and `y = 4`. -/
theorem isRelLinkParam_oppositeCrossing :
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints
      (fun i : Fin 0 => i.elim0) ![oppositeUnderBand, oppositeOverBand] :=
  isRelLinkParam_pair 2 0 3 1 contDiff_oppositeUnderBand contDiff_oppositeOverBand
    (fun _ hp => injective_mfderivWithin_oppositeUnderBand hp)
    (fun _ hp => injective_mfderivWithin_oppositeOverBand hp)
    oppositeUnderBand_injective.injOn oppositeOverBand_injective.injOn
    (fun _ hp _ _ => oppositeUnderBand_ne_oppositeOverBand hp.2)
    (fun _ hp => oppositeUnderBand_mem_column hp) (fun _ hp => oppositeOverBand_mem_column hp)
    (fun t _ => oppositeUnderBand_ends t) (fun t _ => oppositeOverBand_ends t) (by decide)

/-- The bands of the two crossings in the column are transverse to its boundary. -/
theorem isTransverseToBoundary_crossing :
    IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column
        ![ColumnBand.overBand, ColumnBand.underBand] ∧
      IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column
        ![oppositeUnderBand, oppositeOverBand] :=
  ⟨isTransverseToBoundary_pair ColumnBand.contDiff_overBand ColumnBand.contDiff_underBand
    leavesFaces_overBand leavesFaces_underBand,
    isTransverseToBoundary_pair contDiff_oppositeUnderBand contDiff_oppositeOverBand
      leavesFaces_oppositeUnderBand leavesFaces_oppositeOverBand⟩

/-- **Four tangles with four framed points.**  The parts in the column of the standard crossing, of
the crossing with the other strand on top and of the two smoothings are relative framed links with
four framed points, made of two arcs each, and they respect the directions of the framed points. -/
theorem isDirectedRelLink_column :
    IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints (crossingTangle ∩ column) ∧
      IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints
        (oppositeCrossingTangle ∩ column) ∧
      IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints (zeroSmoothing ∩ column) ∧
      IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints
        (inftySmoothing ∩ column) := by
  have hm : |(-1 : ℝ)| = 1 := by norm_num
  have hturn : ∀ {α β : ℝ}, |α| = 1 → |β| = 1 →
      IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column
        ![turnBand α β, turnBand (-α) (-β)] := fun {α β} hα hβ =>
    isTransverseToBoundary_pair (contDiff_turnBand α β) (contDiff_turnBand (-α) (-β))
      (leavesFaces_turnBand hα hβ) (leavesFaces_turnBand (by rwa [abs_neg]) (by rwa [abs_neg]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := isRelLinkParam_crossing.isDirectedRelLink isTransverseToBoundary_crossing.1
    rwa [bandSet_union_arcSet_pair, image_overBand_union_image_underBand] at h
  · have h := isRelLinkParam_oppositeCrossing.isDirectedRelLink isTransverseToBoundary_crossing.2
    rwa [bandSet_union_arcSet_pair, image_oppositeUnderBand_union_image_oppositeOverBand] at h
  · have h := (isRelLinkParam_turnBand hm abs_one 2 1 0 3 rfl rfl (by rw [neg_neg]; rfl) rfl
      (by decide)).isDirectedRelLink (hturn hm abs_one)
    rwa [bandSet_union_arcSet_pair, image_turnBand hm abs_one, neg_neg,
      image_turnBand abs_one hm, ← zeroSmoothing_inter_column] at h
  · have h := (isRelLinkParam_turnBand abs_one abs_one 0 1 2 3 rfl rfl rfl rfl
      (by decide)).isDirectedRelLink (hturn abs_one abs_one)
    rwa [bandSet_union_arcSet_pair, image_turnBand abs_one abs_one, image_turnBand hm hm,
      ← inftySmoothing_inter_column] at h

/-- **A Kauffman quadruple of relative framed links whose crossing is a crossing of two arcs.**
In the column `|x| ≤ 4`, `|y| ≤ 4` of `ℝ³`, with the four intervals on the faces as framed
points, the standard crossing, the crossing with the other strand on top, the `0`-smoothing and
the `∞`-smoothing, each cut off by the column, form a Kauffman quadruple: the two crossings of
two arcs joining opposite faces, and the two ways of joining the four framed points by two
disjoint arcs without crossing.  The coordinate ball is the identity of `ℝ³`, and the two bands
of each crossing are lengthwise pieces of the two rectangles of the link. -/
theorem isRelKauffmanQuadruple_column :
    IsRelKauffmanQuadruple (Manifold.Orientation.euclidean 3) column facePoints
      (crossingTangle ∩ column) (oppositeCrossingTangle ∩ column) (zeroSmoothing ∩ column)
      (inftySmoothing ∩ column) := by
  have hsub : standardBall ⊆ column := standardBall_subset_interior_column.trans interior_subset
  refine ⟨isDirectedRelLink_column.2.2.1.1, isDirectedRelLink_column.2.2.2.1, id, isOrientedBall_id,
    ?_, ⟨0, 2, _, _, isRelLinkParam_crossing.isRelBandSystem isTransverseToBoundary_crossing.1, ?_,
      Or.inr ⟨0, 1 / 2, 1 / 8, 1, by norm_num, abs_one,
        fun t ht s _ => ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩⟩,
      Or.inr ⟨1, 1 / 2, 1 / 8, -1, by norm_num, by norm_num,
        fun t ht s _ => ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩⟩⟩,
    ⟨0, 2, _, _,
      isRelLinkParam_oppositeCrossing.isRelBandSystem isTransverseToBoundary_crossing.2, ?_,
      Or.inr ⟨1, 1 / 2, 1 / 8, -1, by norm_num, by norm_num,
        fun t ht s _ => ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩⟩,
      Or.inr ⟨0, 1 / 2, 1 / 8, 1, by norm_num, abs_one,
        fun t ht s _ => ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_id]
    exact standardBall_subset_interior_column
  · rw [bandSet_union_arcSet_pair, image_overBand_union_image_underBand]
  · show ColumnBand.overBand (1 / 2 + 1 / 8 * t, 1 * s) = overStrip (t, s)
    rw [ColumnBand.overBand]
    congr 2
    · ring
    · ring
  · show ColumnBand.underBand (1 / 2 + 1 / 8 * t, -1 * s) = underStrip (t, s)
    rw [ColumnBand.underBand]
    congr 2
    · ring
    · ring
  · rw [bandSet_union_arcSet_pair, image_oppositeUnderBand_union_image_oppositeOverBand]
  · show oppositeOverBand (1 / 2 + 1 / 8 * t, -1 * s) = oppositeOverStrip (t, s)
    rw [oppositeOverBand]
    congr 2
    · ring
    · ring
  · show oppositeUnderBand (1 / 2 + 1 / 8 * t, 1 * s) = oppositeUnderStrip (t, s)
    rw [oppositeUnderBand]
    congr 2
    · ring
    · ring
  · rw [image_id, image_id, inter_assoc, inter_eq_self_of_subset_right hsub]
  · rw [image_id, image_id, inter_assoc, inter_eq_self_of_subset_right hsub]
  · rw [image_id, image_id, inter_assoc, inter_eq_self_of_subset_right hsub]
  · rw [image_id, image_id, inter_assoc, inter_eq_self_of_subset_right hsub]
  · rw [image_id, crossingTangle_inter_column_diff, oppositeCrossingTangle_inter_column_diff]
  · rw [image_id, crossingTangle_inter_column_diff, zeroSmoothing_inter_column_diff]
  · rw [image_id, crossingTangle_inter_column_diff, inftySmoothing_inter_column_diff]

/-- In this quadruple the crossing is necessarily a crossing of arcs: every parametrisation of
the crossing in the column as a relative framed link with the four framed points consists of
rectangles only, so that no band of a standard picture is a piece of a closed annulus of it.
The clause of `Skein.IsRelKauffmanQuadruple` for pieces of rectangles is the one that holds
here. -/
theorem not_isCrossStrip_crossing_column {n m : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRelBandSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints b a)
    (hL : crossingTangle ∩ column = bandSet b ∪ arcSet a)
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : n = 0 ∧ ¬ IsCrossStrip b φ σ := by
  obtain ⟨⟨δ, -, h⟩, -⟩ := h
  exact ⟨eq_zero_of_crossingTangle_inter_column h hL,
    not_isCrossStrip_of_crossingTangle_inter_column h hL φ σ⟩

/-- The two crossings of the two arcs in the column are different relative framed links, and the
crossing with the other strand on top forms a skein triple with the two smoothings in the other
order. -/
theorem isRelSkeinTriple_oppositeCrossing_column :
    crossingTangle ∩ column ≠ oppositeCrossingTangle ∩ column ∧
      IsRelSkeinTriple (Manifold.Orientation.euclidean 3) column facePoints
        (oppositeCrossingTangle ∩ column) (inftySmoothing ∩ column) (zeroSmoothing ∩ column) :=
  ⟨isRelKauffmanQuadruple_column.ne, isRelKauffmanQuadruple_column.isRelSkeinTriple_opposite⟩

/-- The Kauffman skein relation for the crossing of two arcs in the column: in the relative
Kauffman skein module the classes of the two crossings add up to `x` times the sum of the
classes of the two smoothings. -/
theorem RelKauffmanSkeinModule.mk_crossing_column (R : Type*) [CommRing R] (a x : Rˣ)
    (directed : Prop) :
    ∃ Lp Lm L0 Li : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints directed,
      Lp.1 = crossingTangle ∩ column ∧ Lm.1 = oppositeCrossingTangle ∩ column ∧
      L0.1 = zeroSmoothing ∩ column ∧ Li.1 = inftySmoothing ∩ column ∧
      RelKauffmanSkeinModule.mk (Manifold.Orientation.euclidean 3) column facePoints R a x Lp +
          RelKauffmanSkeinModule.mk (Manifold.Orientation.euclidean 3) column facePoints R a x Lm =
        (x : R) •
          (RelKauffmanSkeinModule.mk (Manifold.Orientation.euclidean 3) column facePoints R a x L0 +
            RelKauffmanSkeinModule.mk (Manifold.Orientation.euclidean 3) column facePoints R a x
              Li) := by
  obtain ⟨hp, hm, h0, hi⟩ := isDirectedRelLink_column
  exact ⟨⟨_, hp.1, fun _ => hp⟩, ⟨_, hm.1, fun _ => hm⟩, ⟨_, h0.1, fun _ => h0⟩,
    ⟨_, hi.1, fun _ => hi⟩, rfl, rfl, rfl, rfl,
    RelKauffmanSkeinModule.mk_quadruple _ _ _ R a x isRelKauffmanQuadruple_column⟩

end ArcCrossing

section Independent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- No link of a Kauffman quadruple of relative framed links is empty: each contains the picture
of the crossing or of a smoothing. -/
theorem IsRelKauffmanQuadruple.nonempty {o : Manifold.Orientation I W} {N : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {Lp Lm L0 Li : Set W} (h : IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li) :
    Lp.Nonempty ∧ Lm.Nonempty ∧ L0.Nonempty ∧ Li.Nonempty := by
  have key : ∀ {Lp Lm L0 Li : Set W}, IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li →
      Lp.Nonempty ∧ L0.Nonempty ∧ Li.Nonempty := by
    intro Lp Lm L0 Li h
    obtain ⟨-, -, φ, -, -, -, -, hp, -, h0, hi, -⟩ := h
    obtain ⟨m1, m2, m3⟩ := overStrip_end_mem (s := 0) ⟨by norm_num, by norm_num⟩ (x := 3)
      (Or.inl rfl)
    have e1 : φ (overStrip (3, 0)) ∈ Lp ∩ φ '' standardBall := hp ▸ mem_image_of_mem φ m1
    have e2 : φ (overStrip (3, 0)) ∈ L0 ∩ φ '' standardBall := h0 ▸ mem_image_of_mem φ m2
    have e3 : φ (overStrip (3, 0)) ∈ Li ∩ φ '' standardBall := hi ▸ mem_image_of_mem φ m3
    exact ⟨⟨_, e1.1⟩, ⟨_, e2.1⟩, ⟨_, e3.1⟩⟩
  exact ⟨(key h).1, (key h.symm).1, (key h).2.1, (key h).2.2⟩

/-- Neither link of a twist of the framing of relative framed links is empty. -/
theorem IsRelFramingTwist.nonempty {o : Manifold.Orientation I W} {N : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {L L' : Set W} (h : IsRelFramingTwist o N ξ L L') :
    L.Nonempty ∧ L'.Nonempty := by
  obtain ⟨-, φ, -, -, -, hL, hL', -⟩ := h
  have m1 : flatStrip (0, 0) ∈ flatStrip '' stripDomain ∩ standardBall :=
    ⟨mem_image_of_mem _ (by simp [stripDomain]),
      flatStrip_mem_standardBall ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩⟩
  have e1 : φ (flatStrip (0, 0)) ∈ L ∩ φ '' standardBall := hL ▸ mem_image_of_mem φ m1
  have e2 : φ (twistedStrip (-1 / 2, 1)) ∈ L' ∩ φ '' standardBall :=
    hL' ▸ mem_image_of_mem φ twistedStrip_notMem_image_flatStrip.1
  exact ⟨⟨_, e1.1⟩, ⟨_, e2.1⟩⟩

namespace RelKauffmanSkeinModule

variable (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
  (R : Type*) [CommRing R] (a x : Rˣ)

/-- **The relation between the trivial framed knot and the empty link does not follow from the
Kauffman relation and the framing relation.**  On the free module on the isotopy classes of
relative framed links there is a linear functional, `1` on the class of the empty link and `0` on
every other class, which vanishes on the element `L₊ + L₋ - x (L₀ + L∞)` of every Kauffman
quadruple and on the element `L⁽¹⁾ - a L` of every twist of the framing, and whose value on the
elements `(a + a⁻¹ - x) ∅ - x T₁` of the third family is `a + a⁻¹ - x`.  So, unless
`a + a⁻¹ = x`, the third family of relations is not in the span of the first two. -/
theorem exists_linearMap_eq_zero_of_quadruple_of_twist (directed : Prop) :
    ∃ f : (RelLinkClassOf I N ξ directed →₀ R) →ₗ[R] R,
      (∀ Lp Lm L0 Li : RelLinkOf I N ξ directed,
        IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1 →
          f (Finsupp.single (Quot.mk _ Lp) 1 + Finsupp.single (Quot.mk _ Lm) 1 -
            (x : R) • (Finsupp.single (Quot.mk _ L0) 1 + Finsupp.single (Quot.mk _ Li) 1)) = 0) ∧
      (∀ L L' : RelLinkOf I N ξ directed, IsRelFramingTwist o N ξ L.1 L'.1 →
        f (Finsupp.single (Quot.mk _ L') 1 - (a : R) • Finsupp.single (Quot.mk _ L) 1) = 0) ∧
      ∀ r ∈ trivialComponentRelations o N ξ R a x directed,
        f r = (a : R) + ((a⁻¹ : Rˣ) : R) - (x : R) := by
  classical
  let g : RelLinkClassOf I N ξ directed → R :=
    Quot.lift (fun L => if L.1 = ∅ then (1 : R) else 0) fun L L' h => by
      simp only [h.eq_empty_iff]
  have hg : ∀ L : RelLinkOf I N ξ directed, g (Quot.mk _ L) = if L.1 = ∅ then 1 else 0 :=
    fun L => rfl
  refine ⟨Finsupp.linearCombination R g, ?_, ?_, ?_⟩
  · intro Lp Lm L0 Li h
    obtain ⟨hp, hm, h0, hi⟩ := h.nonempty
    simp [hg, hp.ne_empty, hm.ne_empty, h0.ne_empty, hi.ne_empty]
  · intro L L' h
    obtain ⟨hL, hL'⟩ := h.nonempty
    simp [hg, hL.ne_empty, hL'.ne_empty]
  · rintro _ ⟨L, T, hL, h, rfl⟩
    obtain ⟨-, -, φ, -, -, -, hT⟩ := h
    have hne : T.1 ≠ ∅ := by
      rw [hT]
      obtain ⟨p, hp⟩ : standardAnnulus.Nonempty := by
        rw [← bandSet_tiltedBand_zero]
        exact ⟨tiltedBand 0 (0, 0), (0 : Fin 1), 0, 0, by simp, rfl⟩
      exact (Nonempty.mono subset_union_right ⟨φ p, mem_image_of_mem φ hp⟩).ne_empty
    simp [hg, hL, hne]

/-- **The empty-link relation is needed for the theorem on the 3-sphere.**  Without framed points
and with all of `ℝ³` as region, the free module on the isotopy classes of links, the empty link
included, divided by the Kauffman relation and the framing relation alone is not free of rank one,
unless `a + a⁻¹ = x`: there the class of the trivial framed knot is no multiple of that of the
empty link. -/
theorem isEmpty_basis_of_quadruple_of_twist (directed : Prop)
    (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) (hax : (a : R) + ((a⁻¹ : Rˣ) : R) ≠ x) :
    IsEmpty (Module.Basis (Fin 1) R
      ((RelLinkClassOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) univ ξ directed →₀ R) ⧸ Submodule.span R
        (relKauffmanRelators (Manifold.Orientation.euclidean 3) univ ξ R a x directed \
        trivialComponentRelations (Manifold.Orientation.euclidean 3) univ ξ R a x directed))) := by
  refine ⟨fun b => hax ?_⟩
  obtain ⟨r, hr⟩ : (trivialComponentRelations (Manifold.Orientation.euclidean 3) univ ξ R a x
      directed).Nonempty := by
    obtain ⟨L, T, -, -, h⟩ := trivialComponentRelations_euclidean R a x directed ξ
    exact h ▸ singleton_nonempty _
  obtain ⟨f, hf₁, hf₂, hf₃⟩ := exists_linearMap_eq_zero_of_quadruple_of_twist
    (Manifold.Orientation.euclidean 3) univ ξ R a x directed
  obtain ⟨E, c, hE, hc⟩ := exists_basis_euclidean R a x directed ξ
  set S := relKauffmanRelators (Manifold.Orientation.euclidean 3) univ ξ R a x directed \
    trivialComponentRelations (Manifold.Orientation.euclidean 3) univ ξ R a x directed
  have hf : Submodule.span R S ≤ LinearMap.ker f := Submodule.span_le.2 fun r hr => by
    obtain ⟨⟨Lp, Lm, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩ | h, hr⟩ := hr
    · exact hf₁ Lp Lm L0 Li h
    · exact hf₂ L L' h
    · exact (hr h).elim
  let π : (RelLinkClassOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) univ ξ directed →₀ R) →ₗ[R]
      RelKauffmanSkeinModule (Manifold.Orientation.euclidean 3) univ ξ R a x directed :=
    Submodule.mkQ _
  have hπ : ∀ r ∈ relKauffmanRelators (Manifold.Orientation.euclidean 3) univ ξ R a x directed,
      π r = 0 := fun r hr => mkQ_eq_zero (Manifold.Orientation.euclidean 3) univ ξ R a x hr
  have hg : Submodule.span R S ≤ LinearMap.ker (c.coord 0 ∘ₗ π) :=
    Submodule.span_le.2 fun r hr => by
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, hπ r hr.1, map_zero]
  -- the value of a functional is determined by its value on the element of the basis
  have key (φ : ((RelLinkClassOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) univ ξ directed →₀ R) ⧸
      Submodule.span R S) →ₗ[R] R) (v) : φ v = b.repr v 0 * φ (b 0) := by
    conv_lhs => rw [← b.sum_repr v]
    simp
  have h1 := key (Submodule.liftQ _ _ hg) (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ E) 1))
  have h2 : c.coord 0 (π (Finsupp.single (Quot.mk _ E) 1)) = 1 := by
    rw [show π (Finsupp.single (Quot.mk _ E) 1) = c 0 from hc.symm]
    simp
  have h3 := key (Submodule.liftQ _ _ hg) (Submodule.Quotient.mk r)
  have h4 := key (Submodule.liftQ _ _ hf) (Submodule.Quotient.mk r)
  rw [Submodule.liftQ_apply, LinearMap.comp_apply] at h1 h3
  rw [h2] at h1
  rw [hπ r (Or.inr (Or.inr hr)), map_zero] at h3
  rw [Submodule.liftQ_apply, hf₃ r hr] at h4
  have h5 : b.repr (Submodule.Quotient.mk r) 0 = 0 := by
    linear_combination (b.repr (Submodule.Quotient.mk r) 0) * h1 -
      (b.repr (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ E) 1)) 0) * h3
  rw [h5, zero_mul] at h4
  exact sub_eq_zero.1 h4

end RelKauffmanSkeinModule

end Independent

section Stacking

/-- The cylinder `D² × I` of the stacking: the region `x² + y² ≤ 1`, `0 ≤ z ≤ 1` of `ℝ³`, the
region of `Skein.IsStraightLink`. -/
abbrev cylinder : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}

/-- **The two copies of half the size lie in the cylinder, one above the other.**  The map
`Skein.stackUp` carries the cylinder into its part above the middle plane `y = 0`, and
`Skein.stackDown` carries it into its part below. -/
theorem stackUp_mem_cylinder {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ cylinder) :
    (stackUp p ∈ cylinder ∧ 0 ≤ stackUp p 1) ∧ stackDown p ∈ cylinder ∧ stackDown p 1 ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hy : -1 ≤ p 1 ∧ p 1 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 - 1), sq_nonneg (p 1 + 1)]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals simp only [stackUp, stackDown, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  all_goals first | exact h2 | exact h3 | nlinarith [hy.1, hy.2]

/-- **The upper copy is the cylinder of half the size over the upper half of the square.**  The
map `Skein.stackUp` carries the cylinder onto the cylinder over the disc of radius `1 / 2` about
the point `(0, 1 / 2)`. -/
theorem stackUp_image_cylinder :
    stackUp '' cylinder =
      {p | p 0 ^ 2 + (p 1 - 1 / 2) ^ 2 ≤ 1 / 4 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} := by
  ext p
  constructor
  · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    all_goals simp only [stackUp, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · nlinarith
    · exact h2
    · exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨!₂[2 * p 0, 2 * p 1 - 1, p 2], ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    · simpa using h2
    · simpa using h3
    · ext i
      fin_cases i <;> simp [stackUp]

/-- **The lower copy is the cylinder of half the size over the lower half of the square.**  The
map `Skein.stackDown` carries the cylinder onto the cylinder over the disc of radius `1 / 2`
about the point `(0, -1 / 2)`. -/
theorem stackDown_image_cylinder :
    stackDown '' cylinder =
      {p | p 0 ^ 2 + (p 1 + 1 / 2) ^ 2 ≤ 1 / 4 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} := by
  ext p
  constructor
  · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    all_goals simp only [stackDown, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · nlinarith
    · exact h2
    · exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨!₂[2 * p 0, 2 * p 1 + 1, p 2], ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    · simpa using h2
    · simpa using h3
    · ext i
      fin_cases i <;> simp [stackDown]

/-- **The two copies touch along the axis.**  For points `p`, `q` of the cylinder, the point of
the upper copy over `p` is the point of the lower copy over `q` exactly when `p` lies on the
bottom line `x = 0`, `y = -1` and `q` is the point of the top line `x = 0`, `y = 1` at the same
height: the bottom side of the upper copy is glued to the top side of the lower one. -/
theorem stackUp_eq_stackDown_iff {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ cylinder)
    (hq : q ∈ cylinder) :
    stackUp p = stackDown q ↔ p 0 = 0 ∧ p 1 = -1 ∧ q 0 = 0 ∧ q 1 = 1 ∧ q 2 = p 2 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [stackUp, stackDown, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have hp1 : -1 ≤ p 1 := by nlinarith [hp.1, sq_nonneg (p 0), sq_nonneg (p 1 - 1)]
    have hq1 : q 1 ≤ 1 := by nlinarith [hq.1, sq_nonneg (q 0), sq_nonneg (q 1 + 1)]
    have hp1' : p 1 = -1 := by linarith
    have hp0 : p 0 = 0 := by
      have := hp.1
      rw [hp1'] at this
      nlinarith [sq_nonneg (p 0)]
    exact ⟨hp0, hp1', by linarith, by linarith, h2.symm⟩
  · rintro ⟨hp0, hp1, hq0, hq1, hq2⟩
    ext i
    fin_cases i <;>
      simp [stackUp, stackDown, hp0, hp1, hq0, hq1, hq2]

/-- The upper copy of the cylinder is an injective image of it. -/
theorem stackUp_injective : Function.Injective stackUp := by
  intro p q h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [stackUp, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  ext i
  fin_cases i
  · show p 0 = q 0
    linarith
  · show p 1 = q 1
    linarith
  · exact h2

/-- The lower copy of the cylinder is an injective image of it. -/
theorem stackDown_injective : Function.Injective stackDown := by
  intro p q h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [stackDown, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  ext i
  fin_cases i
  · show p 0 = q 0
    linarith
  · show p 1 = q 1
    linarith
  · exact h2

/-- **The tangles of a stack are relative framed links of the cylinder**, transverse to its
boundary, whose bands respect the directions of the framed points. -/
theorem IsStacking.isDirectedRelLink {k₁ k₂ : ℕ} {ξ₁ : Fin k₁ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {ξ₂ : Fin k₂ → ℝ → EuclideanSpace ℝ (Fin 3)} {L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsStacking ξ₁ ξ₂ L₁ L₂ L) :
    IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ₁ L₁ ∧
      IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ₂ L₂ := by
  obtain ⟨-, -, -, -, -, -, ⟨d₁, hd₁, s₁⟩, ⟨d₂, hd₂, s₂⟩, -⟩ := h
  exact ⟨s₁.isDirectedRelLink hd₁, s₂.isDirectedRelLink hd₂⟩

/-- **The framed points of a stack are framed points.**  The two families of intervals of a
stack are framed points of the cylinder in the sense of `Skein.IsFramedPoints`: each of them is
an end of a ribbon of its tangle, so a smooth embedded arc in the boundary of the cylinder with
nowhere vanishing velocity, and the arcs of a family are pairwise disjoint. -/
theorem IsStacking.isFramedPoints {k₁ k₂ : ℕ} {ξ₁ : Fin k₁ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {ξ₂ : Fin k₂ → ℝ → EuclideanSpace ℝ (Fin 3)} {L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsStacking ξ₁ ξ₂ L₁ L₂ L) :
    IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ₁ ∧
      IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ₂ := by
  obtain ⟨-, -, hinj₁, hinj₂, -, -, ⟨d₁, -, n₁, m₁, b₁, a₁, hp₁, -, -⟩,
    ⟨d₂, -, n₂, m₂, b₂, a₂, hp₂, -, -⟩, -⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  exact ⟨hp₁.isFramedPoints fun i j h => (hinj₁ i j 0 h0 0 h0 h).1,
    hp₂.isFramedPoints fun i j h => (hinj₂ i j 0 h0 0 h0 h).1⟩

/-- **The stack lies in the cylinder.** -/
theorem IsStacking.subset_cylinder {k₁ k₂ : ℕ} {ξ₁ : Fin k₁ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {ξ₂ : Fin k₂ → ℝ → EuclideanSpace ℝ (Fin 3)} {L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsStacking ξ₁ ξ₂ L₁ L₂ L) : L ⊆ cylinder := by
  obtain ⟨⟨h₁, -⟩, ⟨h₂, -⟩⟩ := h.isDirectedRelLink
  obtain ⟨-, -, -, -, -, -, -, -, -, rfl⟩ := h
  rintro x (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · exact (stackUp_mem_cylinder (h₁.subset hp)).1.1
  · exact (stackUp_mem_cylinder (h₂.subset hp)).2.1

/-- **The first tangle is the part of the stack in the upper copy.**  The points of the cylinder
whose images in the upper copy of half the size lie in the stack are the points of the first
tangle. -/
theorem IsStacking.preimage_stackUp {k₁ k₂ : ℕ} {ξ₁ : Fin k₁ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {ξ₂ : Fin k₂ → ℝ → EuclideanSpace ℝ (Fin 3)} {L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsStacking ξ₁ ξ₂ L₁ L₂ L) : stackUp ⁻¹' L ∩ cylinder = L₁ := by
  obtain ⟨⟨h₁, -⟩, ⟨h₂, -⟩⟩ := h.isDirectedRelLink
  obtain ⟨-, -, -, -, -, -, -, -, htr, rfl⟩ := h
  apply Subset.antisymm
  · rintro p ⟨⟨p', hp', hpp'⟩ | ⟨q, hq, hpq⟩, hp⟩
    · rwa [← stackUp_injective hpp']
    · obtain ⟨-, -, -, hq1, -⟩ := (stackUp_eq_stackDown_iff hp (h₂.subset hq)).1 hpq.symm
      have hmem : stackDown q ∈ stackDown '' L₂ ∩ {p | p 1 = 0} :=
        ⟨mem_image_of_mem _ hq, by simp [stackDown, hq1]⟩
      rw [← htr] at hmem
      obtain ⟨⟨p', hp', hpp'⟩, -⟩ := hmem
      rwa [← stackUp_injective (hpp'.trans hpq)]
  · exact fun p hp => ⟨Or.inl (mem_image_of_mem _ hp), h₁.subset hp⟩

/-- **The second tangle is the part of the stack in the lower copy.**  The points of the cylinder
whose images in the lower copy of half the size lie in the stack are the points of the second
tangle. -/
theorem IsStacking.preimage_stackDown {k₁ k₂ : ℕ} {ξ₁ : Fin k₁ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {ξ₂ : Fin k₂ → ℝ → EuclideanSpace ℝ (Fin 3)} {L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsStacking ξ₁ ξ₂ L₁ L₂ L) : stackDown ⁻¹' L ∩ cylinder = L₂ := by
  obtain ⟨⟨h₁, -⟩, ⟨h₂, -⟩⟩ := h.isDirectedRelLink
  obtain ⟨-, -, -, -, -, -, -, -, htr, rfl⟩ := h
  apply Subset.antisymm
  · rintro q ⟨⟨p, hp, hpq⟩ | ⟨q', hq', hqq'⟩, hq⟩
    · obtain ⟨-, hp1, -, -, -⟩ := (stackUp_eq_stackDown_iff (h₁.subset hp) hq).1 hpq
      have hmem : stackUp p ∈ stackUp '' L₁ ∩ {p | p 1 = 0} :=
        ⟨mem_image_of_mem _ hp, by simp [stackUp, hp1]⟩
      rw [htr] at hmem
      obtain ⟨⟨q', hq', hqq'⟩, -⟩ := hmem
      rwa [← stackDown_injective (hqq'.trans hpq)]
    · rwa [← stackDown_injective hqq']
  · exact fun q hq => ⟨Or.inr (mem_image_of_mem _ hq), h₂.subset hq⟩

/-- A relative framed link of the cylinder that is straight near its ends contains the chords
over its framed points, to some positive depth. -/
theorem IsStraightLink.exists_chordPoint_mem {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ) {d : ℝ} (hd : 0 < d)
    {L : Set (EuclideanSpace ℝ (Fin 3))} (h : IsStraightLink ξ d L) :
    ∃ e : ℝ, 0 < e ∧ ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) e, chordPoint s (ξ i t) ∈ L := by
  obtain ⟨n, m, b, a, hp, hs, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, hends, hall⟩ := hp
  refine ⟨min d 1, lt_min hd one_pos, fun i t ht s hs' => Or.inr ?_⟩
  have hsd : s ∈ Icc (0 : ℝ) d := ⟨hs'.1, hs'.2.trans (min_le_left _ _)⟩
  have hs1 : s ≤ 1 := hs'.2.trans (min_le_right _ _)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hnt : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨j, hj⟩ := hall i
  obtain ⟨i₀, i₁, hij⟩ := hends j
  rcases hj with hj | hj
  · have hi : i₀ = i := by
      have := (hij 0 h0).1
      rw [hj, neg_zero] at this
      exact (hξ.2.2.1 i i₀ 0 h0 0 h0 this).1.symm
    subst hi
    refine ⟨j, s, -t, hs'.1, hs1, by rw [abs_neg]; exact abs_le.2 ht, ?_⟩
    rw [(hs j s hsd (-t) hnt).1, (hij (-t) hnt).1, neg_neg]
  · have hi : i₁ = i := by
      have := (hij 0 h0).2
      rw [hj] at this
      exact (hξ.2.2.1 i i₁ 0 h0 0 h0 this).1.symm
    subst hi
    refine ⟨j, 1 - s, t, by linarith, by linarith [hs'.1], abs_le.2 ht, ?_⟩
    rw [(hs j s hsd t ht).2, (hij t ht).2]

/-- **The tangles of a stack are straight near their ends.**  Each of the two tangles of a stack
contains the chords over its framed points, parallel to the second coordinate axis, to some
positive depth. -/
theorem IsStacking.exists_chordPoint_mem {k₁ k₂ : ℕ} {ξ₁ : Fin k₁ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {ξ₂ : Fin k₂ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))} (h : IsStacking ξ₁ ξ₂ L₁ L₂ L) :
    ∃ e : ℝ, 0 < e ∧
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) e, chordPoint s (ξ₁ i t) ∈ L₁) ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) e, chordPoint s (ξ₂ i t) ∈ L₂ := by
  obtain ⟨hξ₁, hξ₂⟩ := h.isFramedPoints
  obtain ⟨-, -, -, -, -, -, ⟨d₁, hd₁, h₁⟩, ⟨d₂, hd₂, h₂⟩, -⟩ := h
  obtain ⟨e₁, he₁, H₁⟩ := h₁.exists_chordPoint_mem hξ₁ hd₁
  obtain ⟨e₂, he₂, H₂⟩ := h₂.exists_chordPoint_mem hξ₂ hd₂
  exact ⟨min e₁ e₂, lt_min he₁ he₂,
    fun i t ht s hs => H₁ i t ht s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩,
    fun i t ht s hs => H₂ i t ht s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩⟩

/-- A ribbon that is straight near its ends leaves the boundary of the cylinder at once: if a
relative framed link of the cylinder is straight near its ends, to a positive depth, then each
of its framed points in the plane `x = 0` lies on the line `x = 0`, `y = 1` or on the line
`x = 0`, `y = -1`, strictly between the two lids.  The chord over a point of a lid would stay in
that lid. -/
theorem IsStraightLink.mem_lines {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ) {d : ℝ} (hd : 0 < d)
    {L : Set (EuclideanSpace ℝ (Fin 3))} (h : IsStraightLink ξ d L) {i : Fin k} {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (hx : ξ i t 0 = 0) :
    (ξ i t 1 = 1 ∨ ξ i t 1 = -1) ∧ 0 < ξ i t 2 ∧ ξ i t 2 < 1 := by
  obtain ⟨n, m, b, a, hp, hs, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, haN, hends, hall⟩ := hp
  have hbd := (StackBand.mem_regionBoundary_cyl_iff (ξ i t)).1 (hξ.2.2.2 i t ht)
  have hs0 : 0 < min d (1 / 2) := lt_min hd (by norm_num)
  have hs1 : min d (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsd : min d (1 / 2) ∈ Icc (0 : ℝ) d := ⟨hs0.le, min_le_left _ _⟩
  have hnt : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the point at a small depth on the chord over the framed point is an inner point of a ribbon
  have hchord : chordPoint (min d (1 / 2)) (ξ i t) ∉
      regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder := by
    obtain ⟨j, hj⟩ := hall i
    obtain ⟨i₀, i₁, hij⟩ := hends j
    rcases hj with hj | hj
    · have hi : i₀ = i := by
        have := (hij 0 h00).1
        rw [hj, neg_zero] at this
        exact (hξ.2.2.1 i i₀ 0 h00 0 h00 this).1.symm
      have heq : a j (min d (1 / 2), -t) = chordPoint (min d (1 / 2)) (ξ i t) := by
        rw [(hs j _ hsd (-t) hnt).1, (hij (-t) hnt).1, neg_neg, hi]
      rw [← heq]
      intro hmem
      rcases ((haN j (min d (1 / 2), -t) ⟨⟨hs0.le, hs1.le⟩, hnt⟩).2).1 hmem with h | h
      · exact hs0.ne' h
      · exact hs1.ne h
    · have hi : i₁ = i := by
        have := (hij 0 h00).2
        rw [hj] at this
        exact (hξ.2.2.1 i i₁ 0 h00 0 h00 this).1.symm
      have heq : a j (1 - min d (1 / 2), t) = chordPoint (min d (1 / 2)) (ξ i t) := by
        rw [(hs j _ hsd t ht).2, (hij t ht).2, hi]
      rw [← heq]
      intro hmem
      rcases ((haN j (1 - min d (1 / 2), t)
        ⟨⟨by linarith, by linarith⟩, ht⟩).2).1 hmem with h | h
      · have h' : 1 - min d (1 / 2) = 0 := h
        linarith
      · have h' : 1 - min d (1 / 2) = 1 := h
        linarith
  rw [StackBand.mem_regionBoundary_cyl_iff] at hchord
  simp only [chordPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hx] at hchord
  obtain ⟨⟨hc, hz0, hz1⟩, hside⟩ := hbd
  rw [hx] at hc hside
  have hy : ξ i t 1 ^ 2 ≤ 1 := by nlinarith
  have hlid : ¬ (ξ i t 2 = 0 ∨ ξ i t 2 = 1) := fun hz =>
    hchord ⟨⟨by nlinarith [mul_nonneg hs0.le (sq_nonneg (ξ i t 1)), sq_nonneg (min d (1 / 2))],
      hz0, hz1⟩, Or.inr hz⟩
  rw [not_or] at hlid
  have hsq : ξ i t 1 ^ 2 = 1 := by
    rcases hside with h | h | h
    · simpa using h
    · exact absurd h hlid.1
    · exact absurd h hlid.2
  refine ⟨?_, lt_of_le_of_ne hz0 (Ne.symm hlid.1), lt_of_le_of_ne hz1 hlid.2⟩
  have hfac : (ξ i t 1 - 1) * (ξ i t 1 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 hfac with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- **The ribbons of the tangles of a stack end on the top side and on the bottom side.**  In a
stack every framed point of either tangle lies on the top line `x = 0`, `y = 1` or on the bottom
line `x = 0`, `y = -1` of the cylinder, strictly between its two lids: the ribbons of the
tangles of the source meet the boundary in intervals of the upper and of the lower boundary.
A relative framed link with a framed point elsewhere on the boundary of the cylinder is not a
tangle of any stack. -/
theorem IsStacking.mem_lines {k₁ k₂ : ℕ} {ξ₁ : Fin k₁ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {ξ₂ : Fin k₂ → ℝ → EuclideanSpace ℝ (Fin 3)} {L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsStacking ξ₁ ξ₂ L₁ L₂ L) :
    (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      ξ₁ i t 0 = 0 ∧ (ξ₁ i t 1 = 1 ∨ ξ₁ i t 1 = -1) ∧ 0 < ξ₁ i t 2 ∧ ξ₁ i t 2 < 1) ∧
    ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      ξ₂ i t 0 = 0 ∧ (ξ₂ i t 1 = 1 ∨ ξ₂ i t 1 = -1) ∧ 0 < ξ₂ i t 2 ∧ ξ₂ i t 2 < 1 := by
  obtain ⟨hξ₁, hξ₂⟩ := h.isFramedPoints
  obtain ⟨hx₁, hx₂, -, -, -, -, ⟨d₁, hd₁, h₁⟩, ⟨d₂, hd₂, h₂⟩, -⟩ := h
  exact ⟨fun i t ht => ⟨(hx₁ i t ht).1, h₁.mem_lines hξ₁ hd₁ ht (hx₁ i t ht).1⟩,
    fun i t ht => ⟨(hx₂ i t ht).1, h₂.mem_lines hξ₂ hd₂ ht (hx₂ i t ht).1⟩⟩

/-- **The lower ends of the first tangle are the upper ends of the second.**  In a stack, the
framed points of the second tangle on the top line `x = 0`, `y = 1` are the framed points of the
first tangle on the bottom line `x = 0`, `y = -1`, moved up by `2`: the intervals in which the
ribbons of the first tangle meet the bottom side are identified with the intervals in which the
ribbons of the second meet the top side. -/
theorem IsStacking.image_bottom_eq_top {k₁ k₂ : ℕ} {ξ₁ : Fin k₁ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {ξ₂ : Fin k₂ → ℝ → EuclideanSpace ℝ (Fin 3)} {L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsStacking ξ₁ ξ₂ L₁ L₂ L) :
    (fun p : EuclideanSpace ℝ (Fin 3) => (!₂[p 0, p 1 + 2, p 2] : EuclideanSpace ℝ (Fin 3))) ''
        ((⋃ i, ξ₁ i '' Icc (-1 : ℝ) 1) ∩ {p | p 0 = 0 ∧ p 1 = -1}) =
      (⋃ i, ξ₂ i '' Icc (-1 : ℝ) 1) ∩ {p | p 0 = 0 ∧ p 1 = 1} := by
  obtain ⟨hξ₁, hξ₂⟩ := h.isFramedPoints
  obtain ⟨⟨h₁, -⟩, ⟨h₂, -⟩⟩ := h.isDirectedRelLink
  obtain ⟨-, -, -, -, -, -, -, -, htr, -⟩ := h
  rw [← h₁.inter_regionBoundary hξ₁, ← h₂.inter_regionBoundary hξ₂]
  have hbd : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ cylinder → p 0 = 0 → p 1 ^ 2 = 1 →
      p ∈ regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder := fun p hp h0 h1 =>
    (StackBand.mem_regionBoundary_cyl_iff p).2 ⟨hp, Or.inl (by rw [h0, h1]; norm_num)⟩
  apply Subset.antisymm
  · rintro _ ⟨p, ⟨⟨hp, -⟩, hp0, hp1⟩, rfl⟩
    have hmem : stackUp p ∈ stackUp '' L₁ ∩ {p | p 1 = 0} := by
      refine ⟨mem_image_of_mem _ hp, ?_⟩
      simp [stackUp, hp1]
    rw [htr] at hmem
    obtain ⟨⟨q, hq, hqp⟩, -⟩ := hmem
    obtain ⟨-, -, hq0, hq1, hq2⟩ :=
      (stackUp_eq_stackDown_iff (h₁.subset hp) (h₂.subset hq)).1 hqp.symm
    have hpq : (!₂[p 0, p 1 + 2, p 2] : EuclideanSpace ℝ (Fin 3)) = q := by
      ext i
      fin_cases i
      · simp [hp0, hq0]
      · simp [hp1, hq1]; norm_num
      · simp [hq2]
    show (!₂[p 0, p 1 + 2, p 2] : EuclideanSpace ℝ (Fin 3)) ∈ _
    rw [hpq]
    exact ⟨⟨hq, hbd q (h₂.subset hq) hq0 (by rw [hq1]; norm_num)⟩, hq0, hq1⟩
  · rintro q ⟨⟨hq, -⟩, hq0, hq1⟩
    have hmem : stackDown q ∈ stackDown '' L₂ ∩ {p | p 1 = 0} := by
      refine ⟨mem_image_of_mem _ hq, ?_⟩
      simp [stackDown, hq1]
    rw [← htr] at hmem
    obtain ⟨⟨p, hp, hpq⟩, -⟩ := hmem
    obtain ⟨hp0, hp1, -, -, hq2⟩ :=
      (stackUp_eq_stackDown_iff (h₁.subset hp) (h₂.subset hq)).1 hpq
    refine ⟨p, ⟨⟨hp, hbd p (h₁.subset hp) hp0 (by rw [hp1]; norm_num)⟩, hp0, hp1⟩, ?_⟩
    ext i
    fin_cases i
    · simp [hp0, hq0]
    · simp [hp1, hq1]; norm_num
    · simp [hq2]

/-- **The identified ends have equal oriented images.**  In a stack, every framed point of the
first tangle on the bottom side is matched by a framed point of the second tangle on the top side
in such a way that, in the two copies of half the size, the end `t ↦ ξ₁ i t` of a rectangle of the
first tangle and the start `t ↦ ξ₂ j (-t)` of a rectangle of the second tangle are the same
parametrised interval of the middle plane `y = 0`; and conversely. -/
theorem IsStacking.exists_stackDown_eq_stackUp {k₁ k₂ : ℕ}
    {ξ₁ : Fin k₁ → ℝ → EuclideanSpace ℝ (Fin 3)} {ξ₂ : Fin k₂ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))} (h : IsStacking ξ₁ ξ₂ L₁ L₂ L) :
    (∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, ξ₁ i t 1 = -1) →
      ∃ j, ∀ t ∈ Icc (-1 : ℝ) 1, stackDown (ξ₂ j (-t)) = stackUp (ξ₁ i t) ∧
        stackUp (ξ₁ i t) 1 = 0) ∧
    ∀ j, (∀ t ∈ Icc (-1 : ℝ) 1, ξ₂ j t 1 = 1) →
      ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, stackUp (ξ₁ i (-t)) = stackDown (ξ₂ j t) ∧
        stackDown (ξ₂ j t) 1 = 0 := by
  obtain ⟨hx₁, hx₂, -, -, hlow, hupp, -⟩ := h
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · obtain ⟨j, hj⟩ := hlow i hi
    refine ⟨j, fun t ht => ⟨?_, by simp [stackUp, hi t ht]⟩⟩
    rw [hj (-t) (hneg t ht), neg_neg]
    ext l
    fin_cases l <;> simp [stackUp, stackDown, (hx₁ i t ht).1, hi t ht]
  · obtain ⟨i, hi⟩ := hupp j hj
    refine ⟨i, fun t ht => ⟨?_, by simp [stackDown, hj t ht]⟩⟩
    rw [hi (-t) (hneg t ht), neg_neg]
    ext l
    fin_cases l <;> simp [stackUp, stackDown, (hx₂ j t ht).1, hj t ht]

/-- **The ends of a stack.**  A stack of two tangles meets the boundary of the cylinder exactly
in the framed points of the first tangle on the top line `x = 0`, `y = 1` and in the framed
points of the second tangle on the bottom line `x = 0`, `y = -1`: the stack of a tangle with `k`
upper ends on a tangle with `m` lower ends has `k` upper and `m` lower ends, as in the
source. -/
theorem IsStacking.inter_regionBoundary {k₁ k₂ : ℕ} {ξ₁ : Fin k₁ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {ξ₂ : Fin k₂ → ℝ → EuclideanSpace ℝ (Fin 3)} {L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsStacking ξ₁ ξ₂ L₁ L₂ L) :
    L ∩ regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder =
      (⋃ i, ξ₁ i '' Icc (-1 : ℝ) 1) ∩ {p | p 1 = 1} ∪
        (⋃ i, ξ₂ i '' Icc (-1 : ℝ) 1) ∩ {p | p 1 = -1} := by
  obtain ⟨hξ₁, hξ₂⟩ := h.isFramedPoints
  obtain ⟨⟨h₁, -⟩, ⟨h₂, -⟩⟩ := h.isDirectedRelLink
  obtain ⟨hline₁, hline₂⟩ := h.mem_lines
  obtain ⟨-, -, -, -, -, -, -, -, -, rfl⟩ := h
  have hb₁ := h₁.inter_regionBoundary hξ₁
  have hb₂ := h₂.inter_regionBoundary hξ₂
  -- a point of a tangle on a lid of the cylinder would be a framed point on the lid
  have hlid₁ : ∀ p ∈ L₁, ¬ (p 2 = 0 ∨ p 2 = 1) := fun p hp hz => by
    have hmem : p ∈ L₁ ∩ regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder :=
      ⟨hp, (StackBand.mem_regionBoundary_cyl_iff p).2 ⟨h₁.subset hp, Or.inr hz⟩⟩
    rw [hb₁] at hmem
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hmem
    obtain ⟨-, -, h0, h1⟩ := hline₁ i t ht
    rcases hz with hz | hz <;> linarith
  have hlid₂ : ∀ p ∈ L₂, ¬ (p 2 = 0 ∨ p 2 = 1) := fun p hp hz => by
    have hmem : p ∈ L₂ ∩ regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder :=
      ⟨hp, (StackBand.mem_regionBoundary_cyl_iff p).2 ⟨h₂.subset hp, Or.inr hz⟩⟩
    rw [hb₂] at hmem
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hmem
    obtain ⟨-, -, h0, h1⟩ := hline₂ i t ht
    rcases hz with hz | hz <;> linarith
  have hup : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = 0 → p 1 = 1 → stackUp p = p := fun p h0 h1 => by
    ext i
    fin_cases i <;> simp [stackUp, h0, h1]
  have hdown : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = 0 → p 1 = -1 → stackDown p = p :=
    fun p h0 h1 => by
      ext i
      fin_cases i
      · simp [stackDown, h0]
      · simp [stackDown, h1]
        norm_num
      · simp [stackDown]
  apply Subset.antisymm
  · rintro q ⟨⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, hq⟩
    · obtain ⟨-, hside | hz⟩ := (StackBand.mem_regionBoundary_cyl_iff _).1 hq
      · have hpc := (h₁.subset hp).1
        simp only [stackUp, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hside
        have hp1 : p 1 = 1 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 - 1)]
        have hp0 : p 0 = 0 := by
          rw [hp1] at hpc
          nlinarith [sq_nonneg (p 0)]
        rw [hup p hp0 hp1]
        refine Or.inl ⟨?_, hp1⟩
        rw [← hb₁]
        exact ⟨hp, (StackBand.mem_regionBoundary_cyl_iff p).2
          ⟨h₁.subset hp, Or.inl (by rw [hp0, hp1]; norm_num)⟩⟩
      · exact absurd (by simpa [stackUp] using hz) (hlid₁ p hp)
    · obtain ⟨-, hside | hz⟩ := (StackBand.mem_regionBoundary_cyl_iff _).1 hq
      · have hpc := (h₂.subset hp).1
        simp only [stackDown, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hside
        have hp1 : p 1 = -1 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 + 1)]
        have hp0 : p 0 = 0 := by
          rw [hp1] at hpc
          nlinarith [sq_nonneg (p 0)]
        rw [hdown p hp0 hp1]
        refine Or.inr ⟨?_, hp1⟩
        rw [← hb₂]
        exact ⟨hp, (StackBand.mem_regionBoundary_cyl_iff p).2
          ⟨h₂.subset hp, Or.inl (by rw [hp0, hp1]; norm_num)⟩⟩
      · exact absurd (by simpa [stackDown] using hz) (hlid₂ p hp)
  · rintro q (⟨hq, hq1⟩ | ⟨hq, hq1⟩)
    · have hq1' : q 1 = 1 := hq1
      have hq0 : q 0 = 0 := by
        obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
        exact (hline₁ i t ht).1
      rw [← hb₁] at hq
      exact ⟨Or.inl ⟨q, hq.1, hup q hq0 hq1'⟩, hq.2⟩
    · have hq1' : q 1 = -1 := hq1
      have hq0 : q 0 = 0 := by
        obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
        exact (hline₂ i t ht).1
      rw [← hb₂] at hq
      exact ⟨Or.inr ⟨q, hq.1, hdown q hq0 hq1'⟩, hq.2⟩

/-- A point of `ℝ³` strictly inside the lateral surface and strictly between the lids is an
interior point of the cylinder. -/
theorem mem_interior_cylinder {p : EuclideanSpace ℝ (Fin 3)} (h : p 0 ^ 2 + p 1 ^ 2 < 1)
    (h0 : 0 < p 2) (h1 : p 2 < 1) : p ∈ interior cylinder := by
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 < 1 ∧ 0 < q 2 ∧ q 2 < 1} :=
    (isOpen_lt (((SlabBand.continuous_apply 0).pow 2).add ((SlabBand.continuous_apply 1).pow 2))
      continuous_const).inter ((isOpen_lt continuous_const (SlabBand.continuous_apply 2)).inter
        (isOpen_lt (SlabBand.continuous_apply 2) continuous_const))
  have hsub : {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 < 1 ∧ 0 < q 2 ∧ q 2 < 1} ⊆
      cylinder := fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
  exact interior_maximal hsub hopen ⟨h, h0, h1⟩

/-- An interior point of the cylinder lies strictly inside the lateral surface. -/
theorem sq_add_sq_lt_one_of_mem_interior_cylinder {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ interior cylinder) : p 0 ^ 2 + p 1 ^ 2 < 1 := by
  have hc : Continuous fun τ : ℝ => p + τ • (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem : (fun τ : ℝ => p + τ • (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3))) ⁻¹'
      interior cylinder ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have hτ : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have h := (interior_subset (hball hτ)).1
  simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul] at h
  have h' : (1 + ε / 2) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) ≤ 1 := by
    have : (1 + ε / 2) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) =
        (p 0 + ε / 2 * p 0) ^ 2 + (p 1 + ε / 2 * p 1) ^ 2 := by ring
    rw [this]
    exact h
  by_contra hlt
  rw [not_lt] at hlt
  nlinarith [mul_le_mul_of_nonneg_left hlt (sq_nonneg (1 + ε / 2))]

/-- Without framed points a relative framed link of the cylinder has no ends, and is straight
near them to every depth. -/
theorem IsRelLink.isStraightLink_of_fin_zero {ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)}
    {L : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ L) (d : ℝ) :
    IsStraightLink ξ d L := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  rw [isRelBandSystem_fin_zero_iff] at hp
  obtain rfl := hp.eq_zero_of_fin_zero
  exact ⟨n, 0, b, a, hp, fun j => j.elim0, rfl⟩

/-- **Stacking tangles without end points.**  Without framed points any two framed links in the
cylinder can be stacked: the stack is the union of the copy of the first in the upper half of
the cylinder and of the copy of the second in the lower half, and the two copies are disjoint. -/
theorem isStacking_of_fin_zero {ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)}
    {L₁ L₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (h₁ : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ L₁)
    (h₂ : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ L₂) :
    IsStacking ξ ξ L₁ L₂ (stackUp '' L₁ ∪ stackDown '' L₂) ∧
      Disjoint (stackUp '' L₁) (stackDown '' L₂) := by
  have hup : ∀ p ∈ L₁, 0 < stackUp p 1 := fun p hp => by
    have h := sq_add_sq_lt_one_of_mem_interior_cylinder (h₁.subset_interior_of_fin_zero hp)
    have h1 : -1 < p 1 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 - 1)]
    simp only [stackUp, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  have hdown : ∀ q ∈ L₂, stackDown q 1 < 0 := fun q hq => by
    have h := sq_add_sq_lt_one_of_mem_interior_cylinder (h₂.subset_interior_of_fin_zero hq)
    have h1 : q 1 < 1 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1 + 1)]
    simp only [stackDown, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, ⟨1, one_pos, h₁.isStraightLink_of_fin_zero 1⟩,
    ⟨1, one_pos, h₂.isStraightLink_of_fin_zero 1⟩, ?_, rfl⟩, ?_⟩
  · apply Subset.antisymm
    · rintro x ⟨⟨p, hp, rfl⟩, hx⟩
      exact absurd hx (hup p hp).ne'
    · rintro x ⟨⟨q, hq, rfl⟩, hx⟩
      exact absurd hx (hdown q hq).ne
  · refine Set.disjoint_left.2 ?_
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    have h := hdown q hq
    rw [hpq] at h
    exact lt_asymm h (hup p hp)

/-- **A trivial knot on top and a trivial knot at the bottom.**  In the cylinder without framed
points there is a trivial framed knot `C`.  Stacked on the empty tangle it is its copy in the
upper half of the cylinder, and the empty tangle stacked on it is its copy in the lower half.
These two differ: the copy in the lower half is not `C` stacked on the empty tangle, and the copy
in the upper half is not the empty tangle stacked on `C`. -/
theorem exists_isStacking_trivialKnot (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    ∃ C : Set (EuclideanSpace ℝ (Fin 3)),
      IsRelTrivialUnion (Manifold.Orientation.euclidean 3) cylinder ξ ∅ C ∧
      IsStacking ξ ξ C ∅ (stackUp '' C) ∧ IsStacking ξ ξ ∅ C (stackDown '' C) ∧
      ¬ IsStacking ξ ξ C ∅ (stackDown '' C) ∧ ¬ IsStacking ξ ξ ∅ C (stackUp '' C) := by
  have hctr : (!₂[0, 0, 1 / 2] : EuclideanSpace ℝ (Fin 3)) ∈ interior cylinder :=
    mem_interior_cylinder (by simp) (by simp) (by simp; norm_num)
  obtain ⟨φ, hφ, -, hrange⟩ := exists_isOrientedBall (Manifold.Orientation.euclidean 3)
    finrank_euclideanSpace_fin
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))))
    (isOpen_interior.mem_nhds hctr)
  obtain ⟨T, hT, -⟩ := exists_isTrivialUnion_empty hφ
  have hsub : φ '' standardAnnulus ⊆ interior cylinder :=
    (image_subset_range _ _).trans hrange
  have hE := isRelLink_empty (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) cylinder ξ
  have hC : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ (φ '' standardAnnulus) :=
    isRelLink_fin_zero_iff_subset_interior.2 ⟨T, hT, hsub⟩
  have hne : (φ '' standardAnnulus).Nonempty := by
    obtain ⟨p, hp⟩ : standardAnnulus.Nonempty := by
      rw [← bandSet_tiltedBand_zero]
      refine ⟨tiltedBand 0 (0, 0), (0 : Fin 1), 0, 0, by simp, rfl⟩
    exact ⟨φ p, mem_image_of_mem φ hp⟩
  have hwall : ∀ p ∈ φ '' standardAnnulus, ¬ (p 0 = 0 ∧ p 1 = -1) := fun p hp h => by
    have := sq_add_sq_lt_one_of_mem_interior_cylinder (hsub hp)
    rw [h.1, h.2] at this
    norm_num at this
  have hwall' : ∀ p ∈ φ '' standardAnnulus, ¬ (p 0 = 0 ∧ p 1 = 1) := fun p hp h => by
    have := sq_add_sq_lt_one_of_mem_interior_cylinder (hsub hp)
    rw [h.1, h.2] at this
    norm_num at this
  have h1 := (isStacking_of_fin_zero hC hE).1
  have h2 := (isStacking_of_fin_zero hE hC).1
  rw [image_empty, union_empty] at h1
  rw [image_empty, empty_union] at h2
  refine ⟨φ '' standardAnnulus, ⟨hE, hC, φ, hφ, (image_subset_range _ _).trans hrange, by simp,
    by rw [empty_union]⟩, h1, h2, fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, hp⟩ := hne
    have hmem : p ∈ stackUp ⁻¹' (stackDown '' (φ '' standardAnnulus)) ∩ cylinder := by
      rw [h.preimage_stackUp]
      exact hp
    obtain ⟨⟨q, hq, hqp⟩, hpc⟩ := hmem
    obtain ⟨h0, h1', -⟩ := (stackUp_eq_stackDown_iff hpc (hC.subset hq)).1 hqp.symm
    exact hwall p hp ⟨h0, h1'⟩
  · obtain ⟨q, hq⟩ := hne
    have hmem : q ∈ stackDown ⁻¹' (stackUp '' (φ '' standardAnnulus)) ∩ cylinder := by
      rw [h.preimage_stackDown]
      exact hq
    obtain ⟨⟨p, hp, hpq⟩, hqc⟩ := hmem
    obtain ⟨-, -, h0, h1', -⟩ := (stackUp_eq_stackDown_iff (hC.subset hp) hqc).1 hpq
    exact hwall' q hq ⟨h0, h1'⟩

/-- The band of half-width `w` at the height `c` in the plane `x = 0`, bent by `e`: the set of
the points `(0, y, z)` with `|y| ≤ 1` and `|z - c - e (1 - y²)| ≤ w`.  For `e = 0` it is the
flat band of the chords over the interval of the top line `x = 0`, `y = 1` about the height `c`,
the identity tangle on one strand. -/
abbrev bandSetAt (c w e : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - e * (1 - p 1 ^ 2)| ≤ w}

/-- **The identity tangle is straight near its ends.**  The flat band is a relative framed link
of the cylinder, with the intervals of half-width `w` about the height `c` on the top line and
on the bottom line as its framed points, and it runs along the chords over its two ends to the
depth `1 / 4`. -/
theorem isStraightLink_bandSetAt {c w : ℝ} (hw : 0 < w) (h0 : w < c) (h1 : c + w < 1) :
    IsStraightLink (StackBand.points c w) (1 / 4) (bandSetAt c w 0) := by
  refine ⟨0, 1, fun i => i.elim0, fun _ => StackBand.band c w 0,
    StackBand.isRelLinkParam_band hw (by simpa using h0) (by simpa using h1), ?_, ?_⟩
  · intro j s hs t _
    have h1s : (3 : ℝ) / 4 ≤ 1 - s := by linarith [hs.2]
    show StackBand.band c w 0 (s, t) = chordPoint s (StackBand.band c w 0 (0, t)) ∧
      StackBand.band c w 0 (1 - s, t) = chordPoint s (StackBand.band c w 0 (1, t))
    rw [StackBand.band_of_le c w 0 hs.2, StackBand.band_of_le c w 0 (by norm_num : (0 : ℝ) ≤ 1 / 4),
      StackBand.band_of_ge c w 0 h1s, StackBand.band_of_ge c w 0 (by norm_num : (3 : ℝ) / 4 ≤ 1)]
    constructor <;> ext i <;> fin_cases i <;> simp [chordPoint]
  · have hb : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) = ∅ := by
      ext x
      simp [bandSet]
    rw [hb, empty_union, StackBand.arcSet_band c 0 hw]

/-- **The identity tangle stacked on itself is the identity tangle.**  The flat band of the
chords over an interval of the top line is straight near its ends, its lower end lies under its
upper end, and the union of its copies in the upper and in the lower half of the cylinder is the
band itself, a relative framed link of the cylinder with the same two framed points. -/
theorem isStacking_bandSetAt {c w : ℝ} (hw : 0 < w) (h0 : w < c) (h1 : c + w < 1) :
    IsStacking (StackBand.points c w) (StackBand.points c w) (bandSetAt c w 0) (bandSetAt c w 0)
        (bandSetAt c w 0) ∧
      IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder (StackBand.points c w)
        (bandSetAt c w 0) := by
  have hs := isStraightLink_bandSetAt hw h0 h1
  have hl : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      StackBand.points c w i t 0 = 0 ∧ |StackBand.points c w i t 1| = 1 := fun i t _ => by
    refine ⟨StackBand.points_apply_zero c w i t, ?_⟩
    rw [StackBand.points_apply_one]
    split_ifs <;> simp
  have h0mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hlow : ∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, StackBand.points c w i t 1 = -1) →
      ∃ j, ∀ t ∈ Icc (-1 : ℝ) 1,
        StackBand.points c w j t = !₂[0, 1, StackBand.points c w i (-t) 2] := fun i hi => by
    refine ⟨0, fun t _ => ?_⟩
    have hi1 : i = 1 := by
      by_contra hne
      have h := hi 0 h0mem
      rw [StackBand.points_apply_one, if_pos (by omega)] at h
      norm_num at h
    rw [hi1, StackBand.points_zero, StackBand.points_apply_two]
    simp
  have hupp : ∀ j, (∀ t ∈ Icc (-1 : ℝ) 1, StackBand.points c w j t 1 = 1) →
      ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1,
        StackBand.points c w i t = !₂[0, -1, StackBand.points c w j (-t) 2] := fun j hj => by
    refine ⟨1, fun t _ => ?_⟩
    have hj0 : j = 0 := by
      by_contra hne
      have h := hj 0 h0mem
      rw [StackBand.points_apply_one, if_neg hne] at h
      norm_num at h
    rw [hj0, StackBand.points_one, StackBand.points_apply_two]
    simp [sub_eq_add_neg]
  have hinj := (StackBand.isFramedPoints_points hw h0 h1).2.2.1
  refine ⟨⟨hl, hl, hinj, hinj, hlow, hupp, ⟨1 / 4, by norm_num, hs⟩, ⟨1 / 4, by norm_num, hs⟩,
    ?_, ?_⟩, hs.isDirectedRelLink (by norm_num)⟩
  · exact (StackBand.image_upper_band_inter c w 0).trans
      (StackBand.image_lower_band_inter c w 0).symm
  · exact (StackBand.image_upper_union_image_lower c w).symm

/-- **A bent band cannot be stacked.**  The band bent in the middle is a relative framed link of
the cylinder with the same two framed points as the flat band, but it leaves its upper end
obliquely, not along the chords, and it is neither the first nor the second tangle of any
stack. -/
theorem not_isStacking_bandSetAt_bent {c w e : ℝ} (hw : 0 < w) (he : e ≠ 0) (h0 : w + |e| < c)
    (h1 : c + w + |e| < 1) {k : ℕ} (ξ' : Fin k → ℝ → EuclideanSpace ℝ (Fin 3))
    (L' L : Set (EuclideanSpace ℝ (Fin 3))) :
    IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder (StackBand.points c w)
        (bandSetAt c w e) ∧
      ¬ IsStacking (StackBand.points c w) ξ' (bandSetAt c w e) L' L ∧
      ¬ IsStacking ξ' (StackBand.points c w) L' (bandSetAt c w e) L := by
  have h0' : w < c := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg e)) h0
  have h1' : c + w < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg e)) h1
  have key : ∀ d : ℝ, 0 < d → ¬ IsStraightLink (StackBand.points c w) d (bandSetAt c w e) := by
    intro d hd hs
    obtain ⟨e', he', H⟩ :=
      hs.exists_chordPoint_mem (StackBand.isFramedPoints_points hw h0' h1') hd
    have hpos : 0 < min e' 1 := lt_min he' one_pos
    have hle : min e' 1 < 2 := lt_of_le_of_lt (min_le_right _ _) one_lt_two
    obtain ⟨t, ht, hnot⟩ := StackBand.exists_chord_notMem c w he hpos hle
    apply hnot
    have hmem := H 0 t ht (min e' 1) ⟨hpos.le, min_le_left _ _⟩
    have heq : chordPoint (min e' 1) (StackBand.points c w 0 t) =
        !₂[0, 1 - min e' 1, c + w * t] := by
      ext i
      fin_cases i <;> simp [chordPoint, StackBand.points]
    rwa [heq] at hmem
  refine ⟨StackBand.isDirectedRelLink_band hw h0 h1, ?_, ?_⟩
  · rintro ⟨-, -, -, -, -, -, ⟨d, hd, hs⟩, -⟩
    exact key d hd hs
  · rintro ⟨-, -, -, -, -, -, -, ⟨d, hd, hs⟩, -⟩
    exact key d hd hs

/-- **Tangles whose ends do not match cannot be stacked.**  Two flat bands at different heights
are not the two tangles of a stack: the lower end of the first does not lie over the upper end
of the second. -/
theorem not_isStacking_bandSetAt_of_ne {c c' w : ℝ} (hw : 0 < w) (hc : c ≠ c')
    (L : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsStacking (StackBand.points c w) (StackBand.points c' w) (bandSetAt c w 0)
      (bandSetAt c' w 0) L := by
  rintro ⟨-, -, -, -, -, -, -, -, htr, -⟩
  exact StackBand.axisInterval_ne hw.le hc
    ((StackBand.image_upper_band_inter c w 0).symm.trans
      (htr.trans (StackBand.image_lower_band_inter c' w 0)))

/-- **Tangles whose ends are directed differently cannot be stacked.**  The flat band is a
relative framed link of the cylinder, straight near its ends, also for its two framed points run
through the other way, the framed points `StackBand.points c (-w)`; as sets its ends are the
same.  But the flat band with the one pair of framed points is stacked neither on nor under the
flat band with the other pair: the lower framed point of the first tangle of a stack is the upper
framed point of the second moved down and run through backwards, and here it is the upper one
moved down and run through forwards. -/
theorem not_isStacking_bandSetAt_turned {c w : ℝ} (hw : 0 < w) (h0 : w < c) (h1 : c + w < 1)
    (L : Set (EuclideanSpace ℝ (Fin 3))) :
    IsStraightLink (StackBand.points c (-w)) (1 / 4) (bandSetAt c w 0) ∧
      ¬ IsStacking (StackBand.points c w) (StackBand.points c (-w)) (bandSetAt c w 0)
        (bandSetAt c w 0) L ∧
      ¬ IsStacking (StackBand.points c (-w)) (StackBand.points c w) (bandSetAt c w 0)
        (bandSetAt c w 0) L := by
  have hw' : -w ≠ 0 := neg_ne_zero.2 hw.ne'
  have h1mem : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  refine ⟨⟨0, 1, fun i => i.elim0, fun _ => StackBand.band c (-w) 0,
    StackBand.isRelLinkParam_band_of_ne hw' (by simpa [abs_of_pos hw] using h0)
      (by simpa [abs_of_pos hw] using h1), ?_, ?_⟩, ?_, ?_⟩
  · intro j s hs t _
    have h1s : (3 : ℝ) / 4 ≤ 1 - s := by linarith [hs.2]
    show StackBand.band c (-w) 0 (s, t) = chordPoint s (StackBand.band c (-w) 0 (0, t)) ∧
      StackBand.band c (-w) 0 (1 - s, t) = chordPoint s (StackBand.band c (-w) 0 (1, t))
    rw [StackBand.band_of_le c (-w) 0 hs.2,
      StackBand.band_of_le c (-w) 0 (by norm_num : (0 : ℝ) ≤ 1 / 4),
      StackBand.band_of_ge c (-w) 0 h1s,
      StackBand.band_of_ge c (-w) 0 (by norm_num : (3 : ℝ) / 4 ≤ 1)]
    constructor <;> ext i <;> fin_cases i <;> simp [chordPoint]
  · have hb : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) = ∅ := by
      ext x
      simp [bandSet]
    rw [hb, empty_union, StackBand.arcSet_band_of_ne c 0 hw', abs_neg, abs_of_pos hw]
  · rintro ⟨-, -, -, -, hlow, -⟩
    obtain ⟨j, hj⟩ := hlow 1 fun t _ => by rw [StackBand.points_apply_one]; simp
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) (hj 1 h1mem)
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hj 1 h1mem)
    simp only [StackBand.points_apply_one, StackBand.points_apply_two, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at e1 e2
    by_cases hj0 : j = 0
    · rw [if_pos hj0] at e2
      norm_num at e2
      linarith
    · rw [if_neg hj0] at e1
      norm_num at e1
  · rintro ⟨-, -, -, -, hlow, -⟩
    obtain ⟨j, hj⟩ := hlow 1 fun t _ => by rw [StackBand.points_apply_one]; simp
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) (hj 1 h1mem)
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hj 1 h1mem)
    simp only [StackBand.points_apply_one, StackBand.points_apply_two, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at e1 e2
    by_cases hj0 : j = 0
    · rw [if_pos hj0] at e2
      norm_num at e2
      linarith
    · rw [if_neg hj0] at e1
      norm_num at e1

/-- **No framed point of a stack is listed twice.**  Give the flat band, beside its two framed
points, a third interval with the centre of one of them: the middle half of the upper framed
point, or of the lower one.  With these three intervals the band is still swept out as a relative
framed link of the cylinder, straight near its ends: the conditions on the bands see the framed
points only as the ends of the rectangles and through their centres.  But it is stacked neither
on nor under the flat band with its own two framed points, whatever the stack: the framed points
of each tangle of a stack are pairwise disjoint. -/
theorem not_isStacking_bandSetAt_padded {c w : ℝ} (hw : 0 < w) (h0 : w < c) (h1 : c + w < 1)
    (i : Fin 2) (L : Set (EuclideanSpace ℝ (Fin 3))) :
    IsStraightLink
        ![StackBand.points c w 0, StackBand.points c w 1, StackBand.points c (w / 2) i] (1 / 4)
        (bandSetAt c w 0) ∧
      ¬ IsStacking ![StackBand.points c w 0, StackBand.points c w 1, StackBand.points c (w / 2) i]
          (StackBand.points c w) (bandSetAt c w 0) (bandSetAt c w 0) L ∧
      ¬ IsStacking (StackBand.points c w)
          ![StackBand.points c w 0, StackBand.points c w 1, StackBand.points c (w / 2) i]
          (bandSetAt c w 0) (bandSetAt c w 0) L := by
  have h0mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hcentre : ∀ l : Fin 2, StackBand.points c w l 0 = StackBand.points c (w / 2) l 0 := by
    intro l
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    · simp [StackBand.points_zero]
    · simp [StackBand.points_one]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨n, m, b, a, hp, hst, hL⟩ := isStraightLink_bandSetAt hw h0 h1
    refine ⟨n, m, b, a, hp.of_forall_exists (fun l => ?_) (fun l => ?_), hst, hL⟩
    · obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
      · exact ⟨0, fun t _ => rfl⟩
      · exact ⟨1, fun t _ => rfl⟩
    · fin_cases l
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨i, (hcentre i).symm⟩
  · rintro ⟨-, -, hinj, -⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact absurd (hinj 0 2 0 h0mem 0 h0mem (hcentre 0)).1 (by decide)
    · exact absurd (hinj 1 2 0 h0mem 0 h0mem (hcentre 1)).1 (by decide)
  · rintro ⟨-, -, -, hinj, -⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact absurd (hinj 0 2 0 h0mem 0 h0mem (hcentre 0)).1 (by decide)
    · exact absurd (hinj 1 2 0 h0mem 0 h0mem (hcentre 1)).1 (by decide)

/-- The two framed points of a band from the height `a` to the height `b`: the interval of
half-length `w` about the height `a` on the top line `x = 0`, `y = 1`, run through upwards, and
the interval of half-length `w` about the height `b` on the bottom line `x = 0`, `y = -1`, run
through downwards. -/
abbrev slantPoints (a b w : ℝ) : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fun t => !₂[0, 1, a + w * t], fun t => !₂[0, -1, b - w * t]]

/-- The slanted band of half-width `w` in the plane `x = 0` from the height `c₀` on the top line
to the height `c₁` on the bottom line: the set of the points `(0, y, z)` with `|y| ≤ 1` and
`|z - c₀ - (c₁ - c₀) σ(y)| ≤ w`, where the smooth step `σ(y) = Real.smoothTransition (1 / 2 - y)`
is `0` for `y ≥ 1 / 2` and `1` for `y ≤ -1 / 2`. -/
abbrev slantSet (c₀ c₁ w : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c₀ - (c₁ - c₀) * Real.smoothTransition (1 / 2 - p 1)| ≤ w}

/-- The band of half-width `w` in the plane `x = 0` whose centre line runs from the height `c₀`
on the top line to the height `c₁` on the axis `x = y = 0` over the upper half of the cylinder,
and from there to the height `c₂` on the bottom line over the lower half: the centre line
`z = c₀ + (c₁ - c₀) σ(2 y - 1) + (c₂ - c₁) σ(2 y + 1)`, with the step `σ` of `Skein.slantSet`. -/
abbrev slantStackSet (c₀ c₁ c₂ w : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 = 0 ∧ |p 1| ≤ 1 ∧
    |p 2 - c₀ - ((c₁ - c₀) * Real.smoothTransition (3 / 2 - 2 * p 1) +
      (c₂ - c₁) * Real.smoothTransition (-1 / 2 - 2 * p 1))| ≤ w}

/-- Bands between different heights have different framed points: the families
`Skein.slantPoints a b w` and `Skein.slantPoints a' b' w` are the same only for `a = a'` and
`b = b'`. -/
theorem slantPoints_eq_iff {a b a' b' w : ℝ} :
    slantPoints a b w = slantPoints a' b' w ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    have e0 := congrArg (fun ξ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) => ξ 0 0 2) h
    have e1 := congrArg (fun ξ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) => ξ 1 0 2) h
    simp at e0 e1
    exact ⟨e0, e1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Stacking tangles with different framed points.**  The slanted band from the height `c₀`
to the height `c₁`, stacked on the slanted band from `c₁` to a third height `c₂`, is the band
from `c₀` through `c₁` on the axis to `c₂`.  The two tangles of a stack need not have the same
framed points: here they have the same only when the three heights are equal.  The stack is a
relative framed link of the cylinder whose framed points are the upper framed point of the
first tangle, at the height `c₀`, and the lower framed point of the second, at the height `c₂`,
and it is again straight near its ends; where the two tangles are joined, at the height `c₁` on
the axis, the stack has no end. -/
theorem isStacking_slantSet {c₀ c₁ c₂ w : ℝ} (hw : 0 < w) (h0 : w < c₀) (h0' : c₀ + w < 1)
    (h1 : w < c₁) (h1' : c₁ + w < 1) (h2 : w < c₂) (h2' : c₂ + w < 1) :
    IsStacking (slantPoints c₀ c₁ w) (slantPoints c₁ c₂ w) (slantSet c₀ c₁ w) (slantSet c₁ c₂ w)
        (slantStackSet c₀ c₁ c₂ w) ∧
      (slantPoints c₀ c₁ w = slantPoints c₁ c₂ w ↔ c₀ = c₁ ∧ c₁ = c₂) ∧
      IsStraightLink (slantPoints c₀ c₂ w) (1 / 4) (slantStackSet c₀ c₁ c₂ w) ∧
      IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder (slantPoints c₀ c₂ w)
        (slantStackSet c₀ c₁ c₂ w) := by
  have hs := StackBand.isStraightLink_slantStack hw h0 h0' h1 h1' h2 h2'
  refine ⟨?_, slantPoints_eq_iff, hs, hs.isDirectedRelLink (by norm_num)⟩
  exact ⟨fun i t _ => StackBand.endPoints_apply_zero c₀ c₁ w i t,
    fun i t _ => StackBand.endPoints_apply_zero c₁ c₂ w i t,
    fun i j t _ t' _ h => StackBand.endPoints_injective c₀ c₁ hw.ne' i j t t' h,
    fun i j t _ t' _ h => StackBand.endPoints_injective c₁ c₂ hw.ne' i j t t' h,
    fun i hi => StackBand.exists_endPoints_eq_of_lower c₀ c₁ c₂ w i hi,
    fun j hj => StackBand.exists_endPoints_eq_of_upper c₀ c₁ c₂ w j hj,
    ⟨1 / 4, by norm_num, StackBand.isStraightLink_slantSet hw h0 h0' h1 h1'⟩,
    ⟨1 / 4, by norm_num, StackBand.isStraightLink_slantSet hw h1 h1' h2 h2'⟩,
    (StackBand.stackUp_image_slantSet_inter c₀ c₁ w).trans
      (StackBand.stackDown_image_slantSet_inter c₁ c₂ w).symm,
    (StackBand.stackUp_image_slantSet_union c₀ c₁ c₂ w).symm⟩

/-- **Two tangles can be stacked exactly when their ends match.**  The slanted band from `c₀` to
`c₁` is the first and the slanted band from `c₁'` to `c₂` the second tangle of a stack exactly
when `c₁ = c₁'`, when the first ends over the start of the second, and then the stack is the
band from `c₀` through `c₁` on the axis to `c₂` and no other set. -/
theorem isStacking_slantSet_iff {c₀ c₁ c₁' c₂ w : ℝ} (hw : 0 < w) (h0 : w < c₀)
    (h0' : c₀ + w < 1) (h1 : w < c₁) (h1' : c₁ + w < 1) (h2 : w < c₂) (h2' : c₂ + w < 1)
    (L : Set (EuclideanSpace ℝ (Fin 3))) :
    IsStacking (slantPoints c₀ c₁ w) (slantPoints c₁' c₂ w) (slantSet c₀ c₁ w)
        (slantSet c₁' c₂ w) L ↔
      c₁ = c₁' ∧ L = slantStackSet c₀ c₁ c₂ w := by
  constructor
  · rintro ⟨-, -, -, -, hlow, -, -, -, -, hL⟩
    have hc : c₁ = c₁' := by
      by_contra hc
      exact StackBand.not_exists_endPoints_eq_of_ne w hc (hlow 1 fun t _ => by simp)
    subst hc
    exact ⟨rfl, hL.trans (StackBand.stackUp_image_slantSet_union c₀ c₁ c₂ w)⟩
  · rintro ⟨rfl, rfl⟩
    exact (isStacking_slantSet hw h0 h0' h1 h1' h2 h2').1

/-- **A tangle whose ends do not match is not stacked on itself.**  The slanted band between
two different heights is a relative framed link of the cylinder that runs along the chords over
its two ends to the depth `1 / 4`, but it is not stacked on itself, whatever the stack: its
lower framed point does not lie under its upper one. -/
theorem not_isStacking_slantSet_self {c₀ c₁ w : ℝ} (hw : 0 < w) (h0 : w < c₀)
    (h0' : c₀ + w < 1) (h1 : w < c₁) (h1' : c₁ + w < 1) (hc : c₀ ≠ c₁)
    (L : Set (EuclideanSpace ℝ (Fin 3))) :
    IsStraightLink (slantPoints c₀ c₁ w) (1 / 4) (slantSet c₀ c₁ w) ∧
      ¬ IsStacking (slantPoints c₀ c₁ w) (slantPoints c₀ c₁ w) (slantSet c₀ c₁ w)
        (slantSet c₀ c₁ w) L := by
  refine ⟨StackBand.isStraightLink_slantSet hw h0 h0' h1 h1', ?_⟩
  rintro ⟨-, -, -, -, hlow, -⟩
  exact StackBand.not_exists_endPoints_eq_of_ne w hc.symm (hlow 1 fun t _ => by simp)

/-- **Between equal heights the slanted band is the flat band**, with the same two framed
points, and so is the band through three equal heights: for `c₀ = c₁ = c₂` the stack of
`Skein.isStacking_slantSet` is the flat band stacked on itself, the stack of
`Skein.isStacking_bandSetAt`. -/
theorem isStacking_slantSet_self {c w : ℝ} (hw : 0 < w) (h0 : w < c) (h1 : c + w < 1) :
    slantPoints c c w = StackBand.points c w ∧ slantSet c c w = bandSetAt c w 0 ∧
      slantStackSet c c c w = bandSetAt c w 0 ∧
      IsStacking (slantPoints c c w) (slantPoints c c w) (slantSet c c w) (slantSet c c w)
        (bandSetAt c w 0) := by
  have e1 : slantSet c c w = bandSetAt c w 0 := by
    ext p
    simp
  have e2 : slantStackSet c c c w = bandSetAt c w 0 := by
    ext p
    simp
  refine ⟨rfl, e1, e2, ?_⟩
  rw [← e2]
  exact (isStacking_slantSet hw h0 h1 h0 h1 h0 h1).1

/-- The two framed points of a cup between the heights `c₁` and `c₂`: the intervals of
half-length `w` about these two heights, both on the top line `x = 0`, `y = 1`, the first run
through upwards and the second downwards.  There is none on the bottom line. -/
abbrev cupPoints (c₁ c₂ w : ℝ) : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]]

/-- The cup of half-width `w` between the heights `c₁` and `c₂` on the top line: the set of the
points `(q sin (π τ(q)), -q cos (π τ(q)), z)` with `-1 ≤ q ≤ 1` and
`|z - c₂ - (c₁ - c₂) τ(q)| ≤ w`, where the smooth step
`τ(q) = Real.smoothTransition (2 q / 3 + 1 / 2)` is `0` for `q ≤ -3 / 4` and `1` for
`q ≥ 3 / 4`.  Seen from above it is a loop of the unit disc which leaves the point `(0, 1)` along
the chord `x = 0`, turns once through the centre and comes back to `(0, 1)` along the chord; the
height goes from `c₂` to `c₁` on the way. -/
abbrev cupSet (c₁ c₂ w : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ q ∈ Icc (-1 : ℝ) 1,
    p 0 = q * Real.sin (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2)) ∧
    p 1 = -(q * Real.cos (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2))) ∧
    |p 2 - (c₂ + (c₁ - c₂) * Real.smoothTransition (2 * q / 3 + 1 / 2))| ≤ w}

/-- **Stacking tangles with different numbers of ends.**  A cup, a band both of whose ends lie
on the top line, is a tangle with two upper ends and no lower end, straight near its ends.  It
is stacked on every framed link `L₂` of the cylinder without framed points: the first tangle of
the stack has two framed points and the second none.  The stack of the cup on the empty tangle,
the upper half-size copy of the cup, is again a relative framed link of the cylinder with the
two framed points of the cup. -/
theorem isStacking_cupSet {c₁ c₂ w : ℝ} (hw : 0 < w) (h1 : w < c₁) (h1' : c₁ + w < 1)
    (h2 : w < c₂) (h2' : c₂ + w < 1) (hc : 2 * w < |c₁ - c₂|)
    {ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)} {L₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (h₂ : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ L₂) :
    IsStacking (cupPoints c₁ c₂ w) ξ (cupSet c₁ c₂ w) L₂
        (stackUp '' cupSet c₁ c₂ w ∪ stackDown '' L₂) ∧
      IsStacking (cupPoints c₁ c₂ w) ξ (cupSet c₁ c₂ w) ∅ (stackUp '' cupSet c₁ c₂ w) ∧
      IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder (cupPoints c₁ c₂ w)
        (stackUp '' cupSet c₁ c₂ w) := by
  have key : ∀ {L' : Set (EuclideanSpace ℝ (Fin 3))},
      IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ L' →
      IsStacking (cupPoints c₁ c₂ w) ξ (cupSet c₁ c₂ w) L'
        (stackUp '' cupSet c₁ c₂ w ∪ stackDown '' L') := by
    intro L' h'
    have hdown : ∀ q ∈ L', stackDown q 1 < 0 := fun q hq => by
      have h := sq_add_sq_lt_one_of_mem_interior_cylinder (h'.subset_interior_of_fin_zero hq)
      have h1 : q 1 < 1 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1 + 1)]
      simp only [stackDown, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
    refine ⟨fun i t _ => ?_, fun i => i.elim0,
      fun i j t ht t' ht' h => StackCup.endPoints_injective hw hc i j ht ht' h, fun i => i.elim0,
      fun i hi => ?_, fun j => j.elim0,
      ⟨1 / 4, by norm_num, StackCup.isStraightLink_cupSet hw h1 h1' h2 h2' hc⟩,
      ⟨1, one_pos, h'.isStraightLink_of_fin_zero 1⟩, ?_, rfl⟩
    · obtain ⟨e0, e1⟩ := StackCup.endPoints_apply c₁ c₂ w i t
      exact ⟨e0, by rw [e1, abs_one]⟩
    · have e1 := (StackCup.endPoints_apply c₁ c₂ w i 0).2
      rw [hi 0 ⟨by norm_num, by norm_num⟩] at e1
      norm_num at e1
    · rw [StackCup.stackUp_image_cupSet_inter c₁ c₂ w]
      symm
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨⟨q, hq, rfl⟩, hx⟩
      exact (hdown q hq).ne hx
  have hE := isRelLink_empty (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) cylinder ξ
  have h0 := key hE
  rw [image_empty, union_empty] at h0
  exact ⟨key h₂, h0, StackCup.isDirectedRelLink_stackUp_image_cupSet hw h1 h1' h2 h2' hc⟩

/-- **A cup beside a strand, stacked on the strand.**  The cup together with the flat band at a
height `c` more than `2 w` above its two ends is a tangle with three upper ends and one lower
end, so with four framed points; the flat band, the identity tangle on one strand, has one upper
and one lower end.  The first is stacked on the second: its one lower end lies over the upper
end of the strand.  The stack, the upper half-size copy of the cup beside the strand, is a
relative framed link of the cylinder with the four framed points of the first tangle. -/
theorem isStacking_cupSet_union_bandSetAt {c₁ c₂ c w : ℝ} (hw : 0 < w) (h1 : w < c₁)
    (h2 : w < c₂) (hc : 2 * w < |c₁ - c₂|) (hc1 : c₁ + 2 * w < c) (hc2 : c₂ + 2 * w < c)
    (h3 : c + w < 1) :
    IsStacking (Fin.append (cupPoints c₁ c₂ w) (StackBand.points c w)) (StackBand.points c w)
        (cupSet c₁ c₂ w ∪ bandSetAt c w 0) (bandSetAt c w 0)
        (stackUp '' cupSet c₁ c₂ w ∪ bandSetAt c w 0) ∧
      IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder
        (Fin.append (cupPoints c₁ c₂ w) (StackBand.points c w))
        (stackUp '' cupSet c₁ c₂ w ∪ bandSetAt c w 0) := by
  have h0 : w < c := by linarith
  refine ⟨⟨fun i t _ => StackCup.appendPoints_apply c₁ c₂ c w i t, fun i t _ => ?_,
    fun i j t ht t' ht' h => StackCup.appendPoints_injective hw hc hc1 hc2 i j ht ht' h,
    (StackBand.isFramedPoints_points hw h0 h3).2.2.1,
    fun i hi => StackCup.exists_points_eq_of_lower c₁ c₂ c w i hi,
    fun j hj => StackCup.exists_appendPoints_eq_of_upper c₁ c₂ c w j hj,
    ⟨1 / 4, by norm_num, StackCup.isStraightLink_cupSet_union_band hw h1 h2 hc hc1 hc2 h3⟩,
    ⟨1 / 4, by norm_num, isStraightLink_bandSetAt hw h0 h3⟩, ?_, ?_⟩,
    StackCup.isDirectedRelLink_stackUp_image_cupSet_union_band hw h1 h2 hc hc1 hc2 h3⟩
  · refine ⟨StackBand.points_apply_zero c w i t, ?_⟩
    rw [StackBand.points_apply_one]
    split_ifs <;> norm_num
  · rw [image_union, union_inter_distrib_right, StackCup.stackUp_image_cupSet_inter, empty_union]
    exact (StackBand.image_upper_band_inter c w 0).trans
      (StackBand.image_lower_band_inter c w 0).symm
  · rw [image_union, union_assoc]
    exact congrArg _ (StackBand.image_upper_union_image_lower c w).symm

/-- **A cup has no lower end.**  The cup and the flat band, the identity tangle on one strand,
are both tangles that are straight near their ends, but they are not stacked in either order.
The flat band is not stacked under the cup: its upper end would have to lie under a lower end of
the cup, and the cup has none.  Nor is the cup stacked under the flat band: the two upper ends of
the cup would both have to lie under the one lower end of the band. -/
theorem not_isStacking_cupSet_bandSetAt {c₁ c₂ c w : ℝ} (hw : 0 < w) (h1 : w < c₁)
    (h1' : c₁ + w < 1) (h2 : w < c₂) (h2' : c₂ + w < 1) (hc : 2 * w < |c₁ - c₂|) (h0 : w < c)
    (h0' : c + w < 1) (L : Set (EuclideanSpace ℝ (Fin 3))) :
    IsStraightLink (cupPoints c₁ c₂ w) (1 / 4) (cupSet c₁ c₂ w) ∧
      IsStraightLink (StackBand.points c w) (1 / 4) (bandSetAt c w 0) ∧
      ¬ IsStacking (cupPoints c₁ c₂ w) (StackBand.points c w) (cupSet c₁ c₂ w)
        (bandSetAt c w 0) L ∧
      ¬ IsStacking (StackBand.points c w) (cupPoints c₁ c₂ w) (bandSetAt c w 0)
        (cupSet c₁ c₂ w) L := by
  have h0mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨StackCup.isStraightLink_cupSet hw h1 h1' h2 h2' hc, isStraightLink_bandSetAt hw h0 h0',
    ?_, ?_⟩
  · rintro ⟨-, -, -, -, -, hup, -⟩
    obtain ⟨i, hi⟩ := hup 0 fun t _ => by simp [StackBand.points]
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) (hi 0 h0mem)
    rw [(StackCup.endPoints_apply c₁ c₂ w i 0).2] at e1
    norm_num at e1
  · rintro ⟨-, -, -, hinj, -, hup, -⟩
    have key : ∀ j : Fin 2, cupPoints c₁ c₂ w j 0 2 = c := by
      intro j
      obtain ⟨i, hi⟩ := hup j fun t _ => (StackCup.endPoints_apply c₁ c₂ w j t).2
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) (hi 0 h0mem)
      have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hi 0 h0mem)
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [StackBand.points] at e1
        norm_num at e1
      · simpa [StackBand.points] using e2.symm
    have e : cupPoints c₁ c₂ w 0 0 = cupPoints c₁ c₂ w 1 0 := by
      have k0 := key 0
      have k1 := key 1
      simp at k0 k1
      ext l
      fin_cases l <;> simp [k0, k1]
    exact absurd (hinj 0 1 0 h0mem 0 h0mem e).1 (by decide)

/-- A framed point of the cylinder strictly between the two lids lies on the lateral surface. -/
theorem IsFramedPoints.sq_add_sq_eq_one {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ) {i : Fin k} {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (h0 : 0 < ξ i t 2) (h1 : ξ i t 2 < 1) :
    ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1 := by
  obtain ⟨-, hside | hz | hz⟩ := (StackBand.mem_regionBoundary_cyl_iff _).1 (hξ.2.2.2 i t ht)
  · exact hside
  · exact absurd hz h0.ne'
  · exact absurd hz h1.ne

/-- **The stack of two tangles with the same framed points is a tangle with these framed
points.**  No symmetry of the framed points has to be assumed.  In a stack the lower framed
points of the first tangle are the upper framed points of the second, moved down and run through
backwards; so when both tangles have the framed points `ξ`, the mirror in the plane `y = 0`
carries each of them, run through backwards, to one of them, and the stack is a relative framed
link of the cylinder with the framed points `ξ`, straight near its ends: the tangles with `n`
upper and `n` lower ends are closed under stacking, as the `(n, n)`-tangles of the source. -/
theorem IsStacking.isDirectedRelLink_stack {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    {L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))} (h : IsStacking ξ ξ L₁ L₂ L) :
    (∀ i, ∃ i', ∀ t ∈ Icc (-1 : ℝ) 1, ξ i' t = !₂[0, -ξ i (-t) 1, ξ i (-t) 2]) ∧
      IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ L ∧
      ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L := by
  have hξ := h.isFramedPoints.1
  have hlines := h.mem_lines.1
  have hline : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 = 0 ∧ 0 < ξ i t 2 ∧ ξ i t 2 < 1 :=
    fun i t ht => ⟨(hlines i t ht).1, (hlines i t ht).2.2⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hmirror : ∀ i, ∃ i', ∀ t ∈ Icc (-1 : ℝ) 1,
      ξ i' t = !₂[0, -ξ i (-t) 1, ξ i (-t) 2] := fun i => by
    -- a framed point lies on one of the two lines
    have hc : ContinuousOn (fun t => ξ i t 1) (Icc (-1 : ℝ) 1) :=
      (RelKauffmanCylinder.contDiff_coord 1).continuous.comp_continuousOn (hξ.1 i).continuousOn
    have hconst : ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 1 = ξ i 0 1 := fun t ht =>
      isPreconnected_Icc.constant_of_mapsTo (T := ({1, -1} : Set ℝ))
        (Set.toFinite _).isDiscrete hc (fun s hs => by
          rcases (hlines i s hs).2.1 with h | h
          · exact Or.inl h
          · exact Or.inr h) ht h0
    rcases (hlines i 0 h0).2.1 with h1 | h1
    · obtain ⟨i', hi'⟩ := h.2.2.2.2.2.1 i fun t ht => (hconst t ht).trans h1
      refine ⟨i', fun t ht => ?_⟩
      rw [hi' t ht, (hconst (-t) (hneg t ht)).trans h1]
    · obtain ⟨i', hi'⟩ := h.2.2.2.2.1 i fun t ht => (hconst t ht).trans h1
      refine ⟨i', fun t ht => ?_⟩
      rw [hi' t ht, (hconst (-t) (hneg t ht)).trans h1, neg_neg]
  have hpts := RelKauffmanCylinder.isStackPts_of_mirror hξ
    (fun i t ht => hξ.sq_add_sq_eq_one ht (hline i t ht).2.1 (hline i t ht).2.2) hline hmirror
  obtain ⟨-, -, -, -, -, -, ⟨d₁, hd₁, s₁⟩, ⟨d₂, hd₂, s₂⟩, -, rfl⟩ := h
  obtain ⟨d, hd, s⟩ := RelKauffmanCylinder.isStraightLink_stackSet hpts s₁ s₂ hd₁ hd₂
  exact ⟨hmirror, s.isDirectedRelLink hd, d, hd, s⟩

/-- **Tangles that are straight near their ends can be stacked.**  For framed points on the top
and on the bottom line that the mirror in the plane `y = 0` preserves, any two tangles that are
straight near their ends have a stack. -/
theorem exists_isStacking {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ)
    (hline : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 = 0 ∧ 0 < ξ i t 2 ∧ ξ i t 2 < 1)
    (hmirror : ∀ i, ∃ i', ∀ t ∈ Icc (-1 : ℝ) 1, ξ i' t = !₂[0, -ξ i (-t) 1, ξ i (-t) 2])
    {L₁ L₂ : Set (EuclideanSpace ℝ (Fin 3))} (h₁ : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L₁)
    (h₂ : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L₂) :
    ∃ L, IsStacking ξ ξ L₁ L₂ L := by
  have hpts := RelKauffmanCylinder.isStackPts_of_mirror hξ
    (fun i t ht => hξ.sq_add_sq_eq_one ht (hline i t ht).2.1 (hline i t ht).2.2) hline hmirror
  obtain ⟨d₁, hd₁, s₁⟩ := h₁
  obtain ⟨d₂, hd₂, s₂⟩ := h₂
  exact ⟨_, RelKauffmanCylinder.isStacking_of_isStraightLink hpts hd₁ hd₂ s₁ s₂⟩

/-- **Every tangle is isotopic to one that can be stacked.**  For framed points on the top and on
the bottom line that the mirror in the plane `y = 0` preserves, every relative framed link of the
cylinder whose bands respect the directions of the framed points is isotopic to one that is straight
near its ends: asking the tangles of a stack to be straight near their ends loses no isotopy
class. -/
theorem DirectedRelLink.exists_relIsotopic_isStraightLink {k : ℕ}
    {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ)
    (hline : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 = 0 ∧ 0 < ξ i t 2 ∧ ξ i t 2 < 1)
    (hmirror : ∀ i, ∃ i', ∀ t ∈ Icc (-1 : ℝ) 1, ξ i' t = !₂[0, -ξ i (-t) 1, ξ i (-t) 2])
    (L : DirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ) :
    ∃ L' : DirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ,
      (∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L'.1) ∧
      RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ ⟨L.1, L.2.1⟩ ⟨L'.1, L'.2.1⟩ := by
  obtain ⟨d, L', hd, hs, hiso⟩ := (RelKauffmanCylinder.isStackPts_of_mirror hξ
    (fun i t ht => hξ.sq_add_sq_eq_one ht (hline i t ht).2.1 (hline i t ht).2.2) hline
    hmirror).exists_isStraightLink L.2.2
  exact ⟨⟨L', hs.isDirectedRelLink hd⟩, ⟨d, hd, hs⟩, ((RelKauffmanCylinder.isMadeTransverse
    (Manifold.Orientation.euclidean 3) hξ).isotopic_iff L _).2 (Relation.EqvGen.rel _ _ hiso)⟩

/-- **Every two tangles can be stacked after an isotopy.**  For framed points on the top and on
the bottom line that the mirror in the plane `y = 0` preserves, every two relative framed links
of the cylinder whose bands respect the directions of the framed points are isotopic to two that
have a stack: asking the tangles of a stack to be straight near their ends loses no isotopy
class. -/
theorem exists_relIsotopic_isStacking {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ)
    (hline : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 = 0 ∧ 0 < ξ i t 2 ∧ ξ i t 2 < 1)
    (hmirror : ∀ i, ∃ i', ∀ t ∈ Icc (-1 : ℝ) 1, ξ i' t = !₂[0, -ξ i (-t) 1, ξ i (-t) 2])
    (L₁ L₂ : DirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ) :
    ∃ L₁' L₂' K : DirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ,
      RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ ⟨L₁.1, L₁.2.1⟩ ⟨L₁'.1, L₁'.2.1⟩ ∧
      RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ ⟨L₂.1, L₂.2.1⟩ ⟨L₂'.1, L₂'.2.1⟩ ∧
      IsStacking ξ ξ L₁'.1 L₂'.1 K.1 := by
  obtain ⟨L₁', s₁, i₁⟩ := L₁.exists_relIsotopic_isStraightLink hξ hline hmirror
  obtain ⟨L₂', s₂, i₂⟩ := L₂.exists_relIsotopic_isStraightLink hξ hline hmirror
  obtain ⟨K, hK⟩ := exists_isStacking hξ hline hmirror s₁ s₂
  exact ⟨L₁', L₂', ⟨K, hK.isDirectedRelLink_stack.2.1⟩, i₁, i₂, hK⟩

/-- The framed points of a stack of two tangles with the same framed points lie on the two lines,
and the mirror in the plane `y = 0` preserves them. -/
theorem IsStacking.isStackPts {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    {L₁ L₂ K : Set (EuclideanSpace ℝ (Fin 3))} (h : IsStacking ξ ξ L₁ L₂ K) :
    RelKauffmanCylinder.IsStackPts ξ := by
  have hξ := h.isFramedPoints.1
  have hline : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 = 0 ∧ 0 < ξ i t 2 ∧ ξ i t 2 < 1 :=
    fun i t ht => ⟨(h.mem_lines.1 i t ht).1, (h.mem_lines.1 i t ht).2.2⟩
  exact RelKauffmanCylinder.isStackPts_of_mirror hξ
    (fun i t ht => hξ.sq_add_sq_eq_one ht (hline i t ht).2.1 (hline i t ht).2.2) hline
    h.isDirectedRelLink_stack.1

/-- **Stacking is associative up to isotopy.**  The two ways of stacking three tangles with the
same framed points give isotopic tangles. -/
theorem IsStacking.relIsotopic_assoc {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    {L₁ L₂ L₃ L₁₂ L₂₃ K K' : Set (EuclideanSpace ℝ (Fin 3))}
    (h₁₂ : IsStacking ξ ξ L₁ L₂ L₁₂) (hK : IsStacking ξ ξ L₁₂ L₃ K)
    (h₂₃ : IsStacking ξ ξ L₂ L₃ L₂₃) (hK' : IsStacking ξ ξ L₁ L₂₃ K')
    (rK : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ K)
    (rK' : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ K') :
    RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ ⟨K, rK⟩ ⟨K', rK'⟩ := by
  have hpts := h₁₂.isStackPts
  have sK := hK.isDirectedRelLink_stack.2.2
  have sK' := hK'.isDirectedRelLink_stack.2.2
  refine (hpts.relIsotopic_iff sK sK' rK rK' sK.choose_spec.2.isRelLink
    sK'.choose_spec.2.isRelLink).2 ?_
  obtain ⟨-, -, -, -, -, -, s₁, s₂, -, rfl⟩ := h₁₂
  obtain ⟨-, -, -, -, -, -, -, s₃, -, rfl⟩ := hK
  obtain ⟨-, -, -, -, -, -, -, -, -, rfl⟩ := h₂₃
  obtain ⟨-, -, -, -, -, -, -, -, -, rfl⟩ := hK'
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
    (RelKauffmanCylinder.relBandIsotopic_stackSet_assoc hpts s₁ s₂ s₃
      sK'.choose_spec.2.isRelLink sK.choose_spec.2.isRelLink))

/-- **Stacking respects isotopy.**  Stacks of isotopic tangles with the same framed points are
isotopic: if `L₁` is isotopic to `L₁'` and `L₂` to `L₂'`, then every stack of `L₁` on `L₂` is
isotopic to every stack of `L₁'` on `L₂'`.  So stacking is an operation on the isotopy classes
of tangles, the tangles of the source. -/
theorem IsStacking.relIsotopic_congr {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    {L₁ L₂ L₁' L₂' K K' : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsStacking ξ ξ L₁ L₂ K) (h' : IsStacking ξ ξ L₁' L₂' K')
    (r₁ : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ L₁)
    (r₂ : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ L₂)
    (r₁' : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ L₁')
    (r₂' : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ L₂')
    (rK : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ K)
    (rK' : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ K')
    (i₁ : RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ ⟨L₁, r₁⟩ ⟨L₁', r₁'⟩)
    (i₂ : RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ ⟨L₂, r₂⟩ ⟨L₂', r₂'⟩) :
    RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ ⟨K, rK⟩ ⟨K', rK'⟩ := by
  have hpts := h.isStackPts
  obtain ⟨-, -, -, -, -, -, s₁, s₂, -, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, s₁', s₂', -, rfl⟩ := h'
  exact hpts.relIsotopic_stackSet s₁ s₂ s₁' s₂' r₁ r₂ r₁' r₂' i₁ i₂ rK rK'

/-- **The identity tangle.**  For framed points on the top and on the bottom line that the mirror
in the plane `y = 0` preserves, the chords over the framed points, one straight band from each
framed point on the top to the framed point under it, form a tangle which stacked on itself is
itself. -/
theorem isStacking_chords {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ)
    (hline : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 = 0 ∧ 0 < ξ i t 2 ∧ ξ i t 2 < 1)
    (hmirror : ∀ i, ∃ i', ∀ t ∈ Icc (-1 : ℝ) 1, ξ i' t = !₂[0, -ξ i (-t) 1, ξ i (-t) 2]) :
    IsStacking ξ ξ {p | ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 2, p = chordPoint s (ξ i t)}
      {p | ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 2, p = chordPoint s (ξ i t)}
      {p | ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 2, p = chordPoint s (ξ i t)} := by
  have hpts := RelKauffmanCylinder.isStackPts_of_mirror hξ
    (fun i t ht => hξ.sq_add_sq_eq_one ht (hline i t ht).2.1 (hline i t ht).2.2) hline hmirror
  have hs := RelKauffmanCylinder.isStraightLink_straightSet hpts
  have h := RelKauffmanCylinder.isStacking_of_isStraightLink hpts (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 4) hs hs
  have he := RelKauffmanCylinder.stackSet_straightSet hpts
  rw [RelKauffmanCylinder.stackSet] at he
  rw [he] at h
  exact h

/-- **The identity tangle is a unit up to isotopy.**  A tangle stacked on the identity tangle,
the chords over its framed points, and the identity tangle stacked on a tangle, are isotopic to
the tangle. -/
theorem IsStacking.relIsotopic_chords {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    {L K : Set (EuclideanSpace ℝ (Fin 3))}
    (rL : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ L)
    (rK : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ K) :
    (IsStacking ξ ξ L
        {p | ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 2, p = chordPoint s (ξ i t)} K →
      RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ ⟨K, rK⟩ ⟨L, rL⟩) ∧
    (IsStacking ξ ξ
        {p | ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 2, p = chordPoint s (ξ i t)} L K →
      RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ ⟨K, rK⟩ ⟨L, rL⟩) := by
  constructor
  · intro h
    have hpts := h.isStackPts
    have sK := h.isDirectedRelLink_stack.2.2
    obtain ⟨-, -, -, -, -, -, s, -, -, rfl⟩ := h
    exact (hpts.relIsotopic_iff sK s rK rL sK.choose_spec.2.isRelLink s.choose_spec.2.isRelLink).2
      (Relation.EqvGen.rel _ _
        (RelKauffmanCylinder.relBandIsotopic_stackSet_straightSet_right hpts s
          sK.choose_spec.2.isRelLink))
  · intro h
    have hpts := h.isStackPts
    have sK := h.isDirectedRelLink_stack.2.2
    obtain ⟨-, -, -, -, -, -, -, s, -, rfl⟩ := h
    exact (hpts.relIsotopic_iff sK s rK rL sK.choose_spec.2.isRelLink s.choose_spec.2.isRelLink).2
      (Relation.EqvGen.rel _ _ (RelKauffmanCylinder.relBandIsotopic_stackSet_straightSet_left hpts s
        sK.choose_spec.2.isRelLink))

/-- **Framed points for every number of strands.**  For every `n` there are `2 n` framed points
of the cylinder, `n` on the top line and `n` on the bottom line, strictly between the lids, which
the mirror in the plane `y = 0` preserves: the tests above speak of tangles with any number of
strands. -/
theorem exists_isFramedPoints_mirror (n : ℕ) :
    ∃ ξ : Fin (2 * n) → ℝ → EuclideanSpace ℝ (Fin 3),
      IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ ∧
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 = 0 ∧ 0 < ξ i t 2 ∧ ξ i t 2 < 1) ∧
      ∀ i, ∃ i', ∀ t ∈ Icc (-1 : ℝ) 1, ξ i' t = !₂[0, -ξ i (-t) 1, ξ i (-t) 2] := by
  have h := RelKauffmanCylinder.isStackPts_stdStackPts n
  refine ⟨_, h.framed, fun i t ht => ⟨h.line i t ht, h.lid i t ht⟩, fun i => ?_⟩
  obtain ⟨i', hi'⟩ := h.mirror i
  refine ⟨i', fun t ht => ?_⟩
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [hi' t ht]
  ext j
  fin_cases j
  · simp [chordPoint, h.line i (-t) ht']
  · simp [chordPoint]
    ring
  · simp [chordPoint]

/-- **The identity tangle on any number of strands.**  For every `n` there are `2 n` framed
points of the cylinder and a relative framed link with these framed points, the chords over
them, which respects their directions and which stacked on itself is itself. -/
theorem exists_isStacking_chords (n : ℕ) :
    ∃ (ξ : Fin (2 * n) → ℝ → EuclideanSpace ℝ (Fin 3)) (L : Set (EuclideanSpace ℝ (Fin 3))),
      IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ ∧
      IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ L ∧
      L = {p | ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 2, p = chordPoint s (ξ i t)} ∧
      IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ L ∧ IsStacking ξ ξ L L L := by
  obtain ⟨ξ, hξ, hline, hmirror⟩ := exists_isFramedPoints_mirror n
  have h := isStacking_chords hξ hline hmirror
  exact ⟨ξ, _, hξ, h.isDirectedRelLink.1.isRelLink, rfl, h.isDirectedRelLink.1, h⟩

/-- **A tangle with an upper end cannot be put under a tangle without ends.**  The empty tangle,
without framed points, and the flat band are not the two tangles of a stack, in either order: the
copy of the band meets the middle plane and the copy of the empty tangle does not.  The ends on
the middle plane have to be equal; that those of one tangle are among those of the other is not
enough. -/
theorem not_isStacking_empty_bandSetAt {c w : ℝ} (hw : 0 < w)
    (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) (L : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsStacking ξ (StackBand.points c w) ∅ (bandSetAt c w 0) L ∧
      ¬ IsStacking (StackBand.points c w) ξ (bandSetAt c w 0) ∅ L := by
  have hmem : (!₂[0, 0, c] : EuclideanSpace ℝ (Fin 3)) ∈
      {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ p 1 = 0 ∧ |p 2 - c| ≤ w} :=
    ⟨by simp, by simp, by simp [hw.le]⟩
  constructor
  · rintro ⟨-, -, -, -, -, -, -, -, htr, -⟩
    have h := (StackBand.image_lower_band_inter c w 0).symm.trans htr.symm
    rw [image_empty, empty_inter] at h
    rw [h] at hmem
    exact hmem
  · rintro ⟨-, -, -, -, -, -, -, -, htr, -⟩
    have h := (StackBand.image_upper_band_inter c w 0).symm.trans htr
    rw [image_empty, empty_inter] at h
    rw [h] at hmem
    exact hmem

/-- The flagpole at the depth `c₀`: the line `x = 0`, `z = c₀` of `ℝ³`.  It meets the cylinder in
the chord from the point at the depth `c₀` of the bottom line `x = 0`, `y = -1` to the point above
it on the top line `x = 0`, `y = 1`.  The affine tangles of the source, the tangles in `A² × I`
for an annulus `A²`, are taken here to be the tangles of the cylinder that do not meet it. -/
abbrev flagpole (c₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 = 0 ∧ p 2 = c₀}

/-- The flagpole is closed. -/
theorem isClosed_flagpole (c₀ : ℝ) : IsClosed (flagpole c₀) :=
  (isClosed_eq (SlabBand.continuous_apply 0) continuous_const).inter
    (isClosed_eq (SlabBand.continuous_apply 2) continuous_const)

/-- Each of the two copies of half the size carries the flagpole into itself, and no other point
to a point of the flagpole. -/
theorem stackUp_mem_flagpole_iff {c₀ : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    (stackUp p ∈ flagpole c₀ ↔ p ∈ flagpole c₀) ∧
      (stackDown p ∈ flagpole c₀ ↔ p ∈ flagpole c₀) := by
  simp only [flagpole, stackUp, stackDown, mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨⟨fun h => ⟨by linarith [h.1], h.2⟩, fun h => ⟨by rw [h.1]; norm_num, h.2⟩⟩,
    ⟨fun h => ⟨by linarith [h.1], h.2⟩, fun h => ⟨by rw [h.1]; norm_num, h.2⟩⟩⟩

/-- **Affine tangles: a stack misses the flagpole exactly when both tangles do.**  The source's
second case is that of an annulus `A²`; the tangles in `A² × I` are the tangles of the cylinder
that do not meet the flagpole `x = 0`, `z = c₀`.  Both copies of half the size carry the flagpole
into itself, so the stack of two tangles meets it if and only if one of the two does. -/
theorem IsStacking.disjoint_flagpole_iff {k₁ k₂ : ℕ} {ξ₁ : Fin k₁ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {ξ₂ : Fin k₂ → ℝ → EuclideanSpace ℝ (Fin 3)} {L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsStacking ξ₁ ξ₂ L₁ L₂ L) (c₀ : ℝ) :
    Disjoint L (flagpole c₀) ↔ Disjoint L₁ (flagpole c₀) ∧ Disjoint L₂ (flagpole c₀) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, rfl⟩ := h
  simp only [Set.disjoint_left]
  constructor
  · intro hL
    exact ⟨fun p hp hax => hL (Or.inl ⟨p, hp, rfl⟩) (stackUp_mem_flagpole_iff.1.2 hax),
      fun p hp hax => hL (Or.inr ⟨p, hp, rfl⟩) (stackUp_mem_flagpole_iff.2.2 hax)⟩
  · rintro ⟨h₁, h₂⟩ x (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) hax
    · exact h₁ hp (stackUp_mem_flagpole_iff.1.1 hax)
    · exact h₂ hp (stackUp_mem_flagpole_iff.2.1 hax)

/-- **The stack of two affine tangles is an affine tangle.**  If the two tangles of a stack,
both with the framed points `ξ`, do not meet the flagpole `x = 0`, `z = c₀`, then the two tangles
and their stack are relative framed links of the cylinder without the flagpole, with the framed
points `ξ`: stacking is an operation on the affine tangles. -/
theorem IsStacking.isDirectedRelLink_diff_flagpole {k : ℕ}
    {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)} {L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsStacking ξ ξ L₁ L₂ L) {c₀ : ℝ}
    (h₁ : Disjoint L₁ (flagpole c₀)) (h₂ : Disjoint L₂ (flagpole c₀)) :
    IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (cylinder \ flagpole c₀) ξ L₁ ∧
      IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (cylinder \ flagpole c₀) ξ L₂ ∧
      IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (cylinder \ flagpole c₀) ξ L :=
  ⟨h.isDirectedRelLink.1.diff (isClosed_flagpole c₀) h₁,
    h.isDirectedRelLink.2.diff (isClosed_flagpole c₀) h₂,
    h.isDirectedRelLink_stack.2.1.diff (isClosed_flagpole c₀)
      ((h.disjoint_flagpole_iff c₀).2 ⟨h₁, h₂⟩)⟩

/-- **The affine identity tangle, and a band through the flagpole.**  The flat band over the
interval of half-width `w` about the height `c` of the top line, which stacked on itself is
itself, is a relative framed link of the cylinder without the flagpole `x = 0`, `z = c₀` exactly
when the flagpole does not pass through it, that is when `w < |c - c₀|`.  A flagpole to the left
of the band or to its right makes it the identity of the affine tangles on one strand; a band
through the flagpole is a tangle of the cylinder that is not an affine tangle. -/
theorem isStacking_bandSetAt_diff_flagpole {c w : ℝ} (hw : 0 < w) (h0 : w < c) (h1 : c + w < 1)
    (c₀ : ℝ) :
    IsStacking (StackBand.points c w) (StackBand.points c w) (bandSetAt c w 0) (bandSetAt c w 0)
        (bandSetAt c w 0) ∧
      (IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (cylinder \ flagpole c₀)
        (StackBand.points c w) (bandSetAt c w 0) ↔ w < |c - c₀|) := by
  have hs := isStacking_bandSetAt hw h0 h1
  refine ⟨hs.1, fun h => ?_, fun h => hs.2.diff (isClosed_flagpole c₀) ?_⟩
  · by_contra hle
    rw [not_lt] at hle
    have hmem : (!₂[0, 0, c₀] : EuclideanSpace ℝ (Fin 3)) ∈ bandSetAt c w 0 :=
      ⟨by simp, by simp, by simpa [abs_sub_comm] using hle⟩
    exact (h.1.subset hmem).2 ⟨by simp, by simp⟩
  · refine Set.disjoint_left.2 ?_
    rintro p ⟨-, -, hp⟩ ⟨-, h2⟩
    rw [h2, zero_mul, sub_zero, abs_sub_comm] at hp
    exact absurd hp (not_le.2 h)

/-- The closed band around the flagpole at the depth `1 / 2`: the flat annulus of the plane
`y = 0` between the circles of radii `1 / 8` and `1 / 4` about the point `(0, 0, 1 / 2)` of the
flagpole. -/
abbrev flagpoleBand : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 0 ∧ 1 / 64 ≤ p 0 ^ 2 + (p 2 - 1 / 2) ^ 2 ∧ p 0 ^ 2 + (p 2 - 1 / 2) ^ 2 ≤ 1 / 16}

/-- **An affine tangle that goes around the flagpole.**  The closed band around the flagpole at
the depth `1 / 2` contains the circle of radius `3 / 16` about the point `(0, 0, 1 / 2)` of the
flagpole in the plane `y = 0`, which goes once around the flagpole.  Without framed points it
is a relative framed link of the cylinder without the flagpole.  It can be stacked on the empty
tangle and on itself, and its stack on itself, two closed bands around the flagpole one above the
other, is again a relative framed link of the cylinder without the flagpole. -/
theorem isStacking_flagpoleBand (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    (∀ θ : ℝ, (!₂[3 / 16 * Real.cos θ, 0, 1 / 2 + 3 / 16 * Real.sin θ] :
        EuclideanSpace ℝ (Fin 3)) ∈ flagpoleBand) ∧
      IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (cylinder \ flagpole (1 / 2)) ξ
        flagpoleBand ∧
      IsStacking ξ ξ flagpoleBand ∅ (stackUp '' flagpoleBand) ∧
      IsStacking ξ ξ flagpoleBand flagpoleBand
        (stackUp '' flagpoleBand ∪ stackDown '' flagpoleBand) ∧
      IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (cylinder \ flagpole (1 / 2)) ξ
        (stackUp '' flagpoleBand ∪ stackDown '' flagpoleBand) := by
  obtain ⟨K, hK⟩ := exists_framedLink_eq_annulus
  have hsub : flagpoleBand ⊆ interior cylinder := fun p hp => by
    obtain ⟨h1, -, h3⟩ := hp
    have h4 : (p 2 - 1 / 2) ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg (p 0)]
    have h5 : |p 2 - 1 / 2| ≤ 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num] at h4
      exact abs_le_of_sq_le_sq' h4 (by norm_num) |> abs_le.2
    rw [abs_le] at h5
    exact mem_interior_cylinder (by rw [h1]; nlinarith [sq_nonneg (p 2 - 1 / 2)])
      (by linarith [h5.1]) (by linarith [h5.2])
  have hd : Disjoint flagpoleBand (flagpole (1 / 2)) := by
    refine Set.disjoint_left.2 ?_
    rintro p ⟨-, h2, -⟩ ⟨h0, h2'⟩
    rw [h0, h2'] at h2
    norm_num at h2
  have hC : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ flagpoleBand :=
    isRelLink_fin_zero_iff_subset_interior.2 ⟨K, hK, hsub⟩
  have hE := isRelLink_empty (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) cylinder ξ
  have h1 := (isStacking_of_fin_zero hC hE).1
  rw [image_empty, union_empty] at h1
  have h2 := (isStacking_of_fin_zero hC hC).1
  refine ⟨fun θ => ⟨by simp, ?_, ?_⟩, (h2.isDirectedRelLink_diff_flagpole hd hd).1, h1, h2,
    (h2.isDirectedRelLink_diff_flagpole hd hd).2.2⟩
  · have h := Real.cos_sq_add_sin_sq θ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    nlinarith
  · have h := Real.cos_sq_add_sin_sq θ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    nlinarith

/-- **The closed band around the flagpole on top, and at the bottom.**  The closed band around
the flagpole stacked on the empty tangle is exactly its copy of half the width at the height
`y = 1 / 2`: the flat ring of the plane `y = 1 / 2` bounded by the ellipses
`(2 x)² + (z - 1 / 2)² = 1 / 64` and `(2 x)² + (z - 1 / 2)² = 1 / 16`.  The empty tangle stacked
on the band is exactly the same ring at the height `y = -1 / 2`. -/
theorem isStacking_flagpoleBand_iff (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3))
    (K : Set (EuclideanSpace ℝ (Fin 3))) :
    (IsStacking ξ ξ flagpoleBand ∅ K ↔
        K = {p | p 1 = 1 / 2 ∧ 1 / 64 ≤ (2 * p 0) ^ 2 + (p 2 - 1 / 2) ^ 2 ∧
          (2 * p 0) ^ 2 + (p 2 - 1 / 2) ^ 2 ≤ 1 / 16}) ∧
      (IsStacking ξ ξ ∅ flagpoleBand K ↔
        K = {p | p 1 = -1 / 2 ∧ 1 / 64 ≤ (2 * p 0) ^ 2 + (p 2 - 1 / 2) ^ 2 ∧
          (2 * p 0) ^ 2 + (p 2 - 1 / 2) ^ 2 ≤ 1 / 16}) := by
  have hup : stackUp '' flagpoleBand =
      {p | p 1 = 1 / 2 ∧ 1 / 64 ≤ (2 * p 0) ^ 2 + (p 2 - 1 / 2) ^ 2 ∧
        (2 * p 0) ^ 2 + (p 2 - 1 / 2) ^ 2 ≤ 1 / 16} := by
    ext p
    constructor
    · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
      simp only [stackUp, mem_ofPred_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      refine ⟨by rw [h1]; norm_num, ?_, ?_⟩
      · rw [mul_div_cancel₀ _ two_ne_zero]; exact h2
      · rw [mul_div_cancel₀ _ two_ne_zero]; exact h3
    · rintro ⟨h1, h2, h3⟩
      refine ⟨!₂[2 * p 0, 0, p 2], ⟨by simp, by simpa using h2, by simpa using h3⟩, ?_⟩
      ext i
      fin_cases i <;> simp [stackUp, h1]
  have hdown : stackDown '' flagpoleBand =
      {p | p 1 = -1 / 2 ∧ 1 / 64 ≤ (2 * p 0) ^ 2 + (p 2 - 1 / 2) ^ 2 ∧
        (2 * p 0) ^ 2 + (p 2 - 1 / 2) ^ 2 ≤ 1 / 16} := by
    ext p
    constructor
    · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
      simp only [stackDown, mem_ofPred_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      refine ⟨by rw [h1]; norm_num, ?_, ?_⟩
      · rw [mul_div_cancel₀ _ two_ne_zero]; exact h2
      · rw [mul_div_cancel₀ _ two_ne_zero]; exact h3
    · rintro ⟨h1, h2, h3⟩
      refine ⟨!₂[2 * p 0, 0, p 2], ⟨by simp, by simpa using h2, by simpa using h3⟩, ?_⟩
      ext i
      fin_cases i <;> simp [stackDown, h1]
  have hC := (isStacking_flagpoleBand ξ).2.2.1.isDirectedRelLink.1.1
  have hE := isRelLink_empty (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) cylinder ξ
  have h1 := (isStacking_of_fin_zero hC hE).1
  have h2 := (isStacking_of_fin_zero hE hC).1
  rw [image_empty, union_empty, hup] at h1
  rw [image_empty, empty_union, hdown] at h2
  refine ⟨⟨fun h => ?_, fun h => h ▸ h1⟩, fun h => ?_, fun h => h ▸ h2⟩
  · rw [h.2.2.2.2.2.2.2.2.2, image_empty, union_empty, hup]
  · rw [h.2.2.2.2.2.2.2.2.2, image_empty, empty_union, hdown]

end Stacking

section Directions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} {N : Set W}

section Redirect

variable {k : ℕ} {ξ : Fin k → ℝ → W} {δ : Fin k → ℝ}

/-- The directions of the framed points do not matter for Kauffman quadruples. -/
theorem isRelKauffmanQuadruple_redirect_iff (hδ : ∀ i, |δ i| = 1) {Lp Lm L0 Li : Set W} :
    IsRelKauffmanQuadruple o N (fun i t => ξ i (δ i * t)) Lp Lm L0 Li ↔
      IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li := by
  simp only [IsRelKauffmanQuadruple, isRelLink_redirect_iff hδ, isRelBandSystem_redirect_iff hδ]

/-- The directions of the framed points do not matter for twists of the framing. -/
theorem isRelFramingTwist_redirect_iff (hδ : ∀ i, |δ i| = 1) {L L' : Set W} :
    IsRelFramingTwist o N (fun i t => ξ i (δ i * t)) L L' ↔ IsRelFramingTwist o N ξ L L' := by
  simp only [IsRelFramingTwist, isRelLink_redirect_iff hδ, isRelBandSystem_redirect_iff hδ]

/-- The directions of the framed points do not matter for unions with a trivial framed knot. -/
theorem isRelTrivialUnion_redirect_iff (hδ : ∀ i, |δ i| = 1) {L L' : Set W} :
    IsRelTrivialUnion o N (fun i t => ξ i (δ i * t)) L L' ↔ IsRelTrivialUnion o N ξ L L' := by
  simp only [IsRelTrivialUnion, isRelLink_redirect_iff hδ]

/-- The directions of the framed points do not matter for isotopies of relative framed links. -/
theorem RelIsotopic.redirect (hδ : ∀ i, |δ i| = 1)
    {L L' : RelLink I N fun i t => ξ i (δ i * t)} (h : RelIsotopic I N _ L L') :
    RelIsotopic I N ξ ⟨L.1, (isRelLink_redirect_iff hδ).1 L.2⟩
      ⟨L'.1, (isRelLink_redirect_iff hδ).1 L'.2⟩ :=
  RelLinkClass.mk_eq_mk_iff.1 (h.eq_of_forall_relBandIsotopic
    (fun K => (Quot.mk _ ⟨K.1, (isRelLink_redirect_iff hδ).1 K.2⟩ : RelLinkClass I N ξ))
    fun _ _ h => Quot.sound (.rel _ _ ((relBandIsotopic_redirect_iff hδ).1 h)))

end Redirect

section Parity

variable {ξ : Fin 2 → ℝ → W}

/-- On two framed points the four links of a Kauffman quadruple have the same parity of half twists:
all of them respect the directions of the framed points or none does. -/
theorem IsRelKauffmanQuadruple.isDirectedRelLink_iff (hξ : IsFramedPoints I N ξ)
    {Lp Lm L0 Li : Set W} (h : IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li) :
    (IsDirectedRelLink I N ξ Lm ↔ IsDirectedRelLink I N ξ Lp) ∧
      (IsDirectedRelLink I N ξ L0 ↔ IsDirectedRelLink I N ξ Lp) ∧
      (IsDirectedRelLink I N ξ Li ↔ IsDirectedRelLink I N ξ Lp) := by
  obtain ⟨δ, hδ, h1⟩ := h.isRelSkeinTriple.exists_isDirectedRelLink
  obtain ⟨δ', hδ', h2⟩ := h.symm.isRelSkeinTriple.exists_isDirectedRelLink
  have hi := isDirectedRelLink_congr hξ hδ (h1 Li (by simp)) (h1 Lp (by simp))
  exact ⟨(isDirectedRelLink_congr hξ hδ' (h2 Lm (by simp)) (h2 Li (by simp))).trans hi,
    isDirectedRelLink_congr hξ hδ (h1 L0 (by simp)) (h1 Lp (by simp)), hi⟩

/-- On two framed points a full twist of the framing does not change the parity of half twists. -/
theorem IsRelFramingTwist.isDirectedRelLink_iff (hξ : IsFramedPoints I N ξ) {L L' : Set W}
    (h : IsRelFramingTwist o N ξ L L') :
    IsDirectedRelLink I N ξ L' ↔ IsDirectedRelLink I N ξ L := by
  obtain ⟨δ, hδ, hL', φ, hφ, hN, ⟨n, m, b, a, hp, hL, -⟩, -⟩ :=
    FurtherNotions.TransverseEnds.exists_sign_isRelFramingTwist h
  exact isDirectedRelLink_congr hξ hδ ⟨(isRelLink_redirect_iff hδ).2 h.isRelLink.2, hL'⟩
    ⟨(isRelLink_redirect_iff hδ).2 h.isRelLink.1, n, m, b, a, hp, hL⟩

end Parity

namespace RelKauffmanSkeinModule

section Redirect

variable {k : ℕ} {ξ : Fin k → ℝ → W} {δ : Fin k → ℝ} (R : Type*) [CommRing R] (a x : Rˣ)

/-- **Maps between the modules for different directions.**  Let the framed points `ξ'` be the framed
points `ξ`, some of them run through the other way, and let all links admitted for `ξ'` be admitted
for `ξ`.  Then there is a linear map that sends the class of each link to the class of the same
link. -/
theorem exists_linearMap_redirect {ξ' : Fin k → ℝ → W} (hδ : ∀ i, |δ i| = 1)
    (hξ' : ∀ i t, ξ' i t = ξ i (δ i * t)) {d d' : Prop}
    (h : ∀ L : RelLinkOf I N ξ' d, d' → IsDirectedRelLink I N ξ L.1) :
    ∃ F : RelKauffmanSkeinModule o N ξ' R a x d →ₗ[R] RelKauffmanSkeinModule o N ξ R a x d',
      ∀ L L', L.1 = L'.1 → F (mk o N ξ' R a x L) = mk o N ξ R a x L' := by
  obtain rfl : ξ' = fun i t => ξ i (δ i * t) := funext fun i => funext (hξ' i)
  refine (existsUnique_lift o N _ R a x
    (fun L => mk o N ξ R a x ⟨L.1, (isRelLink_redirect_iff hδ).1 L.2.1, h L⟩)
    (fun _ _ hL => mk_eq_of_relIsotopic o N ξ R a x (hL.redirect hδ))
    (fun _ _ _ _ hL => mk_quadruple o N ξ R a x ((isRelKauffmanQuadruple_redirect_iff hδ).1 hL))
    (fun _ _ hL => mk_framingTwist o N ξ R a x ((isRelFramingTwist_redirect_iff hδ).1 hL))
    fun _ _ h0 hL => smul_mk_trivialKnot o N ξ R a x h0
      ((isRelTrivialUnion_redirect_iff hδ).1 hL)).exists.imp fun F hF L L' hL => ?_
  exact (hF L).trans (congrArg _ (Subtype.ext hL))

/-- **The module of all links is generated by those for the various directions.**  For each choice
`δ` of directions of the framed points the module of the links that respect them maps to the module
of all relative framed links, and the images of these maps span it: every relative framed link
respects the directions of some choice. -/
theorem exists_linearMap_directed :
    ∃ F : ∀ δ : {δ : Fin k → ℝ // ∀ i, |δ i| = 1},
        RelKauffmanSkeinModule o N (fun i t => ξ i (δ.1 i * t)) R a x True →ₗ[R]
          RelKauffmanSkeinModule o N ξ R a x,
      (∀ δ L L', L.1 = L'.1 → F δ (mk o N _ R a x L) = mk o N ξ R a x L') ∧
      ⨆ δ, LinearMap.range (F δ) = ⊤ := by
  choose F hF using fun δ : {δ : Fin k → ℝ // ∀ i, |δ i| = 1} =>
    exists_linearMap_redirect (I := I) (N := N) (o := o) (ξ := ξ) R a x δ.2 (fun _ _ => rfl)
      (d := True) (d' := False) fun _ => False.elim
  refine ⟨F, hF, eq_top_iff.2 ?_⟩
  rw [← span_range_mk o N ξ R a x False, Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  obtain ⟨δ, hδ, hL⟩ := isRelLink_iff_exists_isDirectedRelLink.1 L.2.1
  exact Submodule.mem_iSup_of_mem ⟨δ, hδ⟩ ⟨_, hF ⟨δ, hδ⟩ ⟨L.1, hL.1, fun _ => hL⟩ L rfl⟩

end Redirect

section Parity

variable {ξ : Fin 2 → ℝ → W} (R : Type*) [CommRing R] (a x : Rˣ)

/-- On two framed points the links which respect the directions split off: the linear map keeps
their classes and sends those of all other links to zero. -/
theorem exists_linearMap_of_parity (hξ : IsFramedPoints I N ξ) :
    ∃ F : RelKauffmanSkeinModule o N ξ R a x →ₗ[R] RelKauffmanSkeinModule o N ξ R a x True,
      (∀ L L', L.1 = L'.1 → F (mk o N ξ R a x L) = mk o N ξ R a x L') ∧
      ∀ L, ¬ IsDirectedRelLink I N ξ L.1 → F (mk o N ξ R a x L) = 0 := by
  classical
  let f : RelLinkOf I N ξ False → RelKauffmanSkeinModule o N ξ R a x True := fun L =>
    if h : IsDirectedRelLink I N ξ L.1 then mk o N ξ R a x ⟨L.1, L.2.1, fun _ => h⟩ else 0
  have h1 : ∀ {L : RelLinkOf I N ξ False} (h : IsDirectedRelLink I N ξ L.1),
      f L = mk o N ξ R a x ⟨L.1, L.2.1, fun _ => h⟩ := fun h => dif_pos h
  have h0 : ∀ {L : RelLinkOf I N ξ False}, ¬ IsDirectedRelLink I N ξ L.1 → f L = 0 :=
    fun h => dif_neg h
  refine (existsUnique_lift o N ξ R a x f (fun L L' h => ?_) (fun Lp Lm L0 Li h => ?_)
    (fun L L' h => ?_) fun L T hL h => ?_).exists.imp fun F hF =>
      ⟨fun L L' h => ?_, fun L h => (hF L).trans (h0 h)⟩
  · by_cases hL : IsDirectedRelLink I N ξ L.1
    · rw [h1 hL, h1 ((h.isDirectedRelLink_iff hξ).1 hL)]
      exact mk_eq_of_relIsotopic o N ξ R a x h
    · rw [h0 hL, h0 ((h.isDirectedRelLink_iff hξ).not.1 hL)]
  · obtain ⟨em, e0, ei⟩ := h.isDirectedRelLink_iff hξ
    by_cases hL : IsDirectedRelLink I N ξ Lp.1
    · rw [h1 hL, h1 (em.2 hL), h1 (e0.2 hL), h1 (ei.2 hL)]
      exact mk_quadruple o N ξ R a x h
    · rw [h0 hL, h0 (em.not.2 hL), h0 (e0.not.2 hL), h0 (ei.not.2 hL)]
      simp
  · have e := h.isDirectedRelLink_iff hξ
    by_cases hL : IsDirectedRelLink I N ξ L.1
    · rw [h1 hL, h1 (e.2 hL)]
      exact mk_framingTwist o N ξ R a x h
    · rw [h0 hL, h0 (e.not.2 hL), smul_zero]
  · exact (not_isRelLink_empty N ξ (hL ▸ L.2.1)).elim
  · rw [hF, h1 (h ▸ L'.2.2 trivial)]
    exact congrArg _ (Subtype.ext h)

/-- **The two parities.**  On two framed points the module of all relative framed links is the
product of the modules for the two choices of directions, one for each parity of half twists. -/
theorem exists_linearEquiv_prod (hξ : IsFramedPoints I N ξ) :
    ∃ e : RelKauffmanSkeinModule o N ξ R a x ≃ₗ[R] RelKauffmanSkeinModule o N ξ R a x True ×
        RelKauffmanSkeinModule o N ![fun t => ξ 0 (-t), ξ 1] R a x True,
      (∀ L L', L.1 = L'.1 → e (mk o N ξ R a x L) = (mk o N ξ R a x L', 0)) ∧
      ∀ L L', L.1 = L'.1 → e (mk o N ξ R a x L) = (0, mk o N _ R a x L') := by
  let ξ' : Fin 2 → ℝ → W := ![fun t => ξ 0 (-t), ξ 1]
  have hδ : ∀ i, |(![-1, 1] : Fin 2 → ℝ) i| = 1 := fun i => by fin_cases i <;> simp
  have hturn : ∀ i t, ξ' i t = ξ i ((![-1, 1] : Fin 2 → ℝ) i * t) := fun i t => by
    fin_cases i <;> simp [ξ']
  have hback : ∀ i t, ξ i t = ξ' i ((![-1, 1] : Fin 2 → ℝ) i * t) := fun i t => by
    fin_cases i <;> simp [ξ']
  have hlink : ∀ {L}, IsRelLink I N ξ' L ↔ IsRelLink I N ξ L := fun {L} => by
    rw [funext fun i => funext (hturn i)]
    exact isRelLink_redirect_iff hδ
  have hξ' : IsFramedPoints I N ξ' := by
    rw [funext fun i => funext (hturn i)]
    exact hξ.redirect hδ
  have hpar : ∀ {L}, IsRelLink I N ξ L →
      (IsDirectedRelLink I N ξ L ↔ ¬ IsDirectedRelLink I N ξ' L) :=
    fun h => h.isDirectedRelLink_iff_not hξ
  obtain ⟨F, hF, hF0⟩ := exists_linearMap_of_parity (o := o) R a x hξ
  obtain ⟨F', hF', hF0'⟩ := exists_linearMap_of_parity (o := o) R a x hξ'
  obtain ⟨r, hr⟩ := exists_linearMap_redirect (I := I) (N := N) (o := o) R a x hδ hback
    (d := False) (d' := False) fun _ => False.elim
  obtain ⟨G, hG⟩ := exists_linearMap_redirect (I := I) (N := N) (o := o) (ξ := ξ) (ξ' := ξ)
    (δ := 1) R a x (by simp) (by simp) (d := True) (d' := False) fun _ => False.elim
  obtain ⟨G', hG'⟩ := exists_linearMap_redirect (I := I) (N := N) (o := o) R a x hδ hturn
    (d := True) (d' := False) fun _ => False.elim
  have h1 : ∀ L L', L.1 = L'.1 → (F (mk o N ξ R a x L), F' (r (mk o N ξ R a x L))) =
      (mk o N ξ R a x L', 0) := fun L L' h => by
    rw [hF L L' h, hr L ⟨L.1, hlink.2 L.2.1, False.elim⟩ rfl,
      hF0' _ ((hpar L.2.1).1 (h ▸ L'.2.2 trivial))]
  have h2 : ∀ L L', L.1 = L'.1 → (F (mk o N ξ R a x L), F' (r (mk o N ξ R a x L))) =
      (0, mk o N ξ' R a x L') := fun L L' h => by
    rw [hr L ⟨L.1, hlink.2 L.2.1, False.elim⟩ rfl, hF' _ L' h,
      hF0 _ fun h' => (hpar L.2.1).1 h' (h ▸ L'.2.2 trivial)]
  refine ⟨.ofLinearMap (F.prod (F' ∘ₗ r)) (G.coprod G') (LinearMap.prod_ext ?_ ?_) ?_, h1, h2⟩
  · refine LinearMap.ext_on_range (span_range_mk o N ξ R a x True) fun L => ?_
    simpa [hG L ⟨L.1, L.2.1, False.elim⟩ rfl] using h1 ⟨L.1, L.2.1, False.elim⟩ L rfl
  · refine LinearMap.ext_on_range (span_range_mk o N ξ' R a x True) fun L => ?_
    simpa [hG' L ⟨L.1, hlink.1 L.2.1, False.elim⟩ rfl] using
      h2 ⟨L.1, hlink.1 L.2.1, False.elim⟩ L rfl
  · refine LinearMap.ext_on_range (span_range_mk o N ξ R a x False) fun L => ?_
    by_cases hL : IsDirectedRelLink I N ξ L.1
    · have h := h1 L ⟨L.1, L.2.1, fun _ => hL⟩ rfl
      simp only [Prod.mk.injEq] at h
      simpa [h] using hG ⟨L.1, L.2.1, fun _ => hL⟩ L rfl
    · have hL' := not_not.1 ((hpar L.2.1).not.1 hL)
      have h := h2 L ⟨L.1, hlink.2 L.2.1, fun _ => hL'⟩ rfl
      simp only [Prod.mk.injEq] at h
      simpa [h] using hG' ⟨L.1, hlink.2 L.2.1, fun _ => hL'⟩ L rfl

end Parity

end RelKauffmanSkeinModule

end Directions

section ConvexRegion

namespace RelKauffmanSkeinModule

/-- **A trivial component is removed in a convex region.**  In a convex region of `ℝ³`, with any
framed points on its boundary, the class of the union of a relative framed link `L` with a trivial
framed knot is `(a + a⁻¹) x⁻¹ - 1` times the class of `L`, whether the framed points are directed or
not. -/
theorem mk_trivialUnion_convex {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : Convex ℝ N)
    (o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) {k : ℕ}
    {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ) (R : Type*) [CommRing R] (a x : Rˣ)
    {directed : Prop} {L L' : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ directed}
    (h : IsRelTrivialUnion o N ξ L.1 L'.1) :
    mk o N ξ R a x L' =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o N ξ R a x L := by
  -- the case of directed framed points
  have key : ∀ {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)},
      IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ →
      ∀ {L L' : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ True},
        IsRelTrivialUnion o N ξ L.1 L'.1 → mk o N ξ R a x L' =
          (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o N ξ R a x L := by
    intro ξ hξ L L' h
    obtain ⟨-, -, φ, hφ, hφN, -⟩ := id h
    have hzero : φ 0 ∈ interior N := hφN (mem_image_of_mem φ (by simp [standardBall]))
    have hmade := (FurtherNotions.TransverseEnds.isPushable_of_convex hN ⟨_, hzero⟩).isMadeTransverse hξ
      (fun i t ht => L.2.1.subset
        ((L.2.1.inter_regionBoundary hξ).symm.subset (mem_iUnion.2 ⟨i, t, ht, rfl⟩)).1) o
    obtain ⟨e, he⟩ := hmade.exists_linearEquiv R a x
    refine e.injective ?_
    rw [map_smul, he, he]
    exact Directed.RelKauffmanSkeinModule.mk_eq_smul_of_isRelTrivialUnion_of_convex hN.interior o R
      a x (IsMadeTransverse.trivialUnion (L := relLinkOfTrueEquiv L)
        (L' := relLinkOfTrueEquiv L') h)
  by_cases hd : directed
  · obtain rfl : directed = True := eq_true hd
    exact key hξ h
  · obtain rfl : directed = False := eq_false hd
    obtain ⟨δ, hδ, hL⟩ := isRelLink_iff_exists_isDirectedRelLink.1 L.2.1
    obtain ⟨-, hL1, φ, hφ, hφN, hφL, hL'⟩ := id h
    have hL2 : IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N (fun i t => ξ i (δ i * t)) L'.1 :=
      ⟨(isRelLink_redirect_iff hδ).2 hL1,
        hL' ▸ Directed.IsRelLink.union_standardAnnulus hL.2 hφ hφN hφL⟩
    obtain ⟨F, hF⟩ := exists_linearMap_redirect (o := o) (N := N) (ξ := ξ) R a x hδ
      (fun _ _ => rfl) (d := True) (d' := False) fun _ => False.elim
    have h1 := congrArg F (key (hξ.redirect hδ) (L := ⟨L.1, hL.1, fun _ => hL⟩)
      (L' := ⟨L'.1, hL2.1, fun _ => hL2⟩) ((isRelTrivialUnion_redirect_iff hδ).2 h))
    rwa [map_smul, hF _ L' rfl, hF _ L rfl] at h1

/-- **In a region in two pieces a trivial component is not removed.**  In the complement of the
plane `x = 4` of `ℝ³`, without framed points, at `a = x = 1`, there is a relative framed link whose
class is not that of its union with a trivial framed knot, though the factor is `1`. -/
theorem exists_mk_trivialUnion_ne_split (R : Type*) [CommRing R] [Nontrivial R]
    (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) (directed : Prop) :
    ∃ L L' : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) {p : EuclideanSpace ℝ (Fin 3) | p 0 ≠ 4} ξ
        directed,
      IsRelTrivialUnion (Manifold.Orientation.euclidean 3) {p : EuclideanSpace ℝ (Fin 3) | p 0 ≠ 4}
        ξ L.1 L'.1 ∧
      mk (Manifold.Orientation.euclidean 3) _ ξ R 1 1 L' ≠
        mk (Manifold.Orientation.euclidean 3) _ ξ R 1 1 L := by
  obtain ⟨L, L', -, -, h, hne⟩ := SplitRegion.exists_isRelTrivialUnion_mk_ne R ξ
  obtain ⟨e, he⟩ := (isMadeTransverse_fin_zero (Manifold.Orientation.euclidean 3)
    {p : EuclideanSpace ℝ (Fin 3) | p 0 ≠ 4} ξ).exists_linearEquiv R 1 1
  have hd : ∀ {L}, Directed.IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ≠ 4} ξ L → IsDirectedRelLink _ _ ξ L := fun h =>
    isDirectedRelLink_fin_zero_iff.2 (isRelLink_fin_zero_iff_directed.2 h)
  obtain ⟨F, hF⟩ := exists_linearMap_redirect (o := Manifold.Orientation.euclidean 3)
    (N := {p : EuclideanSpace ℝ (Fin 3) | p 0 ≠ 4}) (ξ := ξ) (ξ' := ξ) (δ := 1) R 1 1 (by simp)
    (by simp) (d := directed) (d' := True) fun L _ => isDirectedRelLink_fin_zero_iff.2 L.2.1
  let K (L : Directed.RelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ≠ 4} ξ) : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ≠ 4} ξ directed := ⟨L.1, (hd L.2).1, fun _ => hd L.2⟩
  have hK : ∀ L, e (F (mk _ _ ξ R 1 1 (K L))) = Directed.RelKauffmanSkeinModule.mk _ _ ξ R 1 1 L :=
    fun L => (congrArg e (hF (K L) (relLinkOfTrueEquiv.symm ⟨L.1, hd L.2⟩) rfl)).trans (he _)
  exact ⟨K L, K L', ⟨(hd L.2).1, (hd L'.2).1, h.2.2⟩, fun heq =>
    hne (by rw [← hK, ← hK, heq])⟩

/-- **The rank for the cylinder.**  Over the Laurent polynomials in `x` with coefficients the
Laurent polynomials in `a` over the integers, the relative Kauffman skein module of the cylinder
`x² + y² ≤ 1`, `0 ≤ z ≤ 1` of `ℝ³` with `2n` directed framed points on its lateral surface has a
basis with `(2n - 1)!!` elements: one element without framed points, one for two framed points,
three for four. -/
theorem nonempty_basis_cylinder
    (o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (a x : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) =
      LaurentPolynomial.C (LaurentPolynomial.T 1))
    (hx : (x : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.T 1)
    (n : ℕ) (ξ : Fin (2 * n) → ℝ → EuclideanSpace ℝ (Fin 3))
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) :
    Nonempty (Module.Basis (Fin (Nat.doubleFactorial (2 * n - 1)))
      (LaurentPolynomial (LaurentPolynomial ℤ))
      (RelKauffmanSkeinModule o
        {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ
        (LaurentPolynomial (LaurentPolynomial ℤ)) a x True)) := by
  obtain ⟨e, -⟩ := (RelKauffmanCylinder.isMadeTransverse o hξ).exists_linearEquiv
    (LaurentPolynomial (LaurentPolynomial ℤ)) a x
  exact (RelKauffmanCylinder.nonempty_basis o a x ha hx n ξ hξ hside).map fun B =>
    B.map ((Submodule.quotEquivOfEqBot _
      (Directed.RelKauffmanSkeinModule.trivialComponentRelations_eq_bot_cylinder o ξ _ a x)).trans
        e.symm)

/-- **Without directions the rank for one strand is two.**  For two framed points on the lateral
surface of the cylinder the module is free with one basis element if they are directed, as the
theorem on the Birman–Murakami–Wenzl algebra says, and with two if they are not: a band with an even
and a band with an odd number of half twists. -/
theorem nonempty_basis_cylinder_two
    (o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (a x : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) =
      LaurentPolynomial.C (LaurentPolynomial.T 1))
    (hx : (x : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.T 1)
    (ξ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3))
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) :
    Nonempty (Module.Basis (Fin 1) (LaurentPolynomial (LaurentPolynomial ℤ))
        (RelKauffmanSkeinModule o
          {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ
          (LaurentPolynomial (LaurentPolynomial ℤ)) a x True)) ∧
      Nonempty (Module.Basis (Fin 2) (LaurentPolynomial (LaurentPolynomial ℤ))
        (RelKauffmanSkeinModule o
          {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ
          (LaurentPolynomial (LaurentPolynomial ℤ)) a x False)) := by
  have hδ : ∀ i, |(![-1, 1] : Fin 2 → ℝ) i| = 1 := fun i => by fin_cases i <;> simp
  have hturn : (fun i t => ξ i ((![-1, 1] : Fin 2 → ℝ) i * t)) = ![fun t => ξ 0 (-t), ξ 1] := by
    ext i t
    fin_cases i <;> simp
  obtain ⟨e, -⟩ := exists_linearEquiv_prod (o := o) (LaurentPolynomial (LaurentPolynomial ℤ)) a x hξ
  obtain ⟨B⟩ := nonempty_basis_cylinder o a x ha hx 1 ξ hξ hside
  obtain ⟨B'⟩ := nonempty_basis_cylinder o a x ha hx 1 ![fun t => ξ 0 (-t), ξ 1]
    (hturn ▸ hξ.redirect hδ) fun i t ht => by
      fin_cases i
      exacts [hside 0 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, hside 1 t ht]
  exact ⟨⟨B⟩, ⟨((B.prod B').map e.symm).reindex (finSumFinEquiv.trans (finCongr (by simp)))⟩⟩

/-- **One strand.**  In the cylinder with two directed framed points on its lateral surface all
tangles have the same class for `a = x = 1`, over every commutative ring: the module is spanned by
one of them. -/
theorem mk_eq_mk_cylinder
    (o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (ξ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3))
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) (R : Type*) [CommRing R]
    (L L' : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ True) :
    mk o _ ξ R 1 1 L = mk o _ ξ R 1 1 L' := by
  obtain ⟨e, -⟩ := (RelKauffmanCylinder.isMadeTransverse o hξ).exists_linearEquiv R 1 1
  obtain ⟨T, -, hT⟩ := RelKauffmanCylinder.exists_span o (R := R) 1 1 1 ξ hξ hside
  obtain ⟨ε, hε⟩ := exists_augmentation o
    {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ R True
  -- the two points are matched in one way, so one element `t` spans the module
  have hsub : Subsingleton (RelKauffmanCylinder.Matching 1) :=
    Fintype.card_le_one_iff_subsingleton.1 (RelKauffmanCylinder.card_matchings 1).le
  let m : RelKauffmanCylinder.Matching 1 := ⟨Equiv.swap 0 1, by decide, by decide⟩
  have hrange : (range fun m => RelKauffmanCylinder.qmk o ξ (1 : Rˣ) 1 (T m)) =
      {RelKauffmanCylinder.qmk o ξ 1 1 (T m)} :=
    eq_singleton_iff_unique_mem.2 ⟨⟨m, rfl⟩, by rintro _ ⟨m', rfl⟩; rw [Subsingleton.elim m' m]⟩
  rw [hrange, Submodule.span_singleton_eq_top_iff] at hT
  let f := e.trans (Submodule.quotEquivOfEqBot _
    (Directed.RelKauffmanSkeinModule.trivialComponentRelations_eq_bot_cylinder o ξ R 1 1)).symm
  have hspan : ∀ L : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) _ ξ True,
      ∃ r : R, r • f.symm (RelKauffmanCylinder.qmk o ξ 1 1 (T m)) = mk o _ ξ R 1 1 L :=
    fun L => (hT (f (mk o _ ξ R 1 1 L))).imp fun r hr => by
      rw [← map_smul, hr, f.symm_apply_apply]
  obtain ⟨r, hr⟩ := hspan L
  obtain ⟨s, hs⟩ := hspan L'
  have h1 := (congrArg ε hr).trans (hε L)
  have h2 := (congrArg ε hs).trans (hε L')
  rw [map_smul, smul_eq_mul] at h1 h2
  rw [← hr, ← hs, show r = s by linear_combination s * h1 - r * h2]

end RelKauffmanSkeinModule

end ConvexRegion

end Skein
