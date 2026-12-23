/-
Bounding pair maps of an oriented surface.
-/
import Canon.Published2.DehnTwist.MappingClass
import Canon.Surface.BoundingPair
import Canon.Surface.DehnTwist

/-!
# Bounding pair maps

Two disjoint simple closed curves `a` and `b` of a surface which together separate it, while neither
does alone, form a bounding pair.  The Dehn twists `T_a` and `T_b` act on the first homology in the
same way, so the bounding pair map `T_a T_b⁻¹` acts trivially on it.  Marked points of the surface
count as punctures: parallel curves with a marked point in both annuli between them form a bounding
pair.

## Main definitions

* `Published2.DehnTwist.BoundingPair o P`: two annular bands around the curves of a bounding pair.
* `Published2.DehnTwist.BoundingPair.map`: the bounding pair map `T_a T_b⁻¹`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Published2.DehnTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- A *bounding pair with bands* in the oriented surface `S` with marked points `P`: two annular
bands off the marked points whose core curves form a bounding pair of the surface `S ∖ P`, each with
a parametrisation that preserves the orientation.

See more: putman-johnson-homomorphism-its p.9
See more: standard textbooks
Convention: the annulus has the product orientation, circle first, so that both bands are turned to the right; marked points, which the sources do not have, count as punctures, so that no isotopy of the curves may cross them. -/
structure BoundingPair (o : Manifold.Orientation I S) (P : Set S) where
  /-- The band around the first curve. -/
  first : AnnularBand I S
  /-- The band around the second curve. -/
  second : AnnularBand I S
  /-- The core curves form a bounding pair of the surface without the marked points. -/
  isBoundingPair : Surface.IsBoundingPair (Subtype.val ⁻¹' range first.core : Set ↥Pᶜ)
    (Subtype.val ⁻¹' range second.core)
  /-- The first band preserves the orientation. -/
  preserves_first :
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o first
  /-- The second band preserves the orientation. -/
  preserves_second :
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o second
  /-- The first band has no marked point. -/
  disjoint_first : Disjoint (range first) P
  /-- The second band has no marked point. -/
  disjoint_second : Disjoint (range second) P

namespace BoundingPair

variable {o : Manifold.Orientation I S} {P : Set S}

/-- The *bounding pair map* `T_a T_b⁻¹`: the Dehn twist along the first band of a bounding pair
after the inverse of the Dehn twist along the second, both with angle function `f`.  It is an
orientation-preserving diffeomorphism of the surface that fixes the boundary and the marked points.

See more: putman-johnson-homomorphism-its p.9
See more: bcgp-non-semisimple-tqft p.46
Convention: `T` is the right-handed twist, as in `Surface.IsDehnTwist`; with left-handed twists the map is that of the pair in the other order. -/
def map (p : BoundingPair o P) (f : Profile) : Surface.diffeoGroup o P :=
  p.first.twistDiffeo o p.disjoint_first f 1 * (p.second.twistDiffeo o p.disjoint_second f 1)⁻¹

end BoundingPair

end Published2.DehnTwist
