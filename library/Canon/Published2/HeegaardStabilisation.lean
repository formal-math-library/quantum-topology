/-
Stabilisation of a pointed Heegaard diagram at a given point.
-/
import Canon.FloerAnalysis.Moves

/-!
# Stabilisation of a Heegaard diagram at a point

A stabilisation of a Heegaard diagram is its connected sum with a torus that carries one new lower
and one new upper circle, meeting in a single point. The complement of the two circles in the torus
is a disc, so the surface of the sum without them is the old surface without a point. This file
fixes the point of the sum, and the diffeomorphism between the two complements.

## Main definitions

* `Published2.HeegaardStabilisation.IsSumMap D z D' z' p f`: the diffeomorphism `f` exhibits the
  diagram `D'` as a stabilisation of `D` at the point `p`;
* `Published2.HeegaardStabilisation.IsStabilisationAt D z D' z' p`: the diagram `D'` is a
  stabilisation of `D` at the point `p`.
-/

open Set FloerAnalysis

open scoped Manifold ContDiff

namespace Published2.HeegaardStabilisation

variable (D : PointedDiagram) (z : Set D.Surface) (D' : PointedDiagram) (z' : Set D'.Surface)
  (p : D.Surface)

/-- The diffeomorphism `f` **exhibits** the diagram `D'` as the connected sum of `D`, at the point
`p`, with a torus carrying a new lower circle and a new upper circle that meet in one point. It is
defined off `p`, which is on no circle and is no marked point; its image is the surface of `D'`
without the two new circles; and it preserves the orientation and carries the circles of `D` to the
old circles of `D'` and the marked points to the marked points. Marked are the basepoints and the
further points `z` and `z'`.

See more: ozsvath-szabo-holomorphic-disks p.6
Convention: the torus without its two circles is a disc, so the connected sum is given by the diffeomorphism off the point and off these circles. The circles enter as sets. -/
structure IsSumMap (f : OpenPartialHomeomorph D.Surface D'.Surface) : Prop where
  /-- The point of the sum is on no circle and is no marked point. -/
  notMem : p ∉ (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ range D.w ∪ z
  /-- The diffeomorphism is defined off the point of the sum. -/
  source_eq : f.source = {p}ᶜ
  /-- It carries the further points to the further points. -/
  image_further : f '' z = z'
  /-- It carries the basepoints to the basepoints. -/
  image_w : f '' range D.w = range D'.w
  /-- It is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source
  /-- Its inverse is smooth. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target
  /-- It preserves the orientation. -/
  isOrientationPreservingOn : IsOrientationPreservingOn f f.source
  /-- There are two new circles, which meet in one point and are left out by the diffeomorphism; the
  other circles are the images of the old ones. -/
  exists_circles : ∃ a b : Fin D'.d, (∃ c, range (D'.lower a) ∩ range (D'.upper b) = {c}) ∧
    f.target = (range (D'.lower a) ∪ range (D'.upper b))ᶜ ∧
    range (range ∘ D'.lower) =
      insert (range (D'.lower a)) (range fun i => range (f ∘ D.lower i)) ∧
    range (range ∘ D'.upper) =
      insert (range (D'.upper b)) (range fun i => range (f ∘ D.upper i))

/-- The diagram `D'` is a **stabilisation of `D` at the point `p`**: it is the connected sum of `D`,
at `p`, with a torus carrying a new lower circle and a new upper circle that meet in one point. The
sum respects the marked points: the basepoints and the further points `z` and `z'`.

See more: ozsvath-szabo-holomorphic-disks p.6 -/
def IsStabilisationAt : Prop :=
  ∃ f : OpenPartialHomeomorph D.Surface D'.Surface, IsSumMap D z D' z' p f

end Published2.HeegaardStabilisation
