/-
The functor from a ribbon category to its skein category over a disc.
-/
import Canon.RibbonGraph.Surface.Punctured
import Canon.TensorCat.RibbonStructure

/-!
# A ribbon category in its skein category over a disc

The skein category of a disc with coefficients in a ribbon category `C` is `C` itself.  The functor
from `C` to it takes a colour to a point of this colour and a morphism to a coupon.

## Main definition

* `Published2.SkeinPoint.functor k r hU`: the functor to the skein category of an open subset `U` of
  the plane which contains the unit square.
-/

universe w v u

open CategoryTheory RibbonGraphB TopologicalSpace

noncomputable section

namespace Published2.SkeinPoint

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The **functor of points and coupons** from the ribbon category `C` to its skein category over a
region `U` of the plane.  An object `V` goes to one point of colour `V`, the centre of the unit
square with the framing `(1, 0)` and the direction `+`.  A morphism `f : V ⟶ W` goes to the class of
a ribbon which rises from the point of colour `V` to a coupon of colour `f` and from there, with the
colour `W`, to the point of colour `W`.  When `U` is a disc, this is the identification of `C` with
the skein category of `U`.

See more: cooke-excision-skein-categories p.6
See more: gjs-finiteness-skein-modules p.19
Convention: `U` is an open subset of the plane that contains the closed unit square, in which the coupon is drawn; it need not be a disc. -/
def functor (r : TensorCat.RibbonStructure C) {U : Opens (ℝ × ℝ)} (hU : Set.Icc (0 : ℝ × ℝ) 1 ⊆ U) :
    C ⥤ SkeinCat k r.twist U :=
  SkeinCat.couponFunctor k r.twist
    (hU ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩ : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ U)

end Published2.SkeinPoint
