import Canon.Other.Proofs.Category.LinearExtension.Monoidal
import Canon.Other.Proofs.Knot.Tangle.DiagramRibbon
import Canon.Other.Proofs.QuantumInvariant.Evaluation
import Mathlib.CategoryTheory.Category.Cat

/-!
# The category of coloured ribbon graphs in the square

A ribbon graph in a cube that is coloured by a ribbon category `V` is presented by a sliced
diagram with strands coloured by objects of `V` and coupons coloured by morphisms of `V`, up to
diagrammatic isotopy. The formal linear combinations of these over a commutative ring form the
ribbon category of coloured ribbon graphs.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- What may colour a coupon with the ends `s` below and `t` above: a morphism of `V` from the
tensor product of the signed colours of `s` to that of `t`, an object standing for itself when the
direction is upwards and for its dual when it is downwards.


-/
abbrev CouponColour (s t : List (TangleEnd V)) : Type v :=
  endsObject id s ⟶ endsObject id t

/-- The category of `V`-coloured ribbon graphs in `ℝ² × [0, 1]`. An object is a finite sequence of
points coloured by objects of `V`, each with a direction; a morphism is a formal `k`-linear
combination of isotopy classes of ribbon diagrams whose coupons are coloured by morphisms of `V`,
composed by stacking. It is `k`-linear, monoidal under juxtaposition and a ribbon category.


-/
noncomputable abbrev RibbonGraphCategory (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [RightRigidCategory V] (k : Type w) [CommRing k] : Cat.{max (max u v) w, u} where
  α := LinearExtension k (SlicedTangle.DiagramCategory V (CouponColour V))
  str := LinearExtension.category k

end Canon
