import Canon.Other.Proofs.QuantumInvariant.FramedTangleCategory
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph

/-!
# The ribbon graph of a single coupon

A colour of a coupon gives the ribbon graph of that coupon alone: its ribbons run straight to the
ends of the graph, in the order in which they are attached to the two bases.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w

namespace RibbonGraphCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

open SlicedTangle in
/-- The ribbon graph of one coupon coloured by `f`, with coefficient one: each signed colour of `s`
gives a ribbon of that colour and direction from a bottom point to the bottom base of the coupon,
each signed colour of `t` one from its top base to a top point, in the orders of the lists.


-/
noncomputable def couponGraph (k : Type w) [CommRing k] {s t : List (TangleEnd V)}
    (f : CouponColour V s t) : (⟨⟨s⟩⟩ : RibbonGraphCategory V k) ⟶ ⟨⟨t⟩⟩ :=
  LinearExtension.ofHom (DiagramCategory.homMk (ofGenerator (.coupon f)))

end RibbonGraphCategory

end Canon
