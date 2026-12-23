/-
The product of Jacobi diagrams modulo the diagrams that are not forests.
-/
import Canon.Lemmas.Links3.Jacobi.CycleIdeal

/-!
# The product on the tree quotient

The Jacobi diagrams on a skeleton of strands, with further legs of free colours, form an algebra
under stacking. The diagrams whose graph has a cycle span an ideal in it. The quotient, in which
only trees and their disjoint unions are left, is the tree quotient of the algebra, and stacking
gives the product of the quotient.

## Main definitions

* `Published3.treeProduct k κ hκ`: the product of the tree quotient.
-/

noncomputable section

namespace Published3

open Jacobi Jacobi.TangleSpace

/-- The **product on the tree quotient** of the algebra of Jacobi diagrams over `k`: the quotient of
the space of diagrams by the combinations of diagrams whose graph is not simply connected, that is,
has a cycle. The product of the classes of two diagrams is the class of the first stacked on top of
the second. The sites are strands and free colours of legs: along a strand the legs of the first
factor come first, and at a colour the legs are united.

See more: moffatt-aarhus-integral-mu p.7
See more: moffatt-aarhus-integral-mu p.6
Convention: every strand runs from the top to the bottom, so the legs of the upper factor come first; on strands that run upwards the factors change places. The ring `k` is any commutative ring, and the skeleton is not part of the graph whose cycles are meant. -/
def treeProduct (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk) :
    (TangleSpace k κ ⧸ cyclePart k κ) →ₗ[k] (TangleSpace k κ ⧸ cyclePart k κ) →ₗ[k]
      TangleSpace k κ ⧸ cyclePart k κ :=
  (cyclePart k κ).liftQ
    (Submodule.mapQLinear (cyclePart k κ) (cyclePart k κ) ∘ₗ
      (stack k κ hκ).codRestrict ((cyclePart k κ).compatibleMaps (cyclePart k κ))
        fun x _ hy => stack_mem_cyclePart_of_right hκ x hy)
    fun _ hx => LinearMap.mem_ker.mpr <| Submodule.linearMap_qext _ <| LinearMap.ext fun y =>
      (Submodule.Quotient.mk_eq_zero _).mpr (stack_mem_cyclePart_of_left hκ hx y)

end Published3

end
