/-
Fibre sequences of simplicial spaces.
-/
import Canon.HigherCat.HomotopyPullback

/-!
# Fibre sequences of simplicial spaces

Maps `M ⟶ E ⟶ A` of spaces form a homotopy fibre sequence over a point `u` of `A` when the composite
is constant at `u` and `M` is the homotopy fibre of `E ⟶ A` over `u`.  For simplicial spaces, such
as Segal spaces, and for diagrams of spaces of any shape this is asked level by level.

## Main definitions

* `Published2.HomotopyFibreProduct.IsFibreSequence j p u`.
-/

universe u

open CategoryTheory Simplicial HigherCat

namespace Published2.HomotopyFibreProduct

variable {J : Type*} [Category J] {M E A : J ⥤ SSet.{u}}

/-- The maps `j : M ⟶ E` and `p : E ⟶ A` of diagrams of spaces, for instance of Segal spaces, form a
*fibre sequence* over a point `a` of `A` when in each level the composite of the two maps is
constant at the point and the map from `M` to the homotopy fibre of `p` over the point is a weak
homotopy equivalence, that is, when `M`, `E`, the one-point space and `A` form a homotopy pullback
square.  A point of a diagram is a compatible family of points of its levels, a map from the
constant diagram at the one-point space.

See more: antieau-elmanto-primer-unstable-motivic p.6
Convention: spaces are simplicial sets, and the condition is asked level by level; `A` may have several path components, and then only that of the point matters. -/
def IsFibreSequence (j : M ⟶ E) (p : E ⟶ A) (a : (Functor.const J).obj Δ[0] ⟶ A) : Prop :=
  ∀ i : J, IsHomotopyPullback (j.app i) (SSet.stdSimplex.isTerminalObj₀.from (M.obj i)) (p.app i)
    (a.app i)

end Published2.HomotopyFibreProduct
