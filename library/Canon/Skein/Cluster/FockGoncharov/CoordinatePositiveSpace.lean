import Canon.Skein.Cluster.FockGoncharov.PositiveSpace
import Mathlib.CategoryTheory.Category.Grpd

/-!
# Positive spaces over a coordinate groupoid

The category `Pos` of Fock and Goncharov has the split algebraic tori as objects and the positive
rational maps as morphisms; here it is the category on `AlgebraicGeometry.PositiveTorus`, whose
morphisms are the `AlgebraicGeometry.PositiveMap`s.  A positive space is a diagram in `Pos` indexed
by a groupoid in which any two objects are joined by a morphism: each object of the groupoid is a
coordinate system, with its coordinate torus, and each morphism is a change of coordinates, a
positive rational map.

## Main definitions

* `AlgebraicGeometry.CoordinatePositiveSpace`: a positive space with its coordinate groupoid.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- A **positive space** `X` with its coordinate groupoid `G_X`: a groupoid `G` in which there is
at least one morphism between any two objects, together with a functor `ψ` from `G` to the
category `Pos` of split algebraic tori and positive rational maps.

For an object `α` of `G`, the torus `ψ.obj α` is the coordinate torus `H_α` of `X` at `α`, and for
a morphism `f : α ⟶ β` the positive rational map `ψ.map f : H_α ⟶ H_β` is the change of
coordinates `ψ_f`.  Since `f` is invertible, so is `ψ.map f` in `Pos`: its inverse is the positive
rational map `ψ.map (inv f)`.  The groupoid may be empty.

See more: fock-goncharov-cluster-ensembles p.4
See more: fock-goncharov-moduli-local-systems p.55
See more: fock-goncharov-cluster-ensembles p.3 -/
structure CoordinatePositiveSpace where
  /-- The coordinate groupoid `G_X`: a category in which every morphism is an isomorphism. -/
  G : Grpd.{u, u}
  /-- Between any two objects of the coordinate groupoid there is at least one morphism. -/
  nonempty_hom : ∀ α β : G, Nonempty (α ⟶ β)
  /-- The functor `ψ_X : G_X ⥤ Pos`. -/
  ψ : G ⥤ PositiveTorus

end AlgebraicGeometry
