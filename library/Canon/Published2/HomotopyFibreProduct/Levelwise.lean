/-
The levelwise homotopy fibre product of simplicial spaces.
-/
import Canon.HigherCat.ArrowSpace

/-!
# Levelwise homotopy fibre products

Homotopy fibre products of simplicial spaces, of bisimplicial spaces and of n-fold simplicial
spaces are formed level by level: for maps `f : X ⟶ Z` and `g : Y ⟶ Z` the level of `X ×ʰ_Z Y` at
an index is the homotopy fibre product of the two maps at this index.  The definition is stated
for diagrams of spaces of any shape `J`; for `J` the opposite of the simplex category, or a power
of it, it is the one for simplicial and n-fold simplicial spaces.

## Main definitions

* `Published2.HomotopyFibreProduct.levelwise f g`: the levelwise homotopy fibre product.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.HomotopyFibreProduct

variable {J : Type*} [Category J] {X Y Z : J ⥤ SSet.{u}}

/-- The *levelwise homotopy fibre product* `X ×ʰ_Z Y` of two maps `f : X ⟶ Z` and `g : Y ⟶ Z` of
diagrams of spaces of one shape `J`, for instance of simplicial, bisimplicial or n-fold simplicial
spaces.  It is the diagram of the same shape whose level at an index `j` is the homotopy fibre
product of the maps `f j : X j ⟶ Z j` and `g j : Y j ⟶ Z j`: a point is a point `x` of `X j`, a
point `y` of `Y j` and a path in `Z j` from `f x` to `g y`.

See more: schommer-pries-invertible-tft p.32
See more: schommer-pries-invertible-tft p.34
Convention: spaces are simplicial sets and the homotopy fibre product of two maps is the path space model, which has the right homotopy type when the levels are Kan complexes; any shape is allowed, the source's being powers of the opposite simplex category. -/
noncomputable def levelwise (f : X ⟶ Z) (g : Y ⟶ Z) : J ⥤ SSet.{u} :=
  hoPullbackFunctor f g

end Published2.HomotopyFibreProduct
