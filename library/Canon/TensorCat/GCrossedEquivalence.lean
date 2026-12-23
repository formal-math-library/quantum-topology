/-
Equivalence of braided G-crossed categories.
-/
import Canon.TensorCat.GCrossed

/-!
# Equivalent braided G-crossed categories

`TensorCat.BraidedGCrossed.IsCrossedEquivalent S S'` says that two braided `G`-crossed
categories, given by braided `G`-crossed structures `S` and `S'` on linear monoidal categories
`C` and `D`, are equivalent as braided `G`-crossed categories: some linear tensor functor
`C ⥤ D` that is an equivalence of categories preserves the gradings, commutes with the two
actions up to monoidal isomorphisms compatible with the composition isomorphisms of the actions,
and carries the crossed braiding of `C` to that of `D`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w w' v v' u u'

/-- Two braided `G`-crossed categories, with braided `G`-crossed structures `S` on `C` and `S'`
on `D`, are equivalent as braided `G`-crossed categories when there is an equivalence of braided
`G`-crossed categories from `C` to `D`: a `k`-linear tensor functor `F : C ⥤ D` that is an
equivalence of categories, together with monoidal natural isomorphisms `η_g : F T_g ≅ T'_g F`,
one for each `g`, such that `F` sends objects of degree `g` to objects of degree `g`, the
isomorphisms `η` are compatible with the isomorphisms `γ_{g,h}` and `γ'_{g,h}` of the two
actions, and `F` carries the crossed braiding `c_{X,Y}` to `c'_{F X, F Y}`, the objects
`F (T_g Y)` and `T'_g (F Y)` being identified by `η_g`.

Convention: `C` and `D` are any `k`-linear monoidal categories with braided `G`-crossed structures, over any field and for any group; the source's case is that of fusion categories over an algebraically closed field and a finite group.

See more: standard textbooks -/
def BraidedGCrossed.IsCrossedEquivalent {k : Type w} [Field k] {G : Type w'} [Group G]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (S : BraidedGCrossed k G C) (S' : BraidedGCrossed k G D) : Prop :=
  S.IsEquivalent S'

end TensorCat
