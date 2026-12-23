import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AlgebraicClosure
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ModuleCharts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmallMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Family

/-!
# The sheaves `Ext^j(K, L)` of complexes of `ℓ`-adic systems

Let `O` be the ring of integers of an extension of the field of `ℓ`-adic numbers. Complexes of
modules over the projective system of the rings `O / ℓ ^ m` on a quotient stack have sheaves
`Ext^j(K, L)`. On the site of the charts, they are the sheaves of the maps from `K` to `L⟦j⟧`.

## Main definitions

* `WebsterWilliamson.Adic.chartRestriction S F E X`: the restriction of `ℓ`-adic systems to a chart
  `X`, extended by zero.
* `WebsterWilliamson.Adic.extSystem S F E j`: the functor of two complexes of `ℓ`-adic systems with
  the sheaves `Ext^j(K, L)` as values.
-/

open CategoryTheory Limits FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The restriction of `ℓ`-adic systems to a chart, extended by zero, as Weil systems. -/
abbrev weilRestriction : Chart S F ⥤ ModuleSystem S F E ⥤ WeilSystem S F (IntegerRing E) :=
  extendedRestriction (S.etaleTopology F) (IntegerRing E) ⋙
    (Functor.whiskeringLeft _ _ _).obj (ObjectProperty.ι _ ⋙ (toSystem S F _).inv) ⋙
      (Functor.whiskeringRight _ _ _).obj (toSystem S F _)

/-- The restriction of `ℓ`-adic systems to a chart, extended by zero. The maps from it to a system
are the maps between the restrictions to the chart. -/
def chartRestriction : Chart S F ⥤ ModuleSystem S F E ⥤ ModuleSystem S F E where
  obj X := ObjectProperty.lift _ ((weilRestriction S F E).obj X) fun V ↦
    isModule_extendedRestriction ((IsModule ℓ).prop_of_iso
      ((toSystem S F (IntegerRing E)).asEquivalence.counitIso.symm.app V.obj) V.property) X
  map f :=
    { app V := ObjectProperty.homMk (((weilRestriction S F E).map f).app V)
      naturality _ _ g := ObjectProperty.hom_ext _ (((weilRestriction S F E).map f).naturality g) }

instance (X : Chart S F) : PreservesFiniteLimits ((chartRestriction S F E).obj X) :=
  have : PreservesFiniteLimits ((weilRestriction S F E).obj X) :=
    inferInstanceAs (PreservesFiniteLimits ((ObjectProperty.ι _ ⋙ (toSystem S F _).inv) ⋙
      (extendedRestriction _ (IntegerRing E)).obj X ⋙ toSystem S F _))
  preservesFiniteLimits_lift _ _ _

instance (X : Chart S F) : PreservesFiniteColimits ((chartRestriction S F E).obj X) :=
  have : PreservesFiniteColimits ((weilRestriction S F E).obj X) :=
    inferInstanceAs (PreservesFiniteColimits ((ObjectProperty.ι _ ⋙ (toSystem S F _).inv) ⋙
      (extendedRestriction _ (IntegerRing E)).obj X ⋙ toSystem S F _))
  preservesFiniteColimits_lift _ _ _

instance (X : Chart S F) : ((chartRestriction S F E).obj X).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The functor `Ext^j` of two complexes `K` and `L` of modules over the projective system of the
rings `O / ℓ ^ m`. Its value is the sheaf `Ext^j(K, L)`, the cohomology sheaf in degree `j` of the
complex `RHom(K, L)`. It is the sheaf of the maps from `K` to `L⟦j⟧` in the derived category. -/
def extSystem (j : ℤ) : (DerivedCategory.Plus (ModuleSystem S F E))ᵒᵖ ⥤
    DerivedCategory.Plus (ModuleSystem S F E) ⥤ WeilSystem S F (IntegerRing E) :=
  (shiftFunctor _ j ⋙ mapsSheaf (S.etaleTopology F) (IntegerRing E)
    (derivedFamily (chartRestriction S F E))).flip ⋙
      (Functor.whiskeringRight _ _ _).obj (toSystem S F (IntegerRing E))

end WebsterWilliamson.Adic
