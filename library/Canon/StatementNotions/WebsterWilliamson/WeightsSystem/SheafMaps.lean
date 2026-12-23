import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Exact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ExactMaps
import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# The sheaves of maps between two complexes

Let `K` and `L` be complexes of sheaves of modules on a site. The maps from the restriction of `K`
to that of `L` on the objects of the site form a presheaf. Its sheaf is the cohomology sheaf of the
complex `RHom(K, L)` in degree zero, and with the shifts of `L` it gives those in all degrees.

## Main definitions

* `WebsterWilliamson.extSheaf J R j`: the functor of two complexes with the sheaves `Ext^j(K, L)` as
  values.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (R : Type) [CommRing R]

section

variable {D : Type*} [Category* D] [Preadditive D] [Linear R D] [LocallySmall.{0} D]

/-- The modules of the maps to an object `L` from an object `K`, for a category with small modules
of maps. -/
def mapsTo : D ⥤ Dᵒᵖ ⥤ ModuleCat.{0} R where
  obj L :=
    { obj K := .of R (Shrink.{0} (K.unop ⟶ L))
      map f := ModuleCat.ofHom ((Shrink.linearEquiv R _).symm.toLinearMap ∘ₗ
        Linear.leftComp R L f.unop ∘ₗ (Shrink.linearEquiv R _).toLinearMap)
      map_id _ := by ext; simp
      map_comp _ _ := by ext; simp }
  map e :=
    { app K := ModuleCat.ofHom ((Shrink.linearEquiv R _).symm.toLinearMap ∘ₗ
        Linear.rightComp R K.unop e ∘ₗ (Shrink.linearEquiv R _).toLinearMap)
      naturality _ _ _ := by ext; simp }
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- For functors `F X` that depend on an object `X` of a site, the presheaves of the maps to `L`
from the objects `F X K`. -/
def mapsPresheaf (F : C ⥤ D ⥤ D) : D ⥤ Dᵒᵖ ⥤ Cᵒᵖ ⥤ ModuleCat.{0} R where
  obj L := F.flip.op ⋙ Functor.opHom _ _ ⋙ (Functor.whiskeringRight _ _ _).obj ((mapsTo R).obj L)
  map e := Functor.whiskerLeft (F.flip.op ⋙ Functor.opHom _ _)
    ((Functor.whiskeringRight _ _ _).map ((mapsTo R).map e))

/-- The sheaves that belong to the presheaves of the maps to `L` from the objects `F X K`. -/
def mapsSheaf [EssentiallySmall.{0} C] (F : C ⥤ D ⥤ D) : D ⥤ Dᵒᵖ ⥤ Sheaf J (ModuleCat.{0} R) :=
  mapsPresheaf R F ⋙ (Functor.whiskeringRight _ _ _).obj (presheafToSheaf J _)

end

variable [EssentiallySmall.{0} C] [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]

/-- The restriction of complexes of sheaves to the objects of a site, extended by zero. -/
def derivedRestriction : C ⥤ DerivedCategory.Plus (Sheaf J (ModuleCat.{0} R)) ⥤
    DerivedCategory.Plus (Sheaf J (ModuleCat.{0} R)) where
  obj X := ((extendedRestriction J R).obj X).mapDerivedPlus
  map f := NatTrans.mapDerivedPlus ((extendedRestriction J R).map f)
  map_id X := by rw [CategoryTheory.Functor.map_id, mapDerivedPlus_id]
  map_comp f g := by rw [Functor.map_comp, mapDerivedPlus_comp]

variable [LocallySmall.{0} (DerivedCategory.Plus (Sheaf J (ModuleCat.{0} R)))]

/-- The sheaves of the maps between complexes: for complexes `L` and `K`, the sheaf that belongs to
the presheaf of the maps from the restriction of `K` to that of `L`, in the derived category. -/
def sheafMaps : DerivedCategory.Plus (Sheaf J (ModuleCat.{0} R)) ⥤
    (DerivedCategory.Plus (Sheaf J (ModuleCat.{0} R)))ᵒᵖ ⥤ Sheaf J (ModuleCat.{0} R) :=
  mapsSheaf J R (derivedRestriction J R)

/-- The functor `Ext^j` of two complexes `K` and `L` of sheaves of modules on a site. Its value is
the sheaf `Ext^j(K, L)`, the cohomology sheaf in degree `j` of the complex `RHom(K, L)`. It is the
sheaf of the maps from `K` to `L⟦j⟧` in the derived category. The lemma
`WebsterWilliamson.exists_derivedHom_homology_iso` proves that the two descriptions agree, naturally
in `K` and `L`.

See more: decataldo-migliorini-decomposition p.86
See more: bbd-faisceaux-pervers p.65 -/
def extSheaf (j : ℤ) : (DerivedCategory.Plus (Sheaf J (ModuleCat.{0} R)))ᵒᵖ ⥤
    DerivedCategory.Plus (Sheaf J (ModuleCat.{0} R)) ⥤ Sheaf J (ModuleCat.{0} R) :=
  (shiftFunctor _ j ⋙ sheafMaps J R).flip

end WebsterWilliamson
