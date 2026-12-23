import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.SheafMaps.Sanity

/-!
# Tests of the complex `RHom(K, L)`

* For a complex `L` of injective sheaves, it is the complex `Hom(K, L)` of the sheaves of maps.
* Its cohomology sheaves are the sheaves `Ext^j(K, L)`.
* For the constant sheaf `K`, its cohomology sheaves are those of `L`.
-/

namespace WebsterWilliamson.derivedHom.Sanity

open CategoryTheory DerivedCategory Functor Opposite

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] [HasDerivedCategory.{1} (Sheaf J (ModuleCat.{0} R))]

/-- For a complex `L` of injective sheaves, the complex `RHom(K, L)` is the complex `Hom(K, L)` of
the sheaves of maps. -/
theorem isIso_derivedBifunctorUnit_app (K : CochainComplex.Plus (Sheaf J (ModuleCat.{0} R)))
    {L : CochainComplex.Plus (Sheaf J (ModuleCat.{0} R))} (hL : ∀ n, Injective (L.obj.X n)) :
    IsIso ((derivedBifunctorUnit (homFunctor J R)).app (op K, L)) :=
  isIso_rightDerived_app _ (isIso_sheafHomology (sheafificationAdjunction J _) (homFunctorIso J R)
    (extSheafIso J R)) _ K hL

theorem nonempty_derivedHom_iso_of_injective
    (K : CochainComplex.Plus (Sheaf J (ModuleCat.{0} R)))
    {L : CochainComplex.Plus (Sheaf J (ModuleCat.{0} R))} (hL : ∀ n, Injective (L.obj.X n)) :
    Nonempty ((derivedHom J R).obj (op (Plus.Q.obj K), Plus.Q.obj L) ≅
      Q.obj (homComplex K.obj L.obj)) :=
  have := isIso_derivedBifunctorUnit_app K hL
  ⟨(asIso ((derivedBifunctorUnit (homFunctor J R)).app (op K, L))).symm⟩

/-- For the constant sheaf `K`, the cohomology sheaves of the complex `RHom(K, L)` are those of `L`,
as functors of `L`. -/
theorem nonempty_homology_constant_iso (j : ℤ) :
    Nonempty ((curry.obj (derivedHom J R ⋙ DerivedCategory.homologyFunctor _ j)).obj
      (op ((Plus.singleFunctor _ 0).obj ((constantSheaf J (ModuleCat.{0} R)).obj (.of R R)))) ≅
        Plus.homologyFunctor _ j) := by
  obtain ⟨e⟩ := extSheaf.Sanity.nonempty_homology_derivedHom_iso J R j
  obtain ⟨e'⟩ := extSheaf.Sanity.nonempty_extSheaf_constant_iso (J := J) (R := R) j
  exact ⟨(curry.mapIso e ≪≫ (currying.unitIso.app _).symm).app _ ≪≫ e'⟩

end WebsterWilliamson.derivedHom.Sanity
