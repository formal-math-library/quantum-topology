import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.InjectiveComplexes
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.ExtSystem.Sanity

/-!
# Tests of the complex `RHom(K, L)` of two complexes of Weil sheaves

* For a complex `L` of injective Weil sheaves, it is the complex `Hom(K, L)` of the sheaves of maps.
* Its cohomology sheaves are the sheaves `Ext^j(K, L)`.
* For the constant sheaf `K` of rank one, its cohomology sheaves are the twisted ones of `L`.
-/

namespace WebsterWilliamson.Weil.derivedHomSystem.Sanity

open CategoryTheory DerivedCategory Functor Opposite StatementNotions.WebsterWilliamson

/-- The complex `RHom(K, L)` is the complex `Hom(K, L)`, if `L` consists of injective objects. This
holds in every category that is equivalent to that of the sheaves of modules on a site. -/
theorem isIso_rightDerived_app {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C]
    {J : GrothendieckTopology C} {R : Type} [CommRing R]
    [HasDerivedCategory.{1} (Sheaf J (ModuleCat.{0} R))] {B : Type*} [Category* B] [Abelian B]
    [EnoughInjectives B] [HasDerivedCategory B] (T : Sheaf J (ModuleCat.{0} R) ⥤ B) [T.Additive]
    [T.IsEquivalence] {H : (CochainComplex B ℤ)ᵒᵖ × CochainComplex B ℤ ⥤ CochainComplex B ℤ}
    (φ : homFunctor J R ⋙ T.mapHomologicalComplex _ ≅
      (T.mapHomologicalComplex _).op.prod (T.mapHomologicalComplex _) ⋙ H)
    {RH : (Plus B)ᵒᵖ × Plus B ⥤ DerivedCategory B}
    (α : (CochainComplex.Plus.ι B).op.prod (CochainComplex.Plus.ι B) ⋙ H ⋙ Q ⟶
      derivedPairs B ⋙ RH) [RH.IsRightDerivedFunctor α (quasiIsoPairs B)]
    (K : CochainComplex.Plus B) {L : CochainComplex.Plus B} (hL : ∀ n, Injective (L.obj.X n)) :
    IsIso (α.app (op K, L)) :=
  (derives_of_equivalentCategories φ.symm (derives_of_isIso _ (isIso_sheafHomology
    (sheafificationAdjunction J _) (homFunctorIso J R)
      (extSheafIso J R)))).isIso_of_isRightDerivedFunctor α
        (op K, ⟨L, (CochainComplex.Plus.modelCategoryQuillen.isFibrant_iff L).2 hL⟩)

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- For a complex `L` of injective Weil sheaves, the complex `RHom(K, L)` is the complex `Hom(K, L)`
of the sheaves of maps. -/
theorem isIso_derivedBifunctorUnit_app (K : CochainComplex.Plus (WeilSystem S F R))
    {L : CochainComplex.Plus (WeilSystem S F R)} (hL : ∀ n, Injective (L.obj.X n)) :
    IsIso ((derivedBifunctorUnit (homSystem S F R)).app (op K, L)) :=
  let _ := HasDerivedCategory.standard (Charts.WeilSheaf S F R)
  isIso_rightDerived_app (toSystem S F R) (homSystemIso S F R) _ K hL

/-- For the constant sheaf `K` of rank one on which the Frobenius automorphism acts by a unit `u`,
the cohomology sheaves of the complex `RHom(K, L)` are those of `L`, twisted by the inverse of `u`,
as functors of `L`. -/
theorem nonempty_homology_constant_iso (u : Rˣ) (j : ℤ) :
    Nonempty ((curry.obj (derivedHomSystem S F R ⋙ DerivedCategory.homologyFunctor _ j)).obj
        (op ((Plus.singleFunctor _ 0).obj
          (constantSystem S F (scalarAut (constantValues R) u)))) ≅
      Plus.homologyFunctor _ j ⋙ unitTwist S F u⁻¹) := by
  obtain ⟨e⟩ := extSystem.Sanity.nonempty_homology_derivedHomSystem_iso (S := S) (F := F) (R := R) j
  obtain ⟨e'⟩ := extSystem.Sanity.nonempty_extSystem_constant_iso (S := S) (F := F) u j
  exact ⟨(curry.mapIso e ≪≫ (currying.unitIso.app _).symm).app _ ≪≫ e'⟩

end WebsterWilliamson.Weil.derivedHomSystem.Sanity
