import Canon.DerivedGeometry.DG.ModuleMaps.Sanity
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Models.SatakeTheory.ModulesOfComplexes
import Canon.SatakeTheory.ForgetfulFunctor

/-!
# Tests of the forgetful functor

There is a forgetful functor, and only one up to natural equivalence.  It takes the structure sheaf
of affine space, and every other connection on the free module of rank one, to that module, and the
homology of its value on a complex is that of the complex, on which the polynomials act.  A constant
functor is not forgetful.
-/

namespace SatakeTheory.ForgetfulFunctorTests

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry

/-- The complex of the free module of rank one over an algebra is that algebra, in degree zero. -/
theorem nonempty_semifreeComplex_unit_iso (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
    Nonempty ((semifreeComplex k A).obj (SemifreeModule.unit _) ≅
      (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj (ModuleCat.of A A)) :=
  ⟨@asIso _ _ _ _ (unitToSingle k A) (isIso_unitToSingle k A)⟩

variable (k : Type u) [Field k] [CharZero k] (n : ℕ)

/-- There is a functor that takes a complex to the module that it is, and the functors naturally
equivalent to it are all those that do. -/
theorem exists_isModuleOfComplex_iff :
    ∃ T : nerve (ChainComplex (ModuleCat.{u} (MvPolynomial (Fin n) k)) ℤ) ⟶
      moduleCategory (polynomialDGAlgebra k n), IsModuleOfComplex T ∧
        ∀ T', IsModuleOfComplex T' ↔ AreNaturallyEquivalent T T' := by
  obtain ⟨T, hT⟩ := exists_isModuleOfComplex k n
  exact ⟨T, hT, fun T' => ⟨hT.areNaturallyEquivalent, hT.of_areNaturallyEquivalent⟩⟩

/-- There is a forgetful functor, and the functors naturally equivalent to it are all the forgetful
ones. -/
theorem exists_isForgetfulFunctor_iff :
    ∃ F : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin n))) ⟶
      moduleCategory (polynomialDGAlgebra k n), IsForgetfulFunctor F ∧
        ∀ F', IsForgetfulFunctor F' ↔ AreNaturallyEquivalent F F' := by
  obtain ⟨F, hF⟩ := exists_isForgetfulFunctor k n
  exact ⟨F, hF, fun F' => ⟨hF.areNaturallyEquivalent, hF.of_areNaturallyEquivalent⟩⟩

variable {k n} {F : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin n))) ⟶
  moduleCategory (polynomialDGAlgebra k n)}

/-- The forgetful functor forgets the derivations: it takes a resolution of any connection on the
free module of rank one to that module. -/
theorem vertexIso_of_connection (hF : IsForgetfulFunctor F)
    (c : AffineDModule.Connection
      (ModuleCat.of (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)))
    (M : (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin n)))).FullSubcategory)
    (j : (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj c.toDModule ⟶ M.obj)
    (hj : QuasiIso j) :
    (moduleCategory (polynomialDGAlgebra k n)).VertexIso (unitObject _) (derivedValueAt F M) := by
  obtain ⟨f, hf⟩ := exists_quasiIso_unit c j
  exact hF.vertexIso M f hf

variable (k n) in
/-- It takes every resolution of the structure sheaf to the polynomials as a module over
themselves. -/
theorem exists_isForgetfulFunctor_structureSheaf :
    ∃ F : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin n))) ⟶
      moduleCategory (polynomialDGAlgebra k n), IsForgetfulFunctor F ∧
        ∀ (M : (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin n)))).FullSubcategory)
          (j : (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
            (AffineDModule.structureSheaf k (Fin n)) ⟶ M.obj), QuasiIso j →
          (moduleCategory (polynomialDGAlgebra k n)).VertexIso (unitObject _)
            (derivedValueAt F M) := by
  obtain ⟨F, hF⟩ := exists_isForgetfulFunctor k n
  exact ⟨F, hF, fun M j hj => vertexIso_of_connection hF _ M j hj⟩

/-- The underlying module of a complex of Weyl modules is a semifree module with the homology of the
complex, on which the polynomials act. -/
theorem exists_homology_iso (hF : IsForgetfulFunctor F)
    (M : (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin n)))).FullSubcategory) :
    ∃ N : SemifreeModuleCat (polynomialDGAlgebra k n).1.obj, derivedValueAt F M = moduleObject _ N ∧
      ∀ i, Nonempty (((semifreeComplex k _).obj N).homology i ≅
        AffineDModule.functions (M.obj.homology i)) := by
  obtain ⟨N, hN⟩ := ModuleMapsSanity.exists_eq_moduleObject (derivedValueAt F M)
  refine ⟨N, hN, fun i => ?_⟩
  obtain ⟨e⟩ := hF.nonempty_iso M (N := N) ⟨eqToIso (congrArg _ hN.symm)⟩
    (H := HomologicalComplex.homologyFunctor _ _ i) fun _ _ f _ =>
      (inferInstance : IsIso (HomologicalComplex.homologyMap f i))
  obtain ⟨e'⟩ := nonempty_homology_restrictScalars
    (WeylAlgebra.ofPolynomial (R := k) (σ := Fin n)).toRingHom M.obj i
  exact ⟨e ≪≫ e'⟩

open scoped ZeroObject in
/-- No constant functor is forgetful. -/
theorem not_isForgetfulFunctor_const (x : (moduleCategory (polynomialDGAlgebra k n)) _⦋0⦌) :
    ¬ IsForgetfulFunctor (SSet.const x :
      derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin n))) ⟶ _) := fun hF => by
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{u}
    (ModuleCat.{u} (WeylAlgebra k (Fin n)))
  have key : ∀ K, Nonempty (K.homology 0 ≅ (R.obj K).obj.homology 0) := fun K => by
    have := (hη K).2
    exact ⟨asIso (HomologicalComplex.homologyMap (η.app K) 0)⟩
  obtain ⟨N, hN, e⟩ := exists_homology_iso hF (R.obj 0)
  obtain ⟨N', hN', e'⟩ := exists_homology_iso hF (R.obj
    ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
      (AffineDModule.structureSheaf k (Fin n))))
  obtain rfl : N = N' := ModuleMapsSanity.moduleObject_injective
    (hN.symm.trans ((const_app_zero _ _).trans ((const_app_zero _ _).symm.trans hN')))
  have h₀ : Limits.IsZero ((R.obj 0).obj.homology 0) :=
    ((HomologicalComplex.homologyFunctor _ _ 0).map_isZero (Limits.isZero_zero _)).of_iso
      (key 0).some.symm
  have h : Limits.IsZero (ModuleCat.of (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) :=
    ((ModuleCat.restrictScalars _).map_isZero h₀).of_iso (connectionIso _ ≪≫
      (ModuleCat.restrictScalars _).mapIso
        (((HomologicalComplex.homologyFunctorSingleIso _ _ 0).app _).symm ≪≫ (key _).some) ≪≫
        (e' 0).some.symm ≪≫ (e 0).some)
  exact not_subsingleton (MvPolynomial (Fin n) k) (ModuleCat.subsingleton_of_isZero h)

end SatakeTheory.ForgetfulFunctorTests
