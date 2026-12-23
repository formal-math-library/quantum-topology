import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.EquivalentFactor
import Canon.DerivedGeometry.ClassifyingStack
import Canon.DerivedGeometry.IntegralTransform.Proofs
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingPerfect
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LoopsSpec
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.Underlying
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Proofs.PointPerfect
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.Coinvariants

/-!
# Sheaves on an algebraic group as a relative tensor product

For perfect stacks `X₁` and `X₂` over a perfect stack `Y`, sheaves on the fibre product are the
tensor product of those on `X₁` and on `X₂` over those on `Y`.  For the point over the classifying
stack `pt/G` of an affine algebraic group `G` the fibre product is `G`, so the tensor product of
`Vect` with itself over the representations of `G` is the infinity-category of sheaves on `G`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main results

* `ComplementaryLemmas.GroupSheaves.exists_isStableRelativeTensor`: perfect stacks.
* `ComplementaryLemmas.GroupSheaves.exists_isPointwiseEquivalence`: the fibre product over `pt/G` is `G`.
* `ComplementaryLemmas.GroupSheaves.exists_isStableRelativeTensor_group`: the point over `pt/G`.
* `ComplementaryLemmas.GroupSheaves.exists_recovery`: the category recovered from `Vect`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat InfinityCat.LeftLocalization DerivedGeometry
  DerivedGeometry.Prestack

namespace ComplementaryLemmas.GroupSheaves

variable {k : Type u} [Field k] [CharZero k]

/-- **Sheaves on a fibre product of perfect stacks** are the relative tensor product of those on
the factors, on which sheaves on the base act through pullback. -/
theorem exists_isStableRelativeTensor {X₁ X₂ Y : Prestack k} (f : X₁ ⟶ Y) (g : X₂ ⟶ Y)
    (h₁ : IsPerfectArtinStack X₁) (h₂ : IsPerfectArtinStack X₂) (hY : IsPerfectArtinStack Y) :
    ∃ P : functorBar (associativeMonoidal (qcohProj X₁)) (associativeMonoidal (qcohProj X₂))
        (monoidalPullback f) (monoidalPullback g) ⟶
          (deltaUnderlying 1 (associativeMonoidal (qcohProj (fibreProduct f g))) : SSet.{u + 1}),
      IsStableRelativeTensor.{u} (associativeMonoidal (qcohProj Y))
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj X₁)) (monoidalPullback f))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj X₂)) (monoidalPullback g))
        P := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hD := fun Z : Prestack k =>
    @isDeltaMonoidal_associativeMonoidal _ (qcohProj Z) (isSymmetricMonoidal_qcohProj hq Z)
  obtain ⟨-, ⟨-, he⟩, ⟨P₀, hP₀⟩, hR₀, -⟩ :=
    fibreProduct_tensor_and_integral_transforms_proved k X₁ X₂ Y f g h₁ h₂ hY
  have hv := isMonoidalFunctor_monoidalPullback hq (pathReplacement.incl g)
  obtain ⟨P, -, -, hP, -⟩ := hP₀.exists_pushforward (hD Y) (hD X₁) (hD _) (hD X₂) (hD _) hv
    (by rw [← monoidalPullback_comp, pathReplacement.incl_proj])
    ((FurtherTheory.MonoidalEquivalence.isEquivalence_iff (hD _) (hD _) hv).1 he) (hR₀ P₀ hP₀)
  exact ⟨P, hP⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}

/-- **`Vect ⊗ Vect` over the representations of an affine algebraic group `G`** is the
infinity-category of sheaves on the fibre product of the point with itself over `pt/G`. -/
theorem exists_isStableRelativeTensor_point (hη : IsClassifyingStack k H η)
    (π : Prestack.point k ⟶ Z) :
    ∃ P : functorBar (associativeMonoidal (qcohProj (Prestack.point k)))
        (associativeMonoidal (qcohProj (Prestack.point k))) (monoidalPullback π)
        (monoidalPullback π) ⟶
          (deltaUnderlying 1 (associativeMonoidal (qcohProj (fibreProduct π π))) : SSet.{u + 1}),
      IsStableRelativeTensor.{u} (associativeMonoidal (qcohProj Z))
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj (Prestack.point k)))
          (monoidalPullback π))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj (Prestack.point k)))
          (monoidalPullback π)) P := by
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  have h := SatakeTheory.RankOne.DerivedGeometry.Prestack.isPerfectArtinStack_pointPrestack k
  exact exists_isStableRelativeTensor π π h h (isPerfectArtinStack_of_isClassifyingStack hη)

/-- **The fibre product of the point with itself over `pt/G` is `G`.** -/
theorem exists_isPointwiseEquivalence (hη : IsClassifyingStack k H η) {π : Prestack.point k ⟶ Z}
    (hπ : IsTrivialTorsorPoint k H η π) :
    ∃ g : fibreProduct π π ⟶ Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H)),
      IsPointwiseEquivalence g := by
  obtain ⟨j, hj, -⟩ := exists_lift_pointSlice_trivialTorsor
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hπ
  have h : (Hom.points j ≫ altSlice.toArrows _) ≫ sliceEnd (torsorVertex H η) = Hom.points π :=
    (Category.assoc _ _ _).trans ((congrArg (Hom.points j ≫ ·) (altSlice.toArrows_sliceEnd _)).trans
      (congrArg (fun m : Prestack.point k ⟶ Z => Hom.points m) hj))
  let τ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) :=
    Over.homMk (Hom.points j ≫ altSlice.toArrows _)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Z.obj.hom) h).trans (Hom.points_proj π)))
  have key : ∀ f : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj,
      τ ≫ Over.homMk (sliceEnd (torsorVertex H η)) rfl = f →
      ∃ g : pathFibreProduct f f ⟶
          (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))).obj,
        ∀ a : (animatedAlgebras k) _⦋0⦌, HigherCat.IsWeakEquivalence
          (pullbackFibreMap g.left (Over.w g) (SSet.const (X := Δ[0]) a)) := by
    rintro _ rfl
    exact exists_map_spec_loops_torsorVertex η Z.property
      (isStronglyInitial_ofAlgebraFunctor_ground k) τ
        (isInitialOver_torsorArrows_of_finiteType hη _)
  obtain ⟨g, hg⟩ := key π.hom (Over.OverMorphism.ext h)
  exact ⟨ObjectProperty.homMk g, hg⟩

/-- **`Vect ⊗ Vect` over the representations of an affine algebraic group `G`** is the
infinity-category of sheaves on `G`. -/
theorem exists_isStableRelativeTensor_group (hη : IsClassifyingStack k H η)
    {π : Prestack.point k ⟶ Z} (hπ : IsTrivialTorsorPoint k H η π) :
    ∃ P : functorBar (associativeMonoidal (qcohProj (Prestack.point k)))
        (associativeMonoidal (qcohProj (Prestack.point k))) (monoidalPullback π)
        (monoidalPullback π) ⟶ (deltaUnderlying 1 (associativeMonoidal (qcohProj
          (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))))) : SSet.{u + 1}),
      IsStableRelativeTensor.{u} (associativeMonoidal (qcohProj Z))
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj (Prestack.point k)))
          (monoidalPullback π))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj (Prestack.point k)))
          (monoidalPullback π)) P := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hD := fun Z : Prestack k =>
    @isDeltaMonoidal_associativeMonoidal _ (qcohProj Z) (isSymmetricMonoidal_qcohProj hq Z)
  obtain ⟨P, hP⟩ := exists_isStableRelativeTensor_point hη π
  obtain ⟨g, hg⟩ := exists_isPointwiseEquivalence hη hπ
  have hv := isMonoidalFunctor_monoidalPullback hq g
  have := quasicategory_nDelta_one.{u + 1}
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := fun Z : Prestack k => (isSymmetricMonoidal_qcohProj hq Z).isCoCartesianFibration.1
  have he := (FurtherTheory.MonoidalEquivalence.isEquivalence_iff (hD _) (hD _) hv).1
    ((isEquivalence_pullback_of_fibrewise g hg).2.isEquivalence_baseChange
      (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
        (Limits.pullback.lift_fst _ _ _) (monoidalPullback_proj _))
  obtain ⟨_, _, e, h₁, h₂⟩ := id he
  have he' : IsEquivalence e := ⟨inferInstance, inferInstance, _, h₂.symm, h₁.symm⟩
  exact ⟨P ≫ e, hP.comp_equivalence (he'.isPresentable_iff.1 hP.1.2)
    (isStableCategory_of_isEquivalence he' hP.2.1) he'.preservesSmallColimits
      he.preservesSmallColimits h₂.symm h₁.symm⟩

/-- **The category recovered from `Vect`** as a module over the representations of an affine
algebraic group `G` is the infinity-category of sheaves on `G`. -/
theorem exists_recovery (hη : IsClassifyingStack k H η) {π : Prestack.point k ⟶ Z}
    (hπ : IsTrivialTorsorPoint k H η π) :
    ∃ T : CategoryTheory.MonoidalCategory.Recovery.{u} (associativeMonoidal (qcohProj Z))
        (associativeMonoidal (qcohProj (Prestack.point k))) (monoidalPullback π)
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj (Prestack.point k)))
          (monoidalPullback π)),
      T.carrier = deltaUnderlying 1 (associativeMonoidal (qcohProj
        (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))))) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨P, hP⟩ := exists_isStableRelativeTensor_group hη hπ
  exact ⟨⟨⟨_, P, hP⟩,
    isMonoidalFunctor_monoidalPullback (isCoCartesianFamily_moduleFamilyProj k) π⟩, rfl⟩

end ComplementaryLemmas.GroupSheaves
