import Canon.Lemmas.DrinfeldCenter.FactorizationPivotal
import Canon.Lemmas.FurtherNotions.WittRelation
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.ToricDouble
import Canon.TensorCat.FusionCenter.Sanity
import Canon.TensorCat.WittNondegenerate
import Canon.TensorCat.WittRelation

/-!
# Tests for the Witt relation by Drinfeld centres

* The relation is Witt equivalence: `C ⊠ D^rev ≃ Z(A)` for some `A` exactly when
  `C ⊠ Z(A₁) ≃ D ⊠ Z(A₂)` for some `A₁` and `A₂`.
* It is reflexive, symmetric and transitive on non-degenerate braided fusion categories.
* For categories of the set behind the Witt group it gives `[C] · [D^rev] = 1` there.
* A modular category is related to itself, as its centre is `C ⊠ C^rev`.
* Examples: the semion category and the toric code are related to themselves, and the toric code
  to vector spaces, to which it is not braided equivalent.
* Non-examples: the Fibonacci category is not related to vector spaces, and super vector spaces,
  which are degenerate, are related to nothing.
-/

namespace TensorCat

namespace WittRelationSanity

open CategoryTheory MonoidalCategory NondegenerateBraidedFusionCat WittGroupSanity
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u₁ u₂ u₃

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory

section Agreement

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

/-- Link. The relation is Witt equivalence of non-degenerate braided fusion categories, which is
defined by braided equivalences `C ⊠ Z(A₁) ≃ D ⊠ Z(A₂)`. -/
theorem isWittRelated_iff_isNondegenerateWittEquivalent :
    IsWittRelated k C D ↔ IsNondegenerateWittEquivalent k C D :=
  FurtherNotions.isWittRelated_iff_isNondegenerateWittEquivalent

/-- Link. For non-degenerate braidings the relation is `IsWittEquivalent`. -/
theorem isWittRelated_iff_isWittEquivalent (hC : HasTrivialMugerCenter C)
    (hD : HasTrivialMugerCenter D) : IsWittRelated k C D ↔ IsWittEquivalent k C D :=
  isWittRelated_iff_isNondegenerateWittEquivalent.trans ⟨fun h => h.2.2, fun h => ⟨hC, hD, h⟩⟩

/-- Property. A non-degenerate braided fusion category is related to itself. -/
theorem isWittRelated_refl [IsFusion k C] (hC : HasTrivialMugerCenter C) :
    IsWittRelated k C C := by
  obtain ⟨C₀, e⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent k C hC
  have := NondegenerateBraidedFusionCat.small C₀
  exact FurtherNotions.isWittRelated_of_isBraidedEquivalent e e (wittClass_eq_iff_isWittRelated.1 rfl)

/-- Property. The relation is symmetric. -/
theorem isWittRelated_symm (h : IsWittRelated k C D) : IsWittRelated k D C := by
  rw [isWittRelated_iff_isNondegenerateWittEquivalent] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Property. The relation is transitive. -/
theorem isWittRelated_trans (h : IsWittRelated k C D) (h' : IsWittRelated k D E) :
    IsWittRelated k C E := by
  obtain ⟨_, _, hC, hD, -⟩ := id h
  obtain ⟨-, _, -, hE, -⟩ := id h'
  obtain ⟨C₀, eC⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent k C hC
  obtain ⟨D₀, eD⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent k D hD
  obtain ⟨E₀, eE⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent k E hE
  have := NondegenerateBraidedFusionCat.small C₀
  exact FurtherNotions.isWittRelated_of_isBraidedEquivalent eC eE (wittClass_eq_iff_isWittRelated.1
    ((wittClass_eq_iff_isWittRelated.2
      (FurtherNotions.isWittRelated_of_isBraidedEquivalent eC.symm eD.symm h)).trans
    (wittClass_eq_iff_isWittRelated.2
      (FurtherNotions.isWittRelated_of_isBraidedEquivalent eD.symm eE.symm h'))))

/-- Link. If `C ~ D`, then `[C] · [D^rev] = 1` in the Witt group. -/
theorem cls_mul_cls_reverse_eq_one [Small.{v} k] {C D : NondegenerateBraidedFusionCat.{w, v} k}
    (h : IsWittRelated k C.Obj D.Obj) : cls C * cls (reverse D) = 1 := by
  obtain ⟨-, -, -, -, P, _, _, _, _, _, T, hm, hT, hb, hZ⟩ := h
  obtain ⟨hP, hP'⟩ := FusionCenterSanity.isFusion_and_hasTrivialMugerCenter hZ
  have hprod : IsProduct C (reverse D) (ofCat P hP') := ⟨T, hm, hT, hb⟩
  rw [← cls_eq_mul_of_isProduct hprod]
  exact cls_eq_one_of_isCenter ((FusionCenterSanity.isFusionCenter_iff_isCenter _).1 hZ)

end Agreement

section Reflexive

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- Property. A modular category is related to itself: `C ⊠ C^rev` is its centre. -/
theorem isWittRelated_self [IsFusion k C] [RightRigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] (hN : HasTrivialMugerCenter C)
    (hC : IsModular k (pivotalTwist C pivotalIso pivotalIso_naturality)) :
    IsWittRelated k C C := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear (k := k)
  have hT := DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided_of_pivotalTwist hC
  exact ⟨inferInstance, inferInstance, hN, hN, DrinfeldCenter C, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    (DrinfeldCenter.ofBraided C).prod (DrinfeldCenter.ofReverseBraided C) ⋙
      tensor (DrinfeldCenter C),
    (inferInstance : ((DrinfeldCenter.ofBraided C).prod (DrinfeldCenter.ofReverseBraided C) ⋙
      tensor (DrinfeldCenter C)).Monoidal), hT,
    DrinfeldCenter.isProdBraided_ofBraided_ofReverseBraided,
    FusionCenterSanity.isFusionCenter_drinfeldCenter C⟩

end Reflexive

section Examples

open groupCohomology

/-- Example. The semion category is related to itself. -/
theorem isWittRelated_semion :
    IsWittRelated ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))
      (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) := by
  have : IsFusion ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) := VecG.isFusion
  refine isWittRelated_self ?_ ?_
  · refine VecG.hasTrivialMugerCenter fun g hg => ?_
    rcases VecG.eq_one_or_eq_genTwo g with rfl | rfl
    · rfl
    · exfalso
      have h := congrArg Units.val (hg VecG.genTwo)
      rw [VecG.semion_braid, if_pos ⟨rfl, rfl⟩] at h
      simp [VecG.imagUnit] at h
      norm_num at h
  · rw [VecG.pivotalTwist_eq_twist]
    exact VecG.isModular_semion

/-- Example. The toric code is related to itself. -/
theorem isWittRelated_toricCode : IsWittRelated ℂ toricCode.Obj toricCode.Obj :=
  @isWittRelated_self ℂ _ _ _ VecG.ToricDouble _ _ _ _ _ (WittGroupSanity.isFusion_obj toricCode) _
    _ _ (WittGroupSanity.hasTrivialMugerCenter_obj toricCode) VecG.isModular_toricDouble

/-- Example. The toric code is related to vector spaces without being braided equivalent to
them. -/
theorem isWittRelated_toricCode_vec :
    IsWittRelated ℂ toricCode.Obj (vec ℂ).Obj ∧
      ¬ IsBraidedEquivalent ℂ toricCode.Obj (vec ℂ).Obj :=
  ⟨(isWittRelated_iff_isWittEquivalent (WittGroupSanity.hasTrivialMugerCenter_obj toricCode)
    (WittGroupSanity.hasTrivialMugerCenter_obj (vec ℂ))).2
      (isWittEquivalent_and_not_isBraidedEquivalent_toricCode 1 rfl).1, cls_toricCode.2⟩

/-- Non-example. The Fibonacci category is not related to vector spaces. -/
theorem not_isWittRelated_fib_vec :
    ¬ IsWittRelated ℂ (FSymbol.Fibonacci.Fib FSymbol.Fibonacci.complexDatum)
      (FGModuleCat.{0} ℂ) := by
  intro h
  refine cls_fib_ne_one ?_
  have h1 := cls_mul_cls_reverse_eq_one (C := fib) (D := vec ℂ) h
  have hr : cls (WittGroupSanity.reverse (vec ℂ)) = cls (vec ℂ) := by
    refine congrArg cls ?_
    show (⟨_, _, _, _, _, reverseBraiding (vec ℂ).Obj, _⟩ :
      NondegenerateBraidedFusionCat.{0, 0} ℂ) = vec ℂ
    congr 6
  rwa [hr, cls_vec, mul_one] at h1

attribute [local instance] SVec.instSymmetricCategory

/-- Non-example. Super vector spaces are related to nothing. -/
theorem not_isWittRelated_sVec (D : Type 1) [Category.{0} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [BraidedCategory D] : ¬ IsWittRelated ℂ SVec.1 D := by
  rintro ⟨hf, -, h1, -, -⟩
  have : IsSemisimple SVec.1 := inferInstance
  rw [hasTrivialMugerCenter_iff_forall_simple ℂ] at h1
  exact SVec.not_nonempty_fermion_iso_unit
    (h1 SVec.fermion SVec.simple_fermion (SVec.mugerCenter_eq_top ▸ trivial))

end Examples

end WittRelationSanity

end TensorCat
