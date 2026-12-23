import Canon.Published.WittGroup.BraidedClass
import Canon.TensorCat.FusionCenter.Sanity
import Canon.TensorCat.WittGroup.Sanity

/-!
# Tests for the monoid of non-degenerate braided fusion categories

* Every element of the monoid is a class, and a category is a Deligne product of `C` and `D`
  exactly when its class is the product of the classes of `C` and `D`.
* The Frobenius–Perron dimension is a homomorphism to the real numbers, and the neutral element is
  the only invertible element: the monoid is not a group.
* The Drinfeld centres: the class of `C` is one exactly when `C` is a centre, and the product of
  the classes of `C` and of `C` with the reversed braiding always is one.
* The Witt group is the quotient of the monoid by the submonoid of the Drinfeld centres.
* Examples: the toric code is a centre whose class is not neutral; the Fibonacci category is no
  centre; the semion category and its reverse, which have the same tensor category, have different
  classes.
-/

namespace Published.WittGroup.BraidedClassSanity

open CategoryTheory TensorCat TensorCat.NondegenerateBraidedFusionCat TensorCat.WittGroupSanity

universe w v

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  Published.WittGroup.isFusion_obj

/-- Every element is the class of a category. -/
theorem exists_braidedClass_eq {k : Type w} [Field k] (a : BraidedClass.{w, v} k) :
    ∃ C, braidedClass C = a :=
  Quotient.exists_rep a

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]

/-- The neutral element is the class of the category of finite-dimensional vector spaces. -/
theorem braidedClass_vec : braidedClass (vec k) = 1 := rfl

/-- The class of `P` is the product of the classes of `C` and `D` exactly when `P` is a Deligne
product of `C` and `D`. -/
theorem braidedClass_mul_eq_iff {C D P : NondegenerateBraidedFusionCat.{v, v} k} :
    braidedClass C * braidedClass D = braidedClass P ↔ IsProduct C D P := by
  refine ⟨fun h => ?_, braidedClass_mul⟩
  obtain ⟨Q, hQ⟩ := exists_isProduct C D
  rw [braidedClass_mul hQ, braidedClass_eq_iff] at h
  obtain ⟨T, _, hT, hb⟩ := hQ
  exact exists_isDeligneProduct_isProdBraided_of_isBraidedEquivalent k hT hb (.refl k _)
    (.refl k _) h

/-- The Frobenius–Perron dimension is a homomorphism from the monoid to the real numbers. -/
theorem exists_hom_FPdimCat :
    ∃ φ : BraidedClass.{v, v} k →* ℝ, ∀ C, φ (braidedClass C) = FPdimCat k C.Obj :=
  ⟨{ toFun := Quotient.lift (fun C => FPdimCat k C.Obj) fun C D h =>
        FPdimCat_eq_of_isTensorEquivalent k h.isTensorEquivalent
     map_one' := FrobeniusPerron.FPdimCat_fgModuleCat k
     map_mul' := by
        rintro ⟨C⟩ ⟨D⟩
        obtain ⟨T, _, hT, -⟩ := (exists_isProduct C D).choose_spec
        exact hT.FPdimCat_eq_mul }, fun _ => rfl⟩

/-- Only the neutral element of the monoid is invertible, so the monoid is not a group. -/
theorem isUnit_iff (a : BraidedClass.{v, v} k) : IsUnit a ↔ a = 1 := by
  refine ⟨fun ⟨u, hu⟩ => ?_, fun h => h ▸ isUnit_one⟩
  obtain ⟨φ, hφ⟩ := exists_hom_FPdimCat (k := k)
  have hle (b : BraidedClass.{v, v} k) : 1 ≤ φ b := by
    obtain ⟨C, rfl⟩ := exists_braidedClass_eq b
    exact (one_le_FPdimCat_of_isFusion k C.Obj).trans_eq (hφ C).symm
  obtain ⟨C, rfl⟩ := exists_braidedClass_eq a
  have h1 : FPdimCat k C.Obj = 1 := by
    have h := hle ↑u⁻¹
    have h' := hle ↑u
    have h2 : φ ↑u * φ ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rw [← hφ, ← hu]
    nlinarith
  have := IsLocallyFinite.hasFiniteBiproducts k C.Obj
  have := IsMultitensor.monoidalPreadditiveB k (C := C.Obj)
  have := IsMultitensor.monoidalLinear (k := k) (C := C.Obj)
  exact braidedClass_eq_iff.2 (isBraidedEquivalent_fgModuleCat_of_unit IsFusion.unit_end
    (exists_sum_comp_eq_id_of_FPdimCat_eq_one k h1))

/-- The class of `C` is the class of a Drinfeld centre exactly when `C` is one. -/
theorem braidedClass_mem_drinfeldCenters_iff (C : NondegenerateBraidedFusionCat.{v, v} k) :
    braidedClass C ∈ drinfeldCenters k ↔ IsFusionCenter k C.Obj := by
  refine ⟨fun ⟨Z, hZ, h⟩ => ?_, fun h => ⟨C, h, rfl⟩⟩
  exact FusionCenterSanity.isFusionCenter_of_isBraidedEquivalent (braidedClass_eq_iff.1 h).symm hZ

/-- The product of the classes of `C` and of `C` with the reversed braiding is the class of a
Drinfeld centre, that of the centre of `C`. -/
theorem braidedClass_mul_reverse_mem (C : NondegenerateBraidedFusionCat.{v, v} k) :
    braidedClass C * braidedClass (WittGroupSanity.reverse C) ∈ drinfeldCenters k := by
  have := IsMultitensor.monoidalPreadditiveB k (C := C.Obj)
  have := IsMultitensor.monoidalLinear (k := k) (C := C.Obj)
  let _ : RigidCategory C.Obj := IsMultitensor.rigidCategory k C.Obj
  have hZ : IsFusion k (DrinfeldCenter C.Obj) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hP : IsProduct C (WittGroupSanity.reverse C) (center C.Obj) :=
    ⟨(DrinfeldCenter.ofBraided C.Obj).prod (DrinfeldCenter.ofReverseBraided C.Obj) ⋙
      MonoidalCategory.tensor (DrinfeldCenter C.Obj),
      (inferInstance : ((DrinfeldCenter.ofBraided C.Obj).prod
        (DrinfeldCenter.ofReverseBraided C.Obj) ⋙
          MonoidalCategory.tensor (DrinfeldCenter C.Obj)).Monoidal),
      DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided_of_hasTrivialMugerCenter
        (Published.WittGroup.hasTrivialMugerCenter_obj C),
      DrinfeldCenter.isProdBraided_ofBraided_ofReverseBraided⟩
  rw [braidedClass_mul hP, braidedClass_mem_drinfeldCenters_iff]
  exact FusionCenterSanity.isFusionCenter_drinfeldCenter C.Obj

/-- A Deligne product of `C` with the Drinfeld centre of a fusion category is a non-degenerate
braided fusion category, whose class is that of `C` times the class of a Drinfeld centre. -/
theorem exists_braidedClass_mul_eq (C : NondegenerateBraidedFusionCat.{v, v} k)
    {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
    [BraidedCategory P] (h : IsProductWithCenter k C.Obj P) :
    ∃ Q : NondegenerateBraidedFusionCat.{v, v} k, IsBraidedEquivalent k P Q.Obj ∧
      ∃ z ∈ drinfeldCenters k, braidedClass C * z = braidedClass Q := by
  obtain ⟨A, _, _, _, _, _, _, hA, pA, lA, hI, T, _, hT, hb⟩ := h
  obtain rfl := hI.preadditive_eq
  obtain rfl := hI.linear_eq
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have hZ : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hP : IsFusion k P := hT.isFusion
  let _ : RigidCategory P := IsMultitensor.rigidCategory k P
  let Z : NondegenerateBraidedFusionCat.{v, v} k := center A
  let Q : NondegenerateBraidedFusionCat.{v, v} k := ofCat P
    (hasTrivialMugerCenter_of_isDeligneProduct hT hb
      (Published.WittGroup.hasTrivialMugerCenter_obj C)
      (Published.WittGroup.hasTrivialMugerCenter_obj Z))
  exact ⟨Q, .refl k P, braidedClass Z, (braidedClass_mem_drinfeldCenters_iff Z).2
    (FusionCenterSanity.isFusionCenter_drinfeldCenter A), braidedClass_mul ⟨T, _, hT, hb⟩⟩

/-- The Witt group is the quotient of the monoid by the submonoid of the Drinfeld centres: the
classes map onto the Witt classes by a homomorphism under which two elements have the same image
exactly when they become equal after multiplication by classes of Drinfeld centres. -/
theorem exists_hom_wittGroup :
    ∃ π : BraidedClass.{v, v} k →* WittGroup.{v, v} k, (∀ C, π (braidedClass C) = cls C) ∧
      Function.Surjective π ∧ ∀ a b, π a = π b ↔
        ∃ z ∈ drinfeldCenters k, ∃ w ∈ drinfeldCenters k, a * z = b * w := by
  let π : BraidedClass.{v, v} k →* WittGroup.{v, v} k :=
    { toFun := Quotient.lift cls fun C D h => cls_eq_of_isBraidedEquivalent h
      map_one' := cls_vec k
      map_mul' := by
        rintro ⟨C⟩ ⟨D⟩
        exact cls_eq_mul_of_isProduct (exists_isProduct C D).choose_spec }
  have hπ (C : NondegenerateBraidedFusionCat.{v, v} k) : π (braidedClass C) = cls C := rfl
  have h1 {z : BraidedClass.{v, v} k} (hz : z ∈ drinfeldCenters k) : π z = 1 := by
    obtain ⟨Z, hZ, rfl⟩ := hz
    exact cls_eq_one_of_isCenter ((FusionCenterSanity.isFusionCenter_iff_isCenter Z).1 hZ)
  refine ⟨π, hπ, fun x => ?_, fun a b => ⟨fun h => ?_, fun ⟨z, hz, w, hw, h⟩ => ?_⟩⟩
  · obtain ⟨C, hC⟩ := WittClassSanity.exists_wittClass_eq x
    exact ⟨braidedClass C, hC⟩
  · obtain ⟨C, rfl⟩ := exists_braidedClass_eq a
    obtain ⟨D, rfl⟩ := exists_braidedClass_eq b
    obtain ⟨-, -, P, _, _, _, _, _, _, _, Q, _, _, _, _, _, _, _, hP, hQ, hPQ⟩ :=
      WittClassSanity.wittClass_eq_iff.1 h
    obtain ⟨P', hP', z, hz, hCz⟩ := exists_braidedClass_mul_eq C hP
    obtain ⟨Q', hQ', w, hw, hDw⟩ := exists_braidedClass_mul_eq D hQ
    exact ⟨z, hz, w, hw, hCz.trans ((braidedClass_eq_iff.2
      ((hP'.symm.trans hPQ).trans hQ')).trans hDw.symm)⟩
  · have h2 := congrArg π h
    rwa [map_mul, map_mul, h1 hz, h1 hw, mul_one, mul_one] at h2

/-- The toric code is the Drinfeld centre of a fusion category, and its class is not neutral. -/
theorem braidedClass_toricCode :
    braidedClass toricCode ∈ drinfeldCenters ℂ ∧ braidedClass toricCode ≠ 1 :=
  ⟨(braidedClass_mem_drinfeldCenters_iff _).2 FusionCenterSanity.isFusionCenter_toricCode.1,
    fun h => cls_toricCode.2 (braidedClass_eq_iff.1 h)⟩

/-- The class of the Fibonacci category is not the class of a Drinfeld centre. -/
theorem braidedClass_fib : braidedClass fib ∉ drinfeldCenters ℂ := fun h =>
  FusionCenterSanity.not_isFusionCenter_fib ((braidedClass_mem_drinfeldCenters_iff _).1 h)

open groupCohomology in
/-- The semion category, the complex vector spaces graded by the group with two elements with the
braiding `i` of the generator with itself. -/
noncomputable def semion : NondegenerateBraidedFusionCat.{0, 0} ℂ :=
  haveI : IsFusion ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) := VecG.isFusion
  ofCat (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) VecG.hasTrivialMugerCenter_semion

/-- The semion category and its reverse are the same tensor category and are not related: the
relation takes the braiding into account. -/
theorem not_braidedSetoid_semion_reverse :
    IsTensorEquivalent ℂ semion.Obj (WittGroupSanity.reverse semion).Obj ∧
      ¬ (braidedSetoid ℂ).r semion (WittGroupSanity.reverse semion) := by
  refine ⟨IsTensorEquivalent.refl ℂ semion.Obj, fun h => WittClassSanity.wittClass_semion_ne_inv ?_⟩
  exact (cls_eq_of_isBraidedEquivalent h).trans (WittClassSanity.wittClass_reverse_eq_inv semion)

/-- Two categories that are braided equivalent to a third one are related. -/
theorem braidedSetoid_of_isBraidedEquivalent {k : Type w} [Field k]
    {C D E : NondegenerateBraidedFusionCat.{w, v} k} (h : IsBraidedEquivalent k C.Obj E.Obj)
    (h' : IsBraidedEquivalent k D.Obj E.Obj) : (braidedSetoid k).r C D :=
  h.trans h'.symm

end Published.WittGroup.BraidedClassSanity
