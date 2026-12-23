/-
Tests for the pairing of `Hom(A, B)` with `Hom(A*, B*)`.
-/
import Canon.TensorCat.HomPairing
import Canon.TensorCat.SphericalFusion
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.TambaraYamagami.Categorification
import Canon.Lemmas.TensorCat.CharacterLines
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.PivotalCyclic
import Canon.Lemmas.TensorCat.TracePairing
import Canon.Lemmas.TensorCat.VecSpherical
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Tests for the pairing of `Hom(A, B)` with `Hom(A*, B*)`

Every morphism `A* ⟶ B*` is the dual `ψ*` of exactly one morphism `ψ : B ⟶ A`, and the pairing
of `φ` with `ψ*` is the right trace of `ψ ≫ φ`. From this formula:

* the pairing is bilinear when `End 𝟙 = k`;
* in a spherical category it is the left trace of `ψ ≫ φ`, the trace pairing of `ψ` and `φ`
  of Barrett and Westbury;
* in a spherical fusion category over an algebraically closed field it is non-degenerate in
  both variables, as the source states;
* for finite-dimensional vector spaces `(φ, ψ*)` is the trace of the linear map `φ ∘ ψ`, and
  `(id, id)` is the dimension of the space;
* for a Tambara-Yamagami category, a spherical fusion category that is not pointed, with a
  spherical structure in which the simple object `m` has dimension `δ`: `(c, c'*) = c c' δ`
  on `m`, and `(id, id) = 2` for the Klein four-group;
* in a fusion category `(φ, ψ*)`, times the identity of the unit object, is the right trace of
  `ψ ≫ φ`;
* for the graded lines with the sign pivotal structure `(id, id) = -1` at the line of degree
  `1`: the evaluation is that of the pivotal structure;
* for the graded lines with the pivotal structure `n ↦ 2 ^ n`, which is not spherical,
  `(id, id) = 2` at the line of degree `1`, the right trace, while the left trace is `1 / 2`:
  the diagram is closed through `A ⊗ A*`, not through `A* ⊗ A`;
* for finite-dimensional complex vector spaces as a category linear over `ℝ`, where the
  endomorphisms `ℂ` of the unit object are more than the real scalars, `(i • id, id) = 0`, the
  value given when the closed diagram is not a scalar, while `(id, id) = 1`.
-/

namespace TensorCat.HomPairingSanity

open CategoryTheory MonoidalCategory PivotalCategoryB

universe w v u

/-! ### The formula through the right trace -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- Formula. The pairing of `φ : A ⟶ B` with the dual `ψ*` of a morphism `ψ : B ⟶ A` is the
right trace of the endomorphism `ψ ≫ φ` of `B`. -/
theorem homPairing_rightAdjointMate {A B : C} (φ : A ⟶ B) (ψ : B ⟶ A) :
    homPairing k φ (ψᘁ) = endScalar k (rightTrace (ψ ≫ φ)) := by
  unfold homPairing rightTrace
  rw [tensorHom_def', Category.assoc, coevaluation_comp_rightAdjointMate_assoc]
  simp only [comp_whiskerRight, Category.assoc]

omit [Preadditive C] [PivotalCategoryB C] in
/-- Property. Every morphism `A* ⟶ B*` is the dual of a unique morphism `B ⟶ A`, so the formula
above computes every value of the pairing. -/
theorem existsUnique_rightAdjointMate_eq {A B : C} (φ' : (Aᘁ : C) ⟶ (Bᘁ : C)) :
    ∃! ψ : B ⟶ A, ψᘁ = φ' := by
  obtain ⟨ψ, hψ⟩ := rightAdjointMate_surjective φ'
  exact ⟨ψ, hψ, fun ψ' hψ' => rightAdjointMate_injective (hψ'.trans hψ.symm)⟩

/-- Value. The pairing of the identity of `A` with the identity of `A*` is the right dimension
of `A`, the right trace of its identity. -/
theorem homPairing_id (A : C) :
    homPairing k (𝟙 A) (𝟙 (Aᘁ : C)) = endScalar k (rightTrace (𝟙 A)) := by
  have h := homPairing_rightAdjointMate k (𝟙 A) (𝟙 A)
  rwa [rightAdjointMate_id, Category.comp_id] at h

/-- Property. In a spherical category the pairing of `φ` with `ψ*` is the left trace of
`ψ ≫ φ`, read as a scalar: the trace pairing of `ψ` and `φ` of Barrett and Westbury. -/
theorem homPairing_rightAdjointMate_eq_leftTrace [IsSpherical C] {A B : C} (φ : A ⟶ B)
    (ψ : B ⟶ A) : homPairing k φ (ψᘁ) = endScalar k (leftTrace (ψ ≫ φ)) := by
  rw [homPairing_rightAdjointMate, IsSpherical.leftTrace_eq_rightTrace]

end General

/-! ### Bilinearity -/

section Bilinear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

include hunit

omit [MonoidalLinear k C] in
/-- Property. The pairing is additive in the first variable. -/
theorem homPairing_add_left {A B : C} (φ₁ φ₂ : A ⟶ B) (φ' : (Aᘁ : C) ⟶ (Bᘁ : C)) :
    homPairing k (φ₁ + φ₂) φ' = homPairing k φ₁ φ' + homPairing k φ₂ φ' := by
  obtain ⟨ψ, rfl⟩ := rightAdjointMate_surjective φ'
  simp only [homPairing_rightAdjointMate]
  rw [Preadditive.comp_add, rightTrace_add, endScalar_add hunit]

/-- Property. The pairing is homogeneous in the first variable. -/
theorem homPairing_smul_left (a : k) {A B : C} (φ : A ⟶ B) (φ' : (Aᘁ : C) ⟶ (Bᘁ : C)) :
    homPairing k (a • φ) φ' = a * homPairing k φ φ' := by
  obtain ⟨ψ, rfl⟩ := rightAdjointMate_surjective φ'
  simp only [homPairing_rightAdjointMate]
  rw [Linear.comp_smul, rightTrace_smul, endScalar_smul hunit]

omit [MonoidalLinear k C] in
/-- Property. The pairing is additive in the second variable. -/
theorem homPairing_add_right {A B : C} (φ : A ⟶ B) (φ'₁ φ'₂ : (Aᘁ : C) ⟶ (Bᘁ : C)) :
    homPairing k φ (φ'₁ + φ'₂) = homPairing k φ φ'₁ + homPairing k φ φ'₂ := by
  obtain ⟨ψ₁, rfl⟩ := rightAdjointMate_surjective φ'₁
  obtain ⟨ψ₂, rfl⟩ := rightAdjointMate_surjective φ'₂
  rw [← rightAdjointMate_add]
  simp only [homPairing_rightAdjointMate]
  rw [Preadditive.add_comp, rightTrace_add, endScalar_add hunit]

/-- Property. The pairing is homogeneous in the second variable. -/
theorem homPairing_smul_right (a : k) {A B : C} (φ : A ⟶ B) (φ' : (Aᘁ : C) ⟶ (Bᘁ : C)) :
    homPairing k φ (a • φ') = a * homPairing k φ φ' := by
  obtain ⟨ψ, rfl⟩ := rightAdjointMate_surjective φ'
  rw [← rightAdjointMate_smul]
  simp only [homPairing_rightAdjointMate]
  rw [Linear.smul_comp, rightTrace_smul, endScalar_smul hunit]

end Bilinear

/-! ### Non-degeneracy -/

section Nondegenerate

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [IsSphericalFusion k C]

/-- The statement of the source. In a spherical fusion category over an algebraically closed
field the pairing is non-degenerate in the first variable: a non-zero `φ : A ⟶ B` pairs to a
non-zero scalar with some `φ' : A* ⟶ B*`. -/
theorem exists_homPairing_ne_zero_left {A B : C} (φ : A ⟶ B) (hφ : φ ≠ 0) :
    ∃ φ' : (Aᘁ : C) ⟶ (Bᘁ : C), homPairing k φ φ' ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := exists_scalarTrace_comp_ne_zero_right k (inferInstance : IsFusion k C) φ hφ
  refine ⟨ψᘁ, ?_⟩
  rw [homPairing_rightAdjointMate, ← IsSpherical.leftTrace_eq_rightTrace]
  exact hψ

/-- The statement of the source. In a spherical fusion category over an algebraically closed
field the pairing is non-degenerate in the second variable: a non-zero `φ' : A* ⟶ B*` pairs to
a non-zero scalar with some `φ : A ⟶ B`. -/
theorem exists_homPairing_ne_zero_right {A B : C} (φ' : (Aᘁ : C) ⟶ (Bᘁ : C)) (hφ' : φ' ≠ 0) :
    ∃ φ : A ⟶ B, homPairing k φ φ' ≠ 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨ψ, rfl⟩ := rightAdjointMate_surjective φ'
  have hψ : ψ ≠ 0 := by
    rintro rfl
    apply hφ'
    have h := rightAdjointMate_add (0 : B ⟶ A) 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  obtain ⟨φ, hφ⟩ := exists_scalarTrace_comp_ne_zero_left k (inferInstance : IsFusion k C) ψ hψ
  refine ⟨φ, ?_⟩
  rw [homPairing_rightAdjointMate, ← IsSpherical.leftTrace_eq_rightTrace]
  exact hφ

end Nondegenerate

/-! ### Vector spaces -/

section Vec

variable (K : Type u) [Field K] [PivotalCategoryB (FGModuleCat.{u} K)]

/-- Value. For finite-dimensional vector spaces the pairing of `φ : V ⟶ W` with the dual of
`ψ : W ⟶ V` is the trace of the linear map `φ ∘ ψ`. -/
theorem homPairing_fgModuleCat {V W : FGModuleCat.{u} K} (φ : V ⟶ W) (ψ : W ⟶ V) :
    homPairing K φ (ψᘁ) = LinearMap.trace K W (ψ ≫ φ).hom.hom := by
  rw [homPairing_rightAdjointMate, fgModuleCat_pivotal_rightTrace]
  exact endScalar_smul_id K (fgModuleCat_id_unit_ne_zero K) _

/-- Example. For a finite-dimensional vector space `V` the pairing of the identity of `V` with
the identity of its dual is the dimension of `V`. -/
theorem homPairing_id_fgModuleCat (V : FGModuleCat.{u} K) :
    homPairing K (𝟙 V) (𝟙 (Vᘁ : FGModuleCat.{u} K)) = (Module.finrank K V : K) := by
  have h := homPairing_fgModuleCat K (𝟙 V) (𝟙 V)
  rwa [rightAdjointMate_id, Category.comp_id, FGModuleCat.hom_hom_id, LinearMap.trace_id] at h

end Vec

/-! ### Graded lines -/

section Lines

/-- Value. For the graded lines with the sign pivotal structure the pairing of the identities
at the line of degree `1` is `-1`: the evaluation of the pivotal structure carries the sign. -/
theorem homPairing_id_signLines :
    homPairing ℚ (𝟙 (SignLines.obj 1)) (𝟙 ((SignLines.obj 1)ᘁ : SignLines)) = -1 := by
  rw [homPairing_id, SignLines.rightTrace_eq,
    endScalar_smul_id ℚ (id_ne_zero_of_bijective_algebraMap
      (SignLines.bijective_algebraMap_end _))]
  have h1 : SignLines.deg (SignLines.obj 1) = 1 := rfl
  rw [h1, SignLines.scalar_id]
  norm_num

/-- Value. For the graded lines with the pivotal structure `n ↦ 2 ^ n`, which is not spherical,
the pairing of the identities at the line of degree `1` is `2`, the right trace of the
identity; the left trace is `1 / 2`. The diagram is closed through `A ⊗ A*`. -/
theorem homPairing_id_twoPowLines :
    homPairing ℚ (𝟙 (TwoPowLines.obj 1)) (𝟙 ((TwoPowLines.obj 1)ᘁ : TwoPowLines)) = 2 := by
  rw [homPairing_id, TwoPowLines.rightTrace_eq,
    endScalar_smul_id ℚ (id_ne_zero_of_bijective_algebraMap
      (TwoPowLines.bijective_algebraMap_end _))]
  have h1 : TwoPowLines.deg (TwoPowLines.obj 1) = 1 := rfl
  rw [h1, TwoPowLines.scalar_id]
  norm_num

end Lines

/-! ### A Tambara-Yamagami category -/

section TambaraYamagami

open TambaraYamagami

/-- Value in a spherical fusion category that is not pointed. Let `TY(A, χ, τ)` be the
Tambara-Yamagami category of a finite abelian group `A`, with the simple objects `a` of `A` and
the simple object `m`, `m ⊗ m = ⨁ a`.  For every square root `δ` of the order of `A` it has a
structure of spherical fusion category in which the pairing of the endomorphism `c` of `m`
with the dual of the endomorphism `c'` of `m` is `c c' δ`, and the pairing of the endomorphism
`c` of `a` with the dual of the endomorphism `c'` of `a` is `c c'`. -/
theorem exists_homPairing_tambaraYamagami {k : Type v} [Field k] {A : Type u} [CommGroup A]
    [Fintype A] [DecidableEq A] (d : Datum k A) (δ : k) (hδ : δ ^ 2 = (Fintype.card A : k)) :
    ∃ (_ : RightRigidCategory (TY d).1) (_ : PivotalCategoryB (TY d).1)
      (_ : IsSphericalFusion k (TY d).1),
      (∀ c c' : k, homPairing k (c • 𝟙 ((realization d).X none))
        ((c' • 𝟙 ((realization d).X none))ᘁ) = c * c' * δ) ∧
      ∀ (a : A) (c c' : k), homPairing k (c • 𝟙 ((realization d).X (some a)))
        ((c' • 𝟙 ((realization d).X (some a)))ᘁ) = c * c' := by
  obtain ⟨hR, hP, hS, ha, hm⟩ := exists_isSpherical_dim_TY d δ hδ
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ (TY d).1))) := (isFusion d).unit_end
  have hne : 𝟙 (𝟙_ (TY d).1) ≠ 0 := id_ne_zero_of_bijective_algebraMap hunit
  have key : ∀ (X : (TY d).1) (c c' : k), homPairing k (c • 𝟙 X) ((c' • 𝟙 X)ᘁ) =
      endScalar k ((c * c') • PivotalCategoryB.dim X) := by
    intro X c c'
    rw [homPairing_rightAdjointMate, ← IsSpherical.leftTrace_eq_rightTrace, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, smul_smul, mul_comm c' c, leftTrace_smul]
    rfl
  refine ⟨hR, hP, { toIsFusion := isFusion d, toIsSpherical := hS }, fun c c' => ?_,
    fun a c c' => ?_⟩
  · rw [key, hm, smul_smul, endScalar_smul_id k hne]
  · rw [key, ha, endScalar_smul_id k hne]

/-- Value. In the Tambara-Yamagami category of the Klein four-group over the rational numbers,
with a structure of spherical fusion category in which `m` has dimension `2`, the pairing of
the identity of `m` with the identity of its dual is `2`. -/
theorem exists_homPairing_tambaraYamagami_klein :
    ∃ (_ : RightRigidCategory (TY (kleinDatum (k := ℚ) two_ne_zero)).1)
      (_ : PivotalCategoryB (TY (kleinDatum (k := ℚ) two_ne_zero)).1)
      (_ : IsSphericalFusion ℚ (TY (kleinDatum (k := ℚ) two_ne_zero)).1),
      homPairing ℚ (𝟙 ((realization (kleinDatum (k := ℚ) two_ne_zero)).X none))
        (𝟙 (((realization (kleinDatum (k := ℚ) two_ne_zero)).X none)ᘁ)) = 2 := by
  have h4 : ((2 : ℚ)) ^ 2 = (Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) : ℚ) := by
    have h : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by decide
    rw [h]
    norm_num
  obtain ⟨hR, hP, hS, hm, -⟩ :=
    exists_homPairing_tambaraYamagami (kleinDatum (k := ℚ) two_ne_zero) 2 h4
  refine ⟨hR, hP, hS, ?_⟩
  have h1 := hm 1 1
  rwa [one_smul, rightAdjointMate_id, one_mul, one_mul] at h1

end TambaraYamagami

/-! ### The pairing as an endomorphism of the unit object -/

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- The setting of the source. In a fusion category the pairing of `φ` with a morphism `φ'`
between the duals, times the identity of the unit object, is the right trace of `ψ ≫ φ` itself,
an endomorphism of the unit object, where `φ'` is the dual of `ψ`: the default value of the
scalar is not used there. -/
theorem homPairing_smul_id_of_isFusion [IsFusion k C] {A B : C} (φ : A ⟶ B)
    (φ' : (Aᘁ : C) ⟶ (Bᘁ : C)) :
    ∃ ψ : B ⟶ A, ψᘁ = φ' ∧ homPairing k φ φ' • 𝟙 (𝟙_ C) = rightTrace (ψ ≫ φ) := by
  obtain ⟨ψ, rfl⟩ := rightAdjointMate_surjective φ'
  refine ⟨ψ, rfl, ?_⟩
  rw [homPairing_rightAdjointMate]
  exact endScalar_smul_id_eq IsFusion.unit_end _

end Fusion

/-! ### The default -/

section Default

variable [PivotalCategoryB (FGModuleCat.{0} ℂ)]

/-- The default. Finite-dimensional complex vector spaces form a pivotal category that is also
linear over the real numbers, and there the endomorphisms `ℂ` of the unit object are more than
the real scalars. The closed diagram of `i • 𝟙` and the identity is `i` times the identity of
the unit object: over `ℂ` the pairing is `i`; over `ℝ`, where `i` times the identity is not a
real multiple of the identity, the pairing is `0`, while the pairing of the identities is
still `1`. -/
theorem homPairing_fgModuleCat_complex_real :
    homPairing ℂ (Complex.I • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) (𝟙 ((𝟙_ (FGModuleCat.{0} ℂ))ᘁ)) =
      Complex.I ∧
    homPairing ℝ (Complex.I • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) (𝟙 ((𝟙_ (FGModuleCat.{0} ℂ))ᘁ)) =
      0 ∧
    homPairing ℝ (𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) (𝟙 ((𝟙_ (FGModuleCat.{0} ℂ))ᘁ)) = 1 := by
  have hr : rightTrace (Complex.I • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) =
      Complex.I • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) := by
    rw [fgModuleCat_pivotal_rightTrace]
    congr 1
    have h1 : (Complex.I • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ))).hom.hom =
        Complex.I • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := rfl
    rw [h1]
    change LinearMap.trace ℂ ℂ (Complex.I • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) = Complex.I
    rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
  have hr1 : rightTrace (𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) = 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) := by
    rw [fgModuleCat_pivotal_rightTrace, FGModuleCat.hom_hom_id, LinearMap.trace_id]
    change ((Module.finrank ℂ ℂ : ℕ) : ℂ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) = _
    rw [Module.finrank_self, Nat.cast_one, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · have h := homPairing_rightAdjointMate ℂ (Complex.I • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)))
      (𝟙 (𝟙_ (FGModuleCat.{0} ℂ)))
    rw [rightAdjointMate_id, Category.id_comp, hr] at h
    rw [h]
    exact endScalar_smul_id ℂ (fgModuleCat_id_unit_ne_zero ℂ) _
  · have h := homPairing_rightAdjointMate ℝ (Complex.I • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)))
      (𝟙 (𝟙_ (FGModuleCat.{0} ℂ)))
    rw [rightAdjointMate_id, Category.id_comp, hr] at h
    rw [h]
    unfold endScalar
    rw [dif_neg]
    rintro ⟨a, ha, -⟩
    -- a real multiple of the identity is the multiple by the same complex number
    have ha' : (a : ℂ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) = Complex.I • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) :=
      ha
    have h2 := smul_id_injective ℂ (fgModuleCat_id_unit_ne_zero ℂ) ha'
    have h3 := congrArg Complex.im h2
    simp at h3
  · rw [homPairing_id, hr1]
    exact endScalar_id ℝ (fgModuleCat_id_unit_ne_zero ℂ)

end Default

end TensorCat.HomPairingSanity
