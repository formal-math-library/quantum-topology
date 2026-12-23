/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.SphericalTrace
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.VecSpherical
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.Hopf.FDRepDual

/-!
# Tests for the trace of an additive spherical category

The trace `StateSum.sphericalTrace k X` is tested on its defining property (its multiple of the
identity of the unit object is the left trace, and it is the only such scalar), on the
properties that the source states for the trace of a spherical category (it is also the right
trace, it is cyclic, multiplicative on tensor products, unchanged by passing to the mate on
the dual object, with value one on the identity of the unit object and the dimension on the
identity of an object), and on three families of examples.

* Finite-dimensional vector spaces `FGModuleCat K`: the trace is the trace of linear maps.
* The pointed category `TensorCat.Pointed c` of an abelian group: the trace multiplies the
  scalar of an endomorphism of an object by the scalar of the inverse pivotal isomorphism.  For
  the sign character of `ZMod 2` the object of degree `1` has dimension `-1`.
* The finite-dimensional representations `Hopf.FDRep k A` of a Hopf algebra with a spherical
  element `w`, the main examples of the source: the trace of `θ` is the trace of `w θ`.
-/

namespace StateSum

namespace SphericalTraceSanity

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB

universe w v u

/-! ### The defining property and its consequences -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- The left trace of an endomorphism is its trace times the identity of the unit object. -/
theorem sphericalTrace_smul_id {X : C} (f : X ⟶ X) :
    sphericalTrace k X f • 𝟙 (𝟙_ C) = leftTrace f :=
  (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
    (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C))).apply_symm_apply (leftTrace f)

/-- The trace of an endomorphism is the only scalar whose multiple of the identity of the unit
object is the left trace. -/
theorem sphericalTrace_eq_iff {X : C} (f : X ⟶ X) (a : k) :
    sphericalTrace k X f = a ↔ a • 𝟙 (𝟙_ C) = leftTrace f := by
  constructor
  · rintro rfl
    exact sphericalTrace_smul_id k f
  · intro h
    exact smul_id_injective k
      (id_ne_zero_of_bijective_algebraMap (IsAdditiveSpherical.algebraMap_bijective (k := k)))
      ((sphericalTrace_smul_id k f).trans h.symm)

/-- The trace is the scalar trace of the pivotal structure. -/
theorem sphericalTrace_eq_scalarTrace {X : C} (f : X ⟶ X) :
    sphericalTrace k X f = scalarTrace k f :=
  (sphericalTrace_eq_iff k f _).2
    (endScalar_smul_id_eq (IsAdditiveSpherical.algebraMap_bijective (k := k)) (leftTrace f))

/-- The trace of the identity of an object is the dimension of the object: its multiple of
the identity of the unit object is the dimension of the pivotal structure. -/
theorem sphericalTrace_id_smul_id (X : C) : sphericalTrace k X (𝟙 X) • 𝟙 (𝟙_ C) = dim X :=
  sphericalTrace_smul_id k (𝟙 X)

/-- The trace of the identity of an object is its dimension as a scalar. -/
theorem sphericalTrace_id (X : C) : sphericalTrace k X (𝟙 X) = scalarDim k X :=
  sphericalTrace_eq_scalarTrace k (𝟙 X)

/-- The trace is also the scalar of the right trace: `tr_L = tr_R`. -/
theorem sphericalTrace_smul_id_eq_rightTrace {X : C} (f : X ⟶ X) :
    sphericalTrace k X f • 𝟙 (𝟙_ C) = rightTrace f :=
  (sphericalTrace_smul_id k f).trans (IsSpherical.leftTrace_eq_rightTrace f)

/-- The trace is cyclic: `tr (f ≫ g) = tr (g ≫ f)`, also for morphisms between different
objects. -/
theorem sphericalTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    sphericalTrace k X (f ≫ g) = sphericalTrace k Y (g ≫ f) := by
  rw [sphericalTrace_eq_iff, sphericalTrace_smul_id, leftTrace_comp_comm]

/-- The trace takes the same value on endomorphisms that correspond under an isomorphism of
their objects. -/
theorem sphericalTrace_conj {X Y : C} (e : X ≅ Y) (f : X ⟶ X) :
    sphericalTrace k Y (e.inv ≫ f ≫ e.hom) = sphericalTrace k X f := by
  rw [sphericalTrace_comp_comm, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- The trace of the identity of the unit object is `1`. -/
theorem sphericalTrace_unit : sphericalTrace k (𝟙_ C) (𝟙 (𝟙_ C)) = 1 := by
  rw [sphericalTrace_eq_iff, one_smul]
  exact (Pivotal.RigidDuals.loop_left_unit (fun X : C => pivotalIso X)
    (fun f => pivotalIso_naturality f) (fun X Y => pivotalIso_tensor X Y)).symm

/-- The trace of a tensor product of two endomorphisms is the product of their traces. -/
theorem sphericalTrace_tensorHom {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    sphericalTrace k (X ⊗ Y) (f ⊗ₘ g) = sphericalTrace k X f * sphericalTrace k Y g := by
  have h : ∀ s : 𝟙_ C ⟶ 𝟙_ C,
      leftTrace (f ≫ (ρ_ X).inv ≫ X ◁ s ≫ (ρ_ X).hom) = leftTrace f ≫ s :=
    Pivotal.RigidDuals.loop_left_comp_rightUnitor_conj (fun X : C => pivotalIso X) f
  have h2 : rightTrace (f ⊗ₘ g) =
      rightTrace (f ≫ (ρ_ X).inv ≫ X ◁ rightTrace g ≫ (ρ_ X).hom) :=
    Pivotal.RigidDuals.loop_right_tensorHom (fun X : C => pivotalIso X)
      (fun X Y => pivotalIso_tensor X Y) f g
  have h3 : leftTrace (f ⊗ₘ g) = leftTrace f ≫ leftTrace g := by
    rw [IsSpherical.leftTrace_eq_rightTrace (f ⊗ₘ g), h2,
      ← IsSpherical.leftTrace_eq_rightTrace, h, ← IsSpherical.leftTrace_eq_rightTrace]
  rw [sphericalTrace_eq_iff, h3, ← sphericalTrace_smul_id k f, ← sphericalTrace_smul_id k g,
    Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm]

/-- The trace of the mate of an endomorphism, which is an endomorphism of the dual object, is
the trace of the endomorphism: `tr (f̂) = tr f`. -/
theorem sphericalTrace_rightAdjointMate {X : C} (f : X ⟶ X) :
    sphericalTrace k (Xᘁ : C) (fᘁ) = sphericalTrace k X f := by
  rw [sphericalTrace_eq_iff, sphericalTrace_smul_id, IsSpherical.leftTrace_eq_rightTrace (fᘁ),
    ← leftTrace_eq_rightTrace_rightAdjointMate]

/-- An object and its dual have the same dimension. -/
theorem sphericalTrace_id_rightDual (X : C) :
    sphericalTrace k (Xᘁ : C) (𝟙 (Xᘁ : C)) = sphericalTrace k X (𝟙 X) := by
  rw [← sphericalTrace_rightAdjointMate k (𝟙 X), rightAdjointMate_id]

end General

/-! ### Finite-dimensional vector spaces -/

section Vec

attribute [local instance] fgModuleCat_isAdditiveSpherical

variable {K : Type u} [Field K] [PivotalCategoryB (FGModuleCat.{u} K)]

/-- For finite-dimensional vector spaces, with their pivotal structure, the trace of an
endomorphism is the trace of the linear map. -/
theorem sphericalTrace_vec {V : FGModuleCat.{u} K} (f : V ⟶ V) :
    sphericalTrace K V f = LinearMap.trace K V f.hom.hom := by
  rw [sphericalTrace_eq_iff, fgModuleCat_pivotal_leftTrace]

/-- The trace of the identity of the space `ℚ³` is `3`. -/
theorem sphericalTrace_vec_id_three [PivotalCategoryB (FGModuleCat.{0} ℚ)] :
    sphericalTrace ℚ (FGModuleCat.of ℚ (Fin 3 → ℚ)) (𝟙 _) = 3 := by
  rw [sphericalTrace_vec, FGModuleCat.hom_hom_id, LinearMap.trace_id]
  change ((Module.finrank ℚ (Fin 3 → ℚ) : ℕ) : ℚ) = 3
  rw [Module.finrank_fin_fun]
  norm_num

/-- The trace of a nilpotent endomorphism of the plane `ℚ²`, the map `(x, y) ↦ (y, 0)`, is
`0`, although the endomorphism is not zero: the trace is not injective. -/
theorem sphericalTrace_vec_nilpotent [PivotalCategoryB (FGModuleCat.{0} ℚ)] :
    sphericalTrace ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ))
      (FGModuleCat.ofHom (Matrix.toLin' !![0, 1; 0, 0])) = 0 := by
  rw [sphericalTrace_vec]
  change LinearMap.trace ℚ (Fin 2 → ℚ) (Matrix.toLin' !![0, 1; 0, 0]) = 0
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 2)), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']
  simp [Matrix.trace_fin_two]

end Vec

/-! ### Pointed categories -/

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (c : Bicharacter G k)

/-- For an additive spherical pivotal structure on the pointed category of an abelian group,
the trace multiplies the scalar of an endomorphism of an object by the scalar of the inverse
of the pivotal isomorphism of the object. -/
theorem sphericalTrace_pointed [PivotalCategoryB (Pointed c)] [IsAdditiveSpherical k (Pointed c)]
    (x : Pointed c) (f : x ⟶ x) :
    sphericalTrace k x f = Pointed.scalar (pivotalIso x).inv * Pointed.scalar f := by
  rw [sphericalTrace_eq_iff]
  refine Pointed.hom_ext ?_
  simp [leftTrace]

/-- The pointed category of `ZMod 2` over `ℚ` has an additive spherical pivotal structure, that
of the sign character, for which the trace of the identity of the object of degree `1` is
`-1`: dimensions in a spherical category can be negative. -/
theorem exists_isAdditiveSpherical_sphericalTrace_pointed_eq_neg_one :
    ∃ (P : PivotalCategoryB (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))))
      (h : @IsAdditiveSpherical ℚ _ _ _ _ _ P _ _ _ _),
        @sphericalTrace ℚ _ _ _ _ _ P _ _ _ _ h
          (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) (𝟙 _) = -1 := by
  let P := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
    Pointed.signCharacter Pointed.signCharacter_add
  have h : IsAdditiveSpherical ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) :=
    { toIsSpherical :=
        Pointed.isSpherical_pivotalOfCharacter _ _ Pointed.signCharacter_mul_self
      algebraMap_bijective := Pointed.bijective_algebraMap_end _
      finite_hom := Pointed.finite_hom }
  refine ⟨P, h, ?_⟩
  rw [sphericalTrace_pointed]
  change ((Pointed.signCharacter 1)⁻¹ : ℚˣ) * Pointed.scalar (𝟙 _) = (-1 : ℚ)
  rw [Pointed.signCharacter_one]
  simp

end Pointed

/-! ### Representations of a spherical Hopf algebra -/

section SphericalHopf

open Hopf

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {w : A}

/-- The main examples of the source: the finite-dimensional representations of a Hopf algebra
with a spherical element `w`, with the pivotal structure of `w`, form an additive spherical
category, and the trace of an endomorphism `θ` of a representation is the trace of the linear
map `w θ`. -/
theorem exists_isAdditiveSpherical_sphericalTrace_fdRep (hw : IsSphericalElem k w) :
    ∃ h : @IsAdditiveSpherical k _ (FDRep k A) _ _ _
        (FDRep.pivotalCategory hw.toIsPivotalElem) _ _ _ _,
      ∀ (M : FDRep k A) (θ : M ⟶ M),
        @sphericalTrace k _ _ _ _ _ (FDRep.pivotalCategory hw.toIsPivotalElem) _ _ _ _ h M θ =
          LinearMap.trace k M.V (M.ρ w ∘ₗ θ.1) := by
  let P := FDRep.pivotalCategory (A := A) hw.toIsPivotalElem
  have h : IsAdditiveSpherical k (FDRep k A) :=
    { toIsSpherical := FDRep.isSpherical_of_isSphericalElem hw
      algebraMap_bijective := bijective_algebraMap_end_of_forall_exists_smul FDRep.id_unit_ne_zero
        fun f => ⟨_, (FDRep.unit_end_val f).symm⟩
      finite_hom := fun _ _ => inferInstance }
  refine ⟨h, fun M θ => ?_⟩
  rw [sphericalTrace_eq_iff, FDRep.leftTrace_eq, ← hw.quantumTrace_eq' M.ρ θ.1 θ.2]
  rfl

end SphericalHopf

end SphericalTraceSanity

end StateSum
