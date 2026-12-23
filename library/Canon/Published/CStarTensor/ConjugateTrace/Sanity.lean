import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.Lemmas.TensorCat.VecG.CStarPositive
import Canon.Lemmas.TensorCat.VecG.Tensor
import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.Published.CStarTensor.ConjugateTrace
import Canon.TensorCat.VecG.Pivotal

/-!
# Tests for the two traces of a solution of the conjugate equations

Examples: on a graded vector space with the dual basis both traces are the trace of a matrix.
Non-example: a solution for the plane whose left and right traces differ, and whose left trace
takes different values on `f ∘ g` and `g ∘ f`.
Properties: exact pairings are the solutions of the conjugate equations; both traces are positive
and faithful and respect the dagger; they change with the solution by an automorphism of the
object and its inverse; they are additive on orthogonal sums, and agree for standard solutions.
-/

noncomputable section

namespace Published.CStarTensor.ConjugateTraceSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

open scoped ComplexOrder

section Pairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {X Y Z : C}

/-- A morphism out of `X` is zero if its composite with the coevaluation is. -/
theorem eq_zero_of_coevaluation_comp (P : ExactPairing X Y) {f : X ⟶ Z}
    (h : P.coevaluation' ≫ f ▷ Y = 0) : f = 0 := by
  have key : 𝟙 _ ⊗≫ (η_ X Y ≫ f ▷ Y) ▷ X ⊗≫ Z ◁ ε_ X Y ⊗≫ 𝟙 _ = f := by
    calc
      _ = 𝟙 _ ⊗≫ η_ X Y ▷ X ⊗≫ (f ▷ (Y ⊗ X) ≫ Z ◁ ε_ X Y) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ η_ X Y ▷ X ⊗≫ (X ◁ ε_ X Y ≫ f ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ⊗≫ f := by monoidal
      _ = f := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [← key]
  change 𝟙 _ ⊗≫ (P.coevaluation' ≫ f ▷ Y) ▷ X ⊗≫ Z ◁ ε_ X Y ⊗≫ 𝟙 _ = 0
  rw [h]
  simp [monoidalComp]

/-- A morphism to `X` is zero if its composite with the evaluation is. -/
theorem eq_zero_of_comp_evaluation (P : ExactPairing X Y) {f : Z ⟶ X}
    (h : Y ◁ f ≫ P.evaluation' = 0) : f = 0 := by
  have key : 𝟙 _ ⊗≫ η_ X Y ▷ Z ⊗≫ X ◁ (Y ◁ f ≫ ε_ X Y) ⊗≫ 𝟙 _ = f := by
    calc
      _ = 𝟙 _ ⊗≫ (η_ X Y ▷ Z ≫ (X ⊗ Y) ◁ f) ⊗≫ X ◁ ε_ X Y ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ f ≫ η_ X Y ▷ X) ⊗≫ X ◁ ε_ X Y ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = f ⊗≫ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ⊗≫ 𝟙 _ := by monoidal
      _ = f := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [← key]
  change 𝟙 _ ⊗≫ η_ X Y ▷ Z ⊗≫ X ◁ (Y ◁ f ≫ P.evaluation') ⊗≫ 𝟙 _ = 0
  rw [h]
  simp [monoidalComp]

end Pairing

section Dagger

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- The scalar of an adjoint is the conjugate scalar. -/
theorem endScalar_dagger {X : C} (hX : Function.Bijective (algebraMap ℂ (End X))) (c : X ⟶ X) :
    endScalar ℂ (dagger c) = star (endScalar ℂ c) := by
  have h := endScalar_smul_id_eq hX c
  conv_lhs => rw [← h, dagger.map_smulₛₗ, DaggerCategory.dagger_id]
  exact endScalar_smul_id ℂ (id_ne_zero_of_bijective_algebraMap hX) _

/-- For an object `X` with `End X = ℂ` and `g : X ⟶ Z` not zero, the scalar of `g† ∘ g` is
positive. -/
theorem endScalar_comp_dagger_pos [IsCStarCategory C] {X Z : C}
    (hX : Function.Bijective (algebraMap ℂ (End X))) {g : X ⟶ Z} (hg : g ≠ 0) :
    0 < endScalar ℂ (g ≫ dagger g) := by
  obtain ⟨h, hh⟩ := IsCStarCategory.cstarPositive (C := C) g
  have hne : endScalar ℂ h ≠ 0 := fun h0 => by
    rw [(endScalar_eq_zero_iff hX h).1 h0, Limits.zero_comp] at hh
    exact hg (by
      have := IsCStarCategory.eq_zero_of_dagger_comp_self C (dagger g) (by rwa [dagger_dagger])
      rw [← dagger_dagger g, this, map_zero])
  rw [hh, endScalar_comp hX, endScalar_dagger hX]
  exact mul_star_self_pos (.of_ne_zero hne)

end Dagger

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsCStarTensorCategory C]

/-- The dagger commutes with whiskering on the left. -/
theorem dagger_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) : dagger (X ◁ f) = X ◁ dagger f := by
  rw [← id_tensorHom, IsCStarTensorCategory.dagger_tensorHom, DaggerCategory.dagger_id,
    id_tensorHom]

/-- The dagger commutes with whiskering on the right. -/
theorem dagger_whiskerRight {Y Z : C} (f : Y ⟶ Z) (X : C) : dagger (f ▷ X) = dagger f ▷ X := by
  rw [← tensorHom_id, IsCStarTensorCategory.dagger_tensorHom, DaggerCategory.dagger_id,
    tensorHom_id]

/-- Exact pairings are the solutions of the conjugate equations: `r` and `r̄` come from an exact
pairing exactly when `(r̄† ⊗ 1) ∘ (1 ⊗ r) = 1` and `(r† ⊗ 1) ∘ (1 ⊗ r̄) = 1`. -/
theorem exists_exactPairing_iff {X Y : C} (r : 𝟙_ C ⟶ Y ⊗ X) (rbar : 𝟙_ C ⟶ X ⊗ Y) :
    (∃ P : ExactPairing X Y, dagger P.evaluation' = r ∧ P.coevaluation' = rbar) ↔
      X ◁ r ≫ (α_ X Y X).inv ≫ dagger rbar ▷ X = (ρ_ X).hom ≫ (λ_ X).inv ∧
        Y ◁ rbar ≫ (α_ Y X Y).inv ≫ dagger r ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv := by
  have key : ∀ (r : 𝟙_ C ⟶ Y ⊗ X) (rbar : 𝟙_ C ⟶ X ⊗ Y),
      dagger (rbar ▷ X ≫ (α_ X Y X).hom ≫ X ◁ dagger r) =
        X ◁ r ≫ (α_ X Y X).inv ≫ dagger rbar ▷ X := by
    intro r rbar
    rw [dagger_comp, dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_dagger,
      IsCStarTensorCategory.dagger_associator, Category.assoc]
  have hunitors : dagger ((λ_ X).hom ≫ (ρ_ X).inv) = (ρ_ X).hom ≫ (λ_ X).inv := by
    rw [dagger_comp, IsCStarTensorCategory.dagger_leftUnitor,
      ← IsCStarTensorCategory.dagger_rightUnitor, dagger_dagger]
  constructor
  · rintro ⟨P, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← key, dagger_dagger, P.evaluation_coevaluation', hunitors]
    · rw [dagger_dagger, P.coevaluation_evaluation']
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨rbar, dagger r, h₂, ?_⟩, dagger_dagger r, rfl⟩
    rw [← dagger_dagger (rbar ▷ X ≫ _), key, h₁, ← hunitors, dagger_dagger]

variable (hunit : Function.Bijective (algebraMap ℂ (End (𝟙_ C)))) {X Y : C}
  (P : ExactPairing X Y)

/-- The left trace of `f†` is the conjugate of the left trace of `f`. -/
theorem leftTrace_dagger (f : X ⟶ X) :
    leftTrace hunit P (dagger f) = star (leftTrace hunit P f) := by
  change endScalar ℂ _ = star (endScalar ℂ _)
  rw [← endScalar_dagger hunit, dagger_comp, dagger_comp, dagger_dagger, dagger_whiskerLeft,
    Category.assoc]

/-- The right trace of `f†` is the conjugate of the right trace of `f`. -/
theorem rightTrace_dagger (f : X ⟶ X) :
    rightTrace hunit P (dagger f) = star (rightTrace hunit P f) := by
  change endScalar ℂ _ = star (endScalar ℂ _)
  rw [← endScalar_dagger hunit, dagger_comp, dagger_comp, dagger_dagger, dagger_whiskerRight,
    Category.assoc]

/-- The left trace is positive and faithful: it is positive on `f† ∘ f` for `f ≠ 0`. -/
theorem leftTrace_pos {Z : C} {f : X ⟶ Z} (hf : f ≠ 0) :
    0 < leftTrace hunit P (f ≫ dagger f) := by
  have := IsCStarTensorCategory.monoidalPreadditive (C := C)
  have hg : dagger P.evaluation' ≫ Y ◁ f ≠ 0 := fun h => hf <| by
    have h' := congrArg dagger h
    rw [dagger_comp, dagger_dagger, dagger_whiskerLeft, map_zero] at h'
    rw [← dagger_dagger f, eq_zero_of_comp_evaluation P h', map_zero]
  have h := endScalar_comp_dagger_pos hunit hg
  rw [dagger_comp, dagger_dagger, dagger_whiskerLeft, Category.assoc,
    ← whiskerLeft_comp_assoc] at h
  exact h

/-- The right trace is positive and faithful: it is positive on `f† ∘ f` for `f ≠ 0`. -/
theorem rightTrace_pos {Z : C} {f : X ⟶ Z} (hf : f ≠ 0) :
    0 < rightTrace hunit P (f ≫ dagger f) := by
  have := IsCStarTensorCategory.monoidalPreadditive (C := C)
  have h := endScalar_comp_dagger_pos hunit fun h => hf (eq_zero_of_coevaluation_comp P h)
  rw [dagger_comp, dagger_whiskerRight, Category.assoc, ← comp_whiskerRight_assoc] at h
  exact h

/-- When the solution is changed by an automorphism `i` of `X`, the left trace is composed with
`f ↦ i ∘ f ∘ i†`. -/
theorem leftTrace_congrLeft (i : X ≅ X) (f : X ⟶ X) :
    leftTrace hunit (exactPairingCongrLeft i : ExactPairing X Y) f =
      leftTrace hunit P (dagger i.hom ≫ f ≫ i.hom) := by
  change endScalar ℂ (dagger (Y ◁ i.hom ≫ P.evaluation') ≫ Y ◁ f ≫ Y ◁ i.hom ≫ P.evaluation') =
    endScalar ℂ (dagger P.evaluation' ≫ Y ◁ (dagger i.hom ≫ f ≫ i.hom) ≫ P.evaluation')
  simp only [dagger_comp, dagger_whiskerLeft, whiskerLeft_comp, Category.assoc]

/-- When the solution is changed by an automorphism `i` of `X`, the right trace is composed with
`f ↦ (i⁻¹)† ∘ f ∘ i⁻¹`. -/
theorem rightTrace_congrLeft (i : X ≅ X) (f : X ⟶ X) :
    rightTrace hunit (exactPairingCongrLeft i : ExactPairing X Y) f =
      rightTrace hunit P (i.inv ≫ f ≫ dagger i.inv) := by
  change endScalar ℂ ((P.coevaluation' ≫ i.inv ▷ Y) ≫ f ▷ Y ≫
      dagger (P.coevaluation' ≫ i.inv ▷ Y)) =
    endScalar ℂ (P.coevaluation' ≫ (i.inv ≫ f ≫ dagger i.inv) ▷ Y ≫ dagger P.coevaluation')
  simp only [dagger_comp, dagger_whiskerRight, comp_whiskerRight, Category.assoc]

/-- If the solution is the sum of solutions for orthogonal summands, the left trace is the sum of
their left traces. -/
theorem leftTrace_eq_sum {n : ℕ} {S T : Fin n → C} (Q : ∀ i, ExactPairing (S i) (T i))
    (w : ∀ i, S i ⟶ X) (v : ∀ i, T i ⟶ Y) (hv : ∀ i, v i ≫ dagger (v i) = 𝟙 (T i))
    (hv' : ∀ i j, i ≠ j → v i ≫ dagger (v j) = 0)
    (hP : dagger P.evaluation' = ∑ i, dagger (Q i).evaluation' ≫ (v i ⊗ₘ w i)) (f : X ⟶ X) :
    leftTrace hunit P f = ∑ i, leftTrace hunit (Q i) (w i ≫ f ≫ dagger (w i)) := by
  have := IsCStarTensorCategory.monoidalPreadditive (C := C)
  have he : P.evaluation' = ∑ i, (dagger (v i) ⊗ₘ dagger (w i)) ≫ (Q i).evaluation' := by
    rw [← dagger_dagger P.evaluation', hP, map_sum]
    simp only [dagger_comp, dagger_dagger, IsCStarTensorCategory.dagger_tensorHom]
  have hterm : ∀ i j, (dagger (Q i).evaluation' ≫ (v i ⊗ₘ w i)) ≫ Y ◁ f ≫
      (dagger (v j) ⊗ₘ dagger (w j)) ≫ (Q j).evaluation' =
        dagger (Q i).evaluation' ≫ ((v i ≫ dagger (v j)) ⊗ₘ (w i ≫ f ≫ dagger (w j))) ≫
          (Q j).evaluation' := fun i j => by
    simp only [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  change endScalar ℂ (dagger P.evaluation' ≫ Y ◁ f ≫ P.evaluation') = ∑ i, endScalar ℂ _
  rw [← endScalar_sum hunit, hP, he, Preadditive.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [hterm, hv, id_tensorHom]
  · intro j _ hj
    rw [hterm, hv' i j hj.symm, MonoidalPreadditive.zero_tensor, Limits.zero_comp,
      Limits.comp_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- If the solution is the sum of solutions for orthogonal summands, the right trace is the sum of
their right traces. -/
theorem rightTrace_eq_sum {n : ℕ} {S T : Fin n → C} (Q : ∀ i, ExactPairing (S i) (T i))
    (w : ∀ i, S i ⟶ X) (v : ∀ i, T i ⟶ Y) (hv : ∀ i, v i ≫ dagger (v i) = 𝟙 (T i))
    (hv' : ∀ i j, i ≠ j → v i ≫ dagger (v j) = 0)
    (hP : P.coevaluation' = ∑ i, (Q i).coevaluation' ≫ (w i ⊗ₘ v i)) (f : X ⟶ X) :
    rightTrace hunit P f = ∑ i, rightTrace hunit (Q i) (w i ≫ f ≫ dagger (w i)) := by
  have := IsCStarTensorCategory.monoidalPreadditive (C := C)
  have he : dagger P.coevaluation' =
      ∑ i, (dagger (w i) ⊗ₘ dagger (v i)) ≫ dagger (Q i).coevaluation' := by
    rw [hP, map_sum]
    simp only [dagger_comp, IsCStarTensorCategory.dagger_tensorHom]
  have hterm : ∀ i j, ((Q i).coevaluation' ≫ (w i ⊗ₘ v i)) ≫ f ▷ Y ≫
      (dagger (w j) ⊗ₘ dagger (v j)) ≫ dagger (Q j).coevaluation' =
        (Q i).coevaluation' ≫ ((w i ≫ f ≫ dagger (w j)) ⊗ₘ (v i ≫ dagger (v j))) ≫
          dagger (Q j).coevaluation' := fun i j => by
    simp only [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  change endScalar ℂ (P.coevaluation' ≫ f ▷ Y ≫ dagger P.coevaluation') = ∑ i, endScalar ℂ _
  rw [← endScalar_sum hunit, he, hP, Preadditive.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [hterm, hv, tensorHom_id]
  · intro j _ hj
    rw [hterm, hv' i j hj.symm, MonoidalPreadditive.tensor_zero, Limits.zero_comp,
      Limits.comp_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The two traces of a standard solution agree: of a solution that is the sum of solutions for
orthogonal simple summands, for each of which the squared norms of `r` and `r̄` are the same. -/
theorem leftTrace_eq_rightTrace_of_standard {n : ℕ} {S T : Fin n → C}
    (Q : ∀ i, ExactPairing (S i) (T i)) (w : ∀ i, S i ⟶ X) (v : ∀ i, T i ⟶ Y)
    (hS : ∀ i, Function.Bijective (algebraMap ℂ (End (S i))))
    (hQ : ∀ i, (Q i).coevaluation' ≫ dagger (Q i).coevaluation' =
      dagger (Q i).evaluation' ≫ (Q i).evaluation')
    (hv : ∀ i, v i ≫ dagger (v i) = 𝟙 (T i)) (hv' : ∀ i j, i ≠ j → v i ≫ dagger (v j) = 0)
    (hP : dagger P.evaluation' = ∑ i, dagger (Q i).evaluation' ≫ (v i ⊗ₘ w i))
    (hP' : P.coevaluation' = ∑ i, (Q i).coevaluation' ≫ (w i ⊗ₘ v i)) :
    leftTrace hunit P = rightTrace hunit P := by
  ext f
  rw [leftTrace_eq_sum hunit P Q w v hv hv' hP, rightTrace_eq_sum hunit P Q w v hv hv' hP']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← endScalar_smul_id_eq (hS i) (w i ≫ f ≫ dagger (w i)), map_smul, map_smul]
  congr 1
  change endScalar ℂ _ = endScalar ℂ _
  rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, hQ]

end General

section Example

variable {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G ℂˣ)

/-- The unit object of the graded vector spaces is simple. -/
theorem bijective_unit : Function.Bijective (algebraMap ℂ (End (𝟙_ (VecG ℂ ω)))) :=
  VecG.isTensor.unit_end

/-- The scalar of an endomorphism of the unit object is its only matrix entry. -/
theorem endScalar_vecG (f : 𝟙_ (VecG ℂ ω) ⟶ 𝟙_ (VecG ℂ ω)) :
    endScalar ℂ f = VecG.mat f PUnit.unit PUnit.unit := by
  conv_rhs => rw [← endScalar_smul_id_eq (bijective_unit ω) f]
  simp

/-- The automorphism that multiplies the basis vector `i` by `s i`. -/
def scaling (X : VecG ℂ ω) (s : X.ι → ℂˣ) : X ≅ X :=
  VecG.monoIso (Equiv.refl X.ι) (VecG.Obj.DegPreserving.refl X) s

/-- The matrix of the scaling is diagonal. -/
theorem mat_scaling_hom (X : VecG ℂ ω) (s : X.ι → ℂˣ) :
    VecG.mat (scaling ω X s).hom = Matrix.diagonal fun i => (s i : ℂ) :=
  rfl

/-- The matrix of the inverse scaling is diagonal. -/
theorem mat_scaling_inv (X : VecG ℂ ω) (s : X.ι → ℂˣ) :
    VecG.mat (scaling ω X s).inv = Matrix.diagonal fun i => (((s i)⁻¹ : ℂˣ) : ℂ) :=
  rfl

/-- The solution for a graded vector space given by the dual basis, changed by the scaling. -/
@[reducible] def scaledPairing (X : VecG ℂ ω) (s : X.ι → ℂˣ) : ExactPairing X (VecG.dual X) :=
  exactPairingCongrLeft (scaling ω X s)

variable [VecG.IsUnitaryCocycle ω]

/-- Graded vector spaces with the conjugate transpose are a C*-tensor category. -/
theorem isCStarTensorCategory_vecG : IsCStarTensorCategory (VecG ℂ ω) :=
  have : IsLocallyFinite ℂ (VecG ℂ ω) := VecG.isTensor.toIsLocallyFinite
  have : IsSemisimple (VecG ℂ ω) := VecG.isSemisimple ω
  have := VecG.isCStarCat ω
  { toIsCStarCategory := (IsSemisimpleCStarCategory.of_isCStarCat _).toIsCStarCategory
    monoidalPreadditive := inferInstance
    monoidalLinear := inferInstance
    dagger_tensorHom := fun f g => VecG.adjoint_tensorHom f g
    dagger_associator := fun X Y Z => VecG.adjoint_associator_hom X Y Z
    dagger_leftUnitor := fun X => VecG.adjoint_leftUnitor_hom X
    dagger_rightUnitor := fun X => VecG.adjoint_rightUnitor_hom X }

attribute [local instance] isCStarTensorCategory_vecG

/-- The scalars of the evaluation have absolute value one. -/
theorem norm_evScalar (g : G) : ‖(VecG.evScalar ω g : ℂ)‖ = 1 := by
  have h := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (VecG.mul_evScalar (ω := ω) g)
  simpa [VecG.IsUnitaryCocycle.norm_eq_one] using h

/-- Example: for the dual basis the left trace is the trace of the matrix. -/
theorem leftTrace_rightDual (X : VecG ℂ ω) (f : X ⟶ X) :
    leftTrace (bijective_unit ω) (VecG.instExactPairing X) f = (VecG.mat f).trace := by
  have hw : ∀ i x, VecG.mat (VecG.dual X ◁ f ≫ VecG.ev X) (i, x) PUnit.unit =
      VecG.mat f x i * VecG.evScalar ω (X.deg i) := fun i x =>
    (VecG.mat_whiskerLeft_comp f (VecG.ev X) (i, x) PUnit.unit).trans <| by
      simp [VecG.mat_ev]
  change endScalar ℂ (VecG.adjoint (VecG.ev X) ≫ VecG.dual X ◁ f ≫ VecG.ev X) = _
  rw [endScalar_vecG, VecG.mat_comp_apply]
  change ∑ p : X.ι × X.ι, _ = _
  rw [Fintype.sum_prod_type, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : star (VecG.evScalar ω (X.deg i) : ℂ) * VecG.evScalar ω (X.deg i) = 1 := by
    rw [← starRingEnd_apply, Complex.conj_mul', norm_evScalar]
    simp
  rw [Finset.sum_eq_single i, hw, VecG.mat_adjoint_apply, VecG.mat_ev, if_pos rfl,
    mul_left_comm, h, mul_one, Matrix.diag_apply]
  · intro x _ hx
    rw [VecG.mat_adjoint_apply, VecG.mat_ev, if_neg hx.symm, star_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- Example: for the dual basis the right trace is the trace of the matrix. -/
theorem rightTrace_rightDual (X : VecG ℂ ω) (f : X ⟶ X) :
    rightTrace (bijective_unit ω) (VecG.instExactPairing X) f = (VecG.mat f).trace := by
  have hw : ∀ i x, VecG.mat (f ▷ VecG.dual X ≫ VecG.adjoint (VecG.coev X)) (i, x) PUnit.unit =
      VecG.mat f i x := fun i x =>
    (VecG.mat_whiskerRight_comp f (VecG.adjoint (VecG.coev X)) (i, x) PUnit.unit).trans <| by
      simp [VecG.mat_adjoint_apply, VecG.mat_coev]
  change endScalar ℂ (VecG.coev X ≫ f ▷ VecG.dual X ≫ VecG.adjoint (VecG.coev X)) = _
  rw [endScalar_vecG, VecG.mat_comp_apply]
  change ∑ p : X.ι × X.ι, _ = _
  rw [Fintype.sum_prod_type, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i, hw, VecG.mat_coev, if_pos rfl, one_mul, Matrix.diag_apply]
  · intro x _ hx
    rw [VecG.mat_coev, if_neg hx.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- Example: for the scaled dual basis the left trace weights the diagonal entries by
`‖s i‖ ^ 2`. -/
theorem leftTrace_scaledPairing (X : VecG ℂ ω) (s : X.ι → ℂˣ) (f : X ⟶ X) :
    leftTrace (bijective_unit ω) (scaledPairing ω X s) f =
      ∑ i, (‖(s i : ℂ)‖ : ℂ) ^ 2 * VecG.mat f i i := by
  rw [scaledPairing, leftTrace_congrLeft, leftTrace_rightDual, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (VecG.mat (VecG.adjoint _ ≫ f ≫ _)).diag i = _
  rw [VecG.mat_comp, VecG.mat_comp, VecG.mat_adjoint, mat_scaling_hom, Matrix.diag_apply,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply,
    ← starRingEnd_apply, ← Complex.conj_mul']
  ring

/-- Example: for the scaled dual basis the right trace weights the diagonal entries by the
inverse of `‖s i‖ ^ 2`. -/
theorem rightTrace_scaledPairing (X : VecG ℂ ω) (s : X.ι → ℂˣ) (f : X ⟶ X) :
    rightTrace (bijective_unit ω) (scaledPairing ω X s) f =
      ∑ i, ((‖(s i : ℂ)‖ : ℂ) ^ 2)⁻¹ * VecG.mat f i i := by
  rw [scaledPairing, rightTrace_congrLeft, rightTrace_rightDual, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (VecG.mat (_ ≫ f ≫ VecG.adjoint _)).diag i = _
  rw [VecG.mat_comp, VecG.mat_comp, VecG.mat_adjoint, mat_scaling_inv, Matrix.diag_apply,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply,
    ← starRingEnd_apply, Units.val_inv_eq_inv_val, map_inv₀, ← Complex.conj_mul', mul_inv]
  ring

/-- The plane of degree `1`. -/
abbrev plane : VecG ℂ ω :=
  VecG.Obj.of ℂ ω (Fin 2) fun _ => 1

/-- The matrix units of the plane. -/
def planeUnit (i j : Fin 2) : plane ω ⟶ plane ω :=
  VecG.ofMat (Matrix.single i j 1) fun _ _ h => absurd rfl h

/-- Non-example: a solution, not standard, for the plane whose left and right traces differ and
whose left trace is not tracial. -/
theorem exists_leftTrace_ne_rightTrace : ∃ (X Y : VecG ℂ ω) (P : ExactPairing X Y)
    (f g : X ⟶ X), leftTrace (bijective_unit ω) P (f ≫ g) = 4 ∧
      rightTrace (bijective_unit ω) P (f ≫ g) = 1 / 4 ∧
      leftTrace (bijective_unit ω) P (g ≫ f) = 1 := by
  have h : ∀ i j, VecG.mat (planeUnit ω i j ≫ planeUnit ω j i) = Matrix.single i i 1 := by
    intro i j
    change Matrix.single i j (1 : ℂ) * Matrix.single j i 1 = _
    simp
  refine ⟨plane ω, VecG.dual (plane ω),
    scaledPairing ω (plane ω) ![Units.mk0 2 two_ne_zero, 1],
    planeUnit ω 0 1, planeUnit ω 1 0, ?_, ?_, ?_⟩
  · rw [leftTrace_scaledPairing, h, Fin.sum_univ_two]
    simp
    norm_num
  · rw [rightTrace_scaledPairing, h, Fin.sum_univ_two]
    simp
    norm_num
  · rw [leftTrace_scaledPairing, h, Fin.sum_univ_two]
    simp

end Example

end Published.CStarTensor.ConjugateTraceSanity

end
