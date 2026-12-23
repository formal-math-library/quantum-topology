import Canon.Lemmas.StringNet.SplitEdgeHermitian
import Canon.Lemmas.TensorCat.PivotalOfDuals
import Canon.TensorCat.UnitaryEquivalence.Sanity
import Canon.TensorCat.UnitaryPivotal
import Canon.TensorCat.VecG.Pivotal.Sanity

/-!
# Tests for unitary pivotal structures

The canonical pivotal structure of graded vector spaces with the conjugate transpose is unitary
and no other twist of it by a character is; a unitary pivotal structure is given by the formula
of the dagger, so there is at most one. In a unitary fusion category the dual functor of a
unitary pivotal structure is a unitary dual functor: its tensorator is unitary and it commutes
with the dagger. The pivotal isomorphisms are then unitary, the two traces are
`coev† ∘ (f ⊗ 1) ∘ coev` and `ev ∘ (1 ⊗ f) ∘ ev†`, and in the spherical case the dimensions of
the simple objects are positive.
-/


namespace TensorCat.UnitaryPivotalSanity

universe v u

open CategoryTheory MonoidalCategory DaggerCategory StringNet

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [DaggerCategory C]

/-- There is at most one unitary pivotal structure on given duals. -/
theorem pivotalIso_eq_of_isUnitaryPivotal (P Q : PivotalCategoryB C)
    (hP : @IsUnitaryPivotal C _ _ _ _ _ P _) (hQ : @IsUnitaryPivotal C _ _ _ _ _ Q _) (X : C) :
    (@PivotalCategoryB.pivotalIso _ _ _ _ P X).hom =
      (@PivotalCategoryB.pivotalIso _ _ _ _ Q X).hom :=
  PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq ((hP X).symm.trans (hQ X))

variable [PivotalCategoryB C]

/-- The right trace of a unitary pivotal structure is `coev† ∘ (f ⊗ 1) ∘ coev`. -/
theorem rightTrace_eq_of_isUnitaryPivotal (h : IsUnitaryPivotal C) {X : C} (f : X ⟶ X) :
    PivotalCategoryB.rightTrace f = η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) ≫ dagger (η_ X (Xᘁ : C)) := by
  rw [PivotalCategoryB.rightTrace, comp_whiskerRight, h X, Category.assoc]

variable [IsFusion ℂ C] [IsUnitaryFusion C]

/-- In a unitary fusion category with a unitary pivotal structure the dagger of the evaluation
is the coevaluation on the other side. -/
theorem dagger_evaluation_of_isUnitaryPivotal
    (h : IsUnitaryPivotal C) (X : C) :
    dagger (ε_ X (Xᘁ : C)) = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
      (Xᘁ : C) ◁ (PivotalCategoryB.pivotalIso X).inv :=
  StringNet.dagger_evaluation h X

/-- Condition (1): the tensorator of the duals is unitary. -/
theorem dagger_rightDualTensorIso_hom (h : IsUnitaryPivotal C) (X Y : C) :
    dagger (rightDualTensorIso X Y).hom = (rightDualTensorIso X Y).inv := by
  have hn : dagger (nestCorner (pivotalCoevaluation Y) (pivotalCoevaluation X)) =
      nestEval (ε_ Y (Yᘁ : C)) (ε_ X (Xᘁ : C)) := by
    dsimp only [nestCorner, insertCorner, nestEval]
    simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator,
      IsUnitaryFusion.dagger_associator_inv, IsUnitaryFusion.dagger_leftUnitor_inv,
      dagger_pivotalCoevaluation h]
    monoidal
  have h1 := congrArg dagger (pivotalCoevaluation_comp_rightDualTensorIso X Y)
  rw [dagger_comp, IsUnitaryFusion.dagger_whiskerRight, dagger_pivotalCoevaluation h, hn] at h1
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := X ⊗ Y)
  rw [h1, rightDualTensorIso_inv_comp_evaluation]

/-- Condition (1): the dual functor commutes with the dagger. -/
theorem dagger_rightAdjointMate (h : IsUnitaryPivotal C) {X Y : C} (f : X ⟶ Y) :
    dagger (rightAdjointMate f) = rightAdjointMate (dagger f) :=
  StringNet.dagger_rightAdjointMate h f

/-- The pivotal isomorphisms are unitary. -/
theorem dagger_pivotalIso_hom (h : IsUnitaryPivotal C) (X : C) :
    dagger (PivotalCategoryB.pivotalIso X).hom = (PivotalCategoryB.pivotalIso X).inv :=
  StringNet.dagger_pivotalIso_hom h X

/-- The left trace is `ev ∘ (1 ⊗ f) ∘ ev†`. -/
theorem leftTrace_eq_of_isUnitaryPivotal (h : IsUnitaryPivotal C) {X : C} (f : X ⟶ X) :
    PivotalCategoryB.leftTrace f =
      dagger (ε_ X (Xᘁ : C)) ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C) := by
  rw [StringNet.dagger_evaluation h, PivotalCategoryB.leftTrace, MonoidalCategory.whiskerLeft_comp]
  simp only [pivotalCoevaluation, Category.assoc]

omit [IsFusion ℂ C] [IsUnitaryFusion C] in
/-- Condition (2): the pivotal map is the map of the dagger. -/
theorem isUnitaryPivotal_iff_pivotalIso_hom_eq :
    IsUnitaryPivotal C ↔ ∀ X : C, (PivotalCategoryB.pivotalIso X).hom =
      (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
        (α_ X (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv ≫ dagger (η_ X (Xᘁ : C)) ▷ ((Xᘁ : C)ᘁ : C) ≫
          (λ_ ((Xᘁ : C)ᘁ : C)).hom := by
  refine forall_congr' fun X => ⟨fun hX => ?_, fun hX => ?_⟩
  · rw [hX, comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
      whisker_exchange_assoc, ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id,
      Category.comp_id]
    monoidal
  · rw [hX]
    simp only [comp_whiskerRight, Category.assoc]
    calc
      dagger (η_ X (Xᘁ : C)) = 𝟙 _ ⊗≫ (X ◁ ((η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ▷ (Xᘁ : C) ≫
          (α_ _ _ _).hom ≫ (Xᘁ : C) ◁ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C))) ⊗≫
          dagger (η_ X (Xᘁ : C)) := by
        rw [ExactPairing.evaluation_coevaluation]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ (Xᘁ : C) ⊗≫
          ((X ⊗ (Xᘁ : C)) ◁ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
            dagger (η_ X (Xᘁ : C)) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal

/-- The notion of the source: a pivotal structure of a unitary fusion category is unitary exactly
when (1) the dual functor is a unitary dual functor and (2) the pivotal maps are those it
induces. -/
theorem isUnitaryPivotal_iff_unitaryDualFunctor :
    IsUnitaryPivotal C ↔
      ((∀ X Y : C, dagger (rightDualTensorIso X Y).hom = (rightDualTensorIso X Y).inv) ∧
        (∀ {X Y : C} (f : X ⟶ Y), dagger (rightAdjointMate f) = rightAdjointMate (dagger f))) ∧
      ∀ X : C, (PivotalCategoryB.pivotalIso X).hom =
        (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
          (α_ X (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv ≫ dagger (η_ X (Xᘁ : C)) ▷ ((Xᘁ : C)ᘁ : C) ≫
            (λ_ ((Xᘁ : C)ᘁ : C)).hom :=
  ⟨fun h => ⟨⟨dagger_rightDualTensorIso_hom h, dagger_rightAdjointMate h⟩,
      isUnitaryPivotal_iff_pivotalIso_hom_eq.1 h⟩,
    fun h => isUnitaryPivotal_iff_pivotalIso_hom_eq.2 h.2⟩

end General

section Dimensions

open scoped ComplexOrder

/-- In a unitary fusion category whose unitary pivotal structure is spherical the dimensions of
the simple objects are positive. -/
theorem scalarDim_pos_of_isUnitaryPivotal {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [DaggerCategory C] [IsFusion ℂ C]
    [IsCStarFusion C] (h : IsUnitaryPivotal C) (i : SimpleClass C) :
    0 < PivotalCategoryB.scalarDim ℂ i.out :=
  StringNet.scalarDim_pos h i

end Dimensions

variable {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G ℂˣ}

/-- Example: graded vector spaces with the conjugate transpose and their canonical pivotal
structure. -/
theorem isUnitaryPivotal_vecG : IsUnitaryPivotal (VecG ℂ ω) := fun X => by
  apply VecG.hom_ext
  intro p u
  refine Eq.trans ?_ (VecGPivotalSanity.mat_pivotalIso_comp_evaluation X p u).symm
  change Star.star (if p.1 = p.2 then (1 : ℂ) else 0) = _
  rw [apply_ite (Star.star : ℂ → ℂ), star_one, star_zero]

/-- Non-example: the pivotal structure twisted by a non-trivial character is not unitary. -/
theorem not_isUnitaryPivotal_charPivotal {χ : G →* ℂˣ} (hχ : χ ≠ 1) :
    ¬ @IsUnitaryPivotal (VecG ℂ ω) _ _ _ _ _ (VecGPivotalSanity.charPivotal χ) _ := by
  intro h
  refine hχ (MonoidHom.ext fun g => Units.ext ?_)
  have e := pivotalIso_eq_of_isUnitaryPivotal _ _ h isUnitaryPivotal_vecG (VecG.single ℂ ω g)
  have h1 : @PivotalCategoryB.rightTrace _ _ _ _ (VecGPivotalSanity.charPivotal χ) _
      (𝟙 (VecG.single ℂ ω g)) = PivotalCategoryB.rightTrace (𝟙 (VecG.single ℂ ω g)) :=
    congrArg (fun a => η_ _ _ ≫ (𝟙 _ ≫ a) ▷ _ ≫ ε_ _ _) e
  rw [VecGPivotalSanity.charPivotal_rightTrace_id_single,
    VecGPivotalSanity.rightTrace_id_single] at h1
  have h2 := congrArg (fun m => VecG.mat m PUnit.unit PUnit.unit) h1
  simpa using h2

/-- Non-example: graded vector spaces have a pivotal structure that is not unitary, the one with
dimensions `±1` given by the inclusion of `ℤˣ` in the complex numbers. -/
theorem exists_not_isUnitaryPivotal :
    ∃ (G : Type) (_ : Group G) (ω : groupCohomology.mulCocycles₃ G ℂˣ)
      (P : PivotalCategoryB (VecG ℂ ω)), ¬ @IsUnitaryPivotal (VecG ℂ ω) _ _ _ _ _ P _ :=
  ⟨ℤˣ, inferInstance, 1, VecGPivotalSanity.charPivotal (Units.map (Int.castRingHom ℂ).toMonoidHom),
    not_isUnitaryPivotal_charPivotal fun e => by
      have h := congrArg Units.val (DFunLike.congr_fun e (-1 : ℤˣ))
      norm_num at h⟩

/-- For the trivial cocycle the twist by a character with values `±1` has unitary pivotal
isomorphisms. -/
theorem dagger_charPivotal_pivotalIso {G : Type} [Group G] {χ : G →* ℂˣ}
    (hu : ∀ g, (χ g : ℂ) = 1 ∨ (χ g : ℂ) = -1)
    (X : VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ)) :
    dagger (@PivotalCategoryB.pivotalIso _ _ _ _ (VecGPivotalSanity.charPivotal χ) X).hom =
      (@PivotalCategoryB.pivotalIso _ _ _ _ (VecGPivotalSanity.charPivotal χ) X).inv := by
  have hp : ∀ i j, VecG.mat (VecGPivotalSanity.charIso χ X ≪≫
      PivotalCategoryB.pivotalIso X).hom i j = if i = j then (χ (X.deg i) : ℂ) else 0 := by
    intro i j
    rw [Iso.trans_hom, VecGPivotalSanity.charIso, VecG.monoIso_hom, VecG.mat_mono_comp,
      VecGPivotalSanity.mat_pivotalIso_hom_one]
    change (χ (X.deg i) : ℂ) * (if i = j then 1 else 0) = _
    rw [mul_ite, mul_one, mul_zero]
  set e := VecGPivotalSanity.charIso χ X ≪≫ PivotalCategoryB.pivotalIso X
  change dagger e.hom = e.inv
  refine (cancel_epi e.hom).1 ?_
  rw [Iso.hom_inv_id]
  apply VecG.hom_ext
  intro i j
  rw [VecG.mat_comp_apply, VecG.mat_id_apply]
  refine (Finset.sum_eq_single (s := Finset.univ) (M := ℂ) (ι := X.ι)
    (f := fun l => VecG.mat e.hom i l * VecG.mat (dagger e.hom) l j) i ?_ ?_).trans ?_
  · intro l _ hl
    rw [hp, if_neg (Ne.symm hl), zero_mul]
  · exact fun hi => absurd (Finset.mem_univ i) hi
  · change VecG.mat e.hom i i * star (VecG.mat e.hom j i) = _
    rw [hp, hp, if_pos rfl]
    by_cases hij : i = j
    · subst hij
      rcases hu (X.deg i) with hu | hu <;> simp [hu]
    · simp [hij, Ne.symm hij]

/-- Non-example: unitary pivotal isomorphisms do not make a pivotal structure unitary, as the
twist of graded vector spaces by the inclusion of `ℤˣ` in the complex numbers shows. -/
theorem exists_dagger_pivotalIso_not_isUnitaryPivotal :
    ∃ (G : Type) (_ : Group G) (ω : groupCohomology.mulCocycles₃ G ℂˣ)
      (P : PivotalCategoryB (VecG ℂ ω)),
      (∀ X : VecG ℂ ω, dagger (@PivotalCategoryB.pivotalIso _ _ _ _ P X).hom =
        (@PivotalCategoryB.pivotalIso _ _ _ _ P X).inv) ∧
      ¬ @IsUnitaryPivotal (VecG ℂ ω) _ _ _ _ _ P _ := by
  set χ : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom
  refine ⟨ℤˣ, inferInstance, 1, VecGPivotalSanity.charPivotal χ,
    dagger_charPivotal_pivotalIso fun g => ?_,
    not_isUnitaryPivotal_charPivotal fun e => ?_⟩
  · rcases Int.units_eq_one_or g with hu | hu <;> simp [χ, hu]
  · have h := congrArg Units.val (DFunLike.congr_fun e (-1 : ℤˣ))
    norm_num [χ] at h

end TensorCat.UnitaryPivotalSanity
