import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.TensorCat.PointedSkelPivotal
import Canon.Published.TensorCategory.PivotalDuality.Basic

/-!
# Examples and first properties of pivotal dualities

Every pivotal structure gives a pivotal duality. Finite-dimensional vector spaces have exactly one,
with the evaluation `v ⊗ f ↦ f v`. On the pointed category of a group, the evaluations of a pivotal
duality are the values of a character.
-/

namespace Published.TensorCategory.PivotalDualityTest

open CategoryTheory MonoidalCategory

universe w v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two pairings of the same objects with the same evaluation are equal. -/
theorem exactPairing_ext {A B : C} {p p' : ExactPairing A B}
    (h : p.evaluation' = p'.evaluation') : p = p' := by
  have h' : p.coevaluation' = p'.coevaluation' :=
    ExactPairing.coevaluation_eq_of_evaluation_eq p p' h
  cases p
  cases p'
  cases h
  cases h'
  rfl

variable [RightRigidCategory C]

/-- A pivotal duality is determined by its evaluations. -/
theorem ext_evaluation {D D' : PivotalDuality C} (h : D.evaluation = D'.evaluation) : D = D' := by
  have h' : D.pairing = D'.pairing := funext fun X => exactPairing_ext (congrFun h X)
  cases D
  cases D'
  cases h'
  rfl

/-- A pivotal structure is determined by its isomorphisms. -/
theorem pivotal_ext {P P' : PivotalCategoryB C} (h : P.pivotalIso = P'.pivotalIso) : P = P' := by
  cases P
  cases P'
  cases h
  rfl

/-- The pivotal duality of a pivotal structure: the evaluation `X ⊗ Xᘁ ⟶ 𝟙_ C` is the pivotal
isomorphism of `X` followed by the evaluation of `Xᘁ`. -/
def ofPivotal (P : PivotalCategoryB C) : PivotalDuality C where
  pairing X := exactPairingCongrRight (P.pivotalIso X)
  mate_eq f := (Pivotal.RigidDuals.matesAgree_congrRight P.pivotalIso
    (fun f => P.pivotalIso_naturality f) f).symm
  tensorIso_eq X Y := by
    have h := Pivotal.RigidDuals.tensor_evaluation_congrRight P.pivotalIso P.pivotalIso_tensor X Y
    apply Iso.symm_eq_iff.1
    ext
    refine @Pivotal.RigidDuals.eq_of_whiskerLeft_comp_evaluation_eq C _ _ _ (X ⊗ Y)
      ((X ⊗ Y)ᘁ : C) (exactPairingCongrRight (P.pivotalIso (X ⊗ Y))) _ _ (Eq.trans ?_ h.symm)
    exact TensorCat.whiskerLeft_leftDualIso_hom_comp_evaluation
      (@ExactPairing.tensor C _ _ (Yᘁ : C) (Xᘁ : C) Y X (exactPairingCongrRight (P.pivotalIso Y))
        (exactPairingCongrRight (P.pivotalIso X)))
      (exactPairingCongrRight (P.pivotalIso (X ⊗ Y)))

attribute [local instance 2000] RightRigidCategory.rightDual

/-- On the unit object, the evaluation of a pivotal duality is the evaluation of the right dual. -/
theorem evaluation_unit (D : PivotalDuality C) :
    D.evaluation (𝟙_ C) =
      (λ_ ((𝟙_ C)ᘁ : C)).hom ≫ (ρ_ ((𝟙_ C)ᘁ : C)).inv ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) :=
  @Pivotal.RigidDuals.evaluation_unit C _ _ _ D.pairing (fun f => (D.mate_eq f).symm)
    D.tensor_evaluation

/-- The two duality functors compare the dual of the unit object with the unit object by the same
isomorphism, too. -/
theorem unitIso_eq (D : PivotalDuality C) :
    leftDualIso (D.pairing (𝟙_ C)) exactPairingUnit =
      rightDualIso (HasRightDual.exact (X := 𝟙_ C)) exactPairingUnit := by
  ext
  have hl := TensorCat.whiskerLeft_leftDualIso_hom_comp_evaluation (D.pairing (𝟙_ C))
    exactPairingUnit
  have hr := Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation
    (HasRightDual.exact (X := 𝟙_ C)) exactPairingUnit
  change _ ≫ (ρ_ (𝟙_ C)).hom = _ at hl hr
  rw [← unitors_equal, leftUnitor_naturality] at hl
  rw [rightUnitor_naturality] at hr
  rw [← cancel_epi (λ_ _).hom, hl, ← Iso.inv_hom_id_assoc (ρ_ _) (rightDualIso _ _).hom, hr]
  exact evaluation_unit D

end General

section Vec

open TensorCat

open scoped TensorProduct

variable {K : Type u} [Field K]

/-- In the category of finite-dimensional vector spaces, the evaluation of a pivotal duality
sends `v ⊗ f` to `f v`. -/
theorem evaluation_vec (D : PivotalDuality (FGModuleCat.{u} K)) (V : FGModuleCat.{u} K) (v : V)
    (f : Module.Dual K V) : (D.evaluation V).hom.hom (v ⊗ₜ[K] f) = f v := by
  let g : 𝟙_ (FGModuleCat.{u} K) ⟶ V := FGModuleCat.ofHom (LinearMap.toSpanSingleton K V v)
  have h : (D.evaluation V).hom.hom ((1 : K) • v ⊗ₜ[K] f) =
      (D.evaluation (𝟙_ _)).hom.hom ((1 : K) ⊗ₜ[K] (rightAdjointMate g).hom.hom f) :=
    congrArg (fun F : 𝟙_ (FGModuleCat.{u} K) ⊗ (Vᘁ : FGModuleCat.{u} K) ⟶ 𝟙_ _ =>
      F.hom.hom ((1 : K) ⊗ₜ[K] f)) (D.whiskerRight_comp_evaluation g)
  rw [fgModuleCat_rightAdjointMate_hom, evaluation_unit, one_smul] at h
  refine h.trans ?_
  change (1 : K) • f ((1 : K) • v) = f v
  rw [one_smul, one_smul]

/-- Finite-dimensional vector spaces have exactly one pivotal duality. -/
theorem existsUnique_vec : ∃! _ : PivotalDuality (FGModuleCat.{u} K), True := by
  refine ⟨ofPivotal
    { pivotalIso := fun V => fgModuleCatDoubleDualIso K V
      pivotalIso_naturality := fun f => fgModuleCatDoubleDualIso_naturality K f
      pivotalIso_tensor := fun X Y => fgModuleCatDoubleDualIso_tensor K X Y }, trivial,
    fun D _ => ext_evaluation (funext fun V => ?_)⟩
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun v f => ?_
  exact (evaluation_vec D V v f).trans (evaluation_vec _ V v f).symm

end Vec

section Pointed

open TensorCat

variable {k : Type w} [CommRing k] {A : Type u} [Group A]

/-- On the pointed category of a group `A`, invertible scalars `t(a)` are the evaluations of a
pivotal duality exactly when they are multiplicative. -/
theorem exists_evaluation_pointed_iff (t : A → kˣ) :
    (∃ D : PivotalDuality (PointedSkel k A), ∀ X, (D.evaluation X).1 = t X.as) ↔
      ∀ x y : A, t (x * y) = t x * t y := by
  constructor
  · rintro ⟨D, h⟩ x y
    have h' := congrArg Subtype.val (D.tensor_evaluation (⟨x⟩ : PointedSkel k A) ⟨y⟩)
    refine Units.ext ?_
    simpa [h, monoidalComp, MonoidalCoherence.iso, mul_comm] using h'
  · intro h
    refine ⟨ofPivotal (PointedSkel.charPivotal (MonoidHom.mk' t h)), fun X => ?_⟩
    change ((PointedSkel.scalarIso _ (t X.as)).hom ▷ _ ≫ ε_ _ _).1 = _
    simp

/-- The coevaluation of a pivotal duality on the pointed category is the inverse of its
evaluation. -/
theorem coevaluation_pointed (D : PivotalDuality (PointedSkel k A)) (X : PointedSkel k A) :
    (D.pairing X).coevaluation'.1 * (D.evaluation X).1 = 1 := by
  have h := congrArg Subtype.val (D.pairing X).coevaluation_evaluation'
  simpa [PivotalDuality.evaluation] using h

/-- The constant scalar `2` modulo `7` is not the evaluation of a pivotal duality. -/
theorem not_exists_evaluation_two :
    ¬ ∃ D : PivotalDuality (PointedSkel (ZMod 7) (Multiplicative (ZMod 3))),
      ∀ X, (D.evaluation X).1 = 2 := by
  intro h
  have h' := (exists_evaluation_pointed_iff
    fun _ => (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ)).1 h 1 1
  revert h'
  decide

end Pointed

end Published.TensorCategory.PivotalDualityTest
