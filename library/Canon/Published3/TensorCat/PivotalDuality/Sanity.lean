import Canon.Published3.TensorCat.PivotalDuality
import Canon.Hopf.FDRep.Pivotal
import Canon.Lemmas.ModifiedTrace.TwistedDuality
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.Lemmas.TensorCat.PointedSkelPivotal
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.ModifiedTrace

/-!
# Tests for the right evaluation and coevaluation of a pivotal category

In general: they satisfy the two zigzag identities, so that `Xᘁ` is a dual of `X` on the other
side as well; the dual of a morphism can be formed with them; the pivotal isomorphism is
recovered from the right evaluation; they close the loops of the two traces of a pivotal category;
a morphism slides through them as its dual; and the right evaluation of a tensor product is the
nested one.

Three examples. In the category of finite-dimensional representations of a Hopf algebra with the
pivotal element `g`, the right evaluation is `m ⊗ φ ↦ φ (g m)`, and the right coevaluation is the
element of `M* ⊗ M` that stands for the action of the inverse of `g`. In the pointed category of a
group with the pivotal structure of a character, they are the value of the character and its
inverse. In a ribbon category they are the duality morphisms formed with the braiding and the
twist.
-/

namespace Published3

namespace PivotalDualitySanity

universe w v u

open CategoryTheory MonoidalCategory PivotalCategoryB

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The first zigzag identity: `(ev ⊗ id) (id ⊗ coev) = id` on `X`. -/
theorem rightCoevaluation_rightEvaluation (X : C) :
    X ◁ rightCoevaluation X ≫ (α_ X (Xᘁ : C) X).inv ≫ rightEvaluation X ▷ X =
      (ρ_ X).hom ≫ (λ_ X).inv :=
  @ExactPairing.coevaluation_evaluation C _ _ (Xᘁ : C) X (leftDualPairing X)

/-- The second zigzag identity: `(id ⊗ ev) (coev ⊗ id) = id` on the dual of `X`. -/
theorem rightEvaluation_rightCoevaluation (X : C) :
    rightCoevaluation X ▷ (Xᘁ : C) ≫ (α_ (Xᘁ : C) X (Xᘁ : C)).hom ≫
        (Xᘁ : C) ◁ rightEvaluation X = (λ_ (Xᘁ : C)).hom ≫ (ρ_ (Xᘁ : C)).inv :=
  @ExactPairing.evaluation_coevaluation C _ _ (Xᘁ : C) X (leftDualPairing X)

/-- The dual of a morphism, formed with the right evaluation and coevaluation. -/
theorem rightAdjointMate_eq {X Y : C} (f : X ⟶ Y) :
    (fᘁ : (Yᘁ : C) ⟶ (Xᘁ : C)) =
      (λ_ (Yᘁ : C)).inv ≫ rightCoevaluation X ▷ (Yᘁ : C) ≫ (α_ (Xᘁ : C) X (Yᘁ : C)).hom ≫
        (Xᘁ : C) ◁ (f ▷ (Yᘁ : C)) ≫ (Xᘁ : C) ◁ rightEvaluation Y ≫ (ρ_ (Xᘁ : C)).hom := by
  refine (matesAgree f).trans ?_
  rw [← associator_naturality_middle_assoc]
  rfl

/-- The pivotal isomorphism is `(ev ⊗ id) (id ⊗ coev)`, with the coevaluation of the dual. -/
theorem pivotalIso_hom_eq (X : C) :
    (pivotalIso X).hom =
      (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (α_ X (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv ≫
        rightEvaluation X ▷ ((Xᘁ : C)ᘁ : C) ≫ (λ_ ((Xᘁ : C)ᘁ : C)).hom := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
          (pivotalIso X).hom ▷ ((Xᘁ : C) ⊗ ((Xᘁ : C)ᘁ : C))) ⊗≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ ((Xᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by
      dsimp only [rightEvaluation]; monoidal
    _ = (pivotalIso X).hom ⊗≫ (((Xᘁ : C)ᘁ : C) ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ⊗≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ ((Xᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The right trace of an endomorphism is the loop closed with the right evaluation. -/
theorem rightTrace_eq_loop {X : C} (f : X ⟶ X) :
    rightTrace f = η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) ≫ rightEvaluation X := by
  simp [rightTrace, rightEvaluation]

/-- The left trace of an endomorphism is the loop closed with the right coevaluation. -/
theorem leftTrace_eq_loop {X : C} (f : X ⟶ X) :
    leftTrace f = rightCoevaluation X ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C) := by
  simp [leftTrace, rightCoevaluation]

/-- A morphism slides through the right evaluation as its dual. -/
theorem whiskerRight_comp_rightEvaluation {X Y : C} (f : X ⟶ Y) :
    f ▷ (Yᘁ : C) ≫ rightEvaluation Y =
      X ◁ (fᘁ : (Yᘁ : C) ⟶ (Xᘁ : C)) ≫ rightEvaluation X := by
  unfold rightEvaluation
  rw [← comp_whiskerRight_assoc, pivotalIso_naturality, comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation, whisker_exchange_assoc]

/-- A morphism slides through the right coevaluation as its dual. -/
theorem rightCoevaluation_comp_whiskerLeft {X Y : C} (f : X ⟶ Y) :
    rightCoevaluation X ≫ (Xᘁ : C) ◁ f =
      rightCoevaluation Y ≫ (fᘁ : (Yᘁ : C) ⟶ (Xᘁ : C)) ▷ Y := by
  have h : (pivotalIso X).inv ≫ f = (fᘁ)ᘁ ≫ (pivotalIso Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact pivotalIso_naturality f
  unfold rightCoevaluation
  rw [Category.assoc, ← whiskerLeft_comp, h, whiskerLeft_comp, ← Category.assoc,
    coevaluation_comp_rightAdjointMate, Category.assoc, Category.assoc, whisker_exchange]

/-- The right evaluation of a tensor product is nested: first the inner pair, then the outer
one. -/
theorem rightEvaluation_tensor (X Y : C) :
    rightEvaluation (X ⊗ Y) =
      (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom ≫ (α_ X Y ((Yᘁ : C) ⊗ (Xᘁ : C))).hom ≫
        X ◁ ((α_ Y (Yᘁ : C) (Xᘁ : C)).inv ≫ rightEvaluation Y ▷ (Xᘁ : C) ≫ (λ_ (Xᘁ : C)).hom) ≫
          rightEvaluation X := by
  have h1 : rightEvaluation (X ⊗ Y) = (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom ≫
      (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ rightEvaluation (X ⊗ Y) := by
    rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  rw [h1]
  congr 1
  refine (leftDualPairing_tensor_evaluation X Y).trans ?_
  rw [@ExactPairing.tensor_evaluation C _ _ (Yᘁ : C) (Xᘁ : C) Y X (leftDualPairing Y)
    (leftDualPairing X)]
  change _ ⊗≫ X ◁ rightEvaluation Y ▷ (Xᘁ : C) ⊗≫ rightEvaluation X = _
  monoidal

end General

section Representations

open TensorProduct

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- For the representations of a Hopf algebra with the pivotal element `g`, the right evaluation
is `m ⊗ φ ↦ φ (g m)`. -/
theorem rightEvaluation_rep (hg : Hopf.IsPivotalElem k g) (M : Hopf.FDRep k A) (m : M.V)
    (φ : Module.Dual k M.V) :
    (@rightEvaluation _ _ _ _ (Hopf.FDRep.pivotalCategory hg) M).1 (m ⊗ₜ[k] φ) = φ (M.ρ g m) :=
  rfl

/-- For the representations of a Hopf algebra with the pivotal element `g`, the right
coevaluation of `M` sends `1` to the element of `M* ⊗ M` that stands for the endomorphism
`m ↦ g⁻¹ m` of `M`, the inverse of `g` being its antipode. -/
theorem rightCoevaluation_rep (hg : Hopf.IsPivotalElem k g) (M : Hopf.FDRep k A) :
    dualTensorHom k M.V M.V
        ((@rightCoevaluation _ _ _ _ (Hopf.FDRep.pivotalCategory hg) M).1 (1 : k)) =
      M.ρ (HopfAlgebra.antipode k g) := by
  let _ := Hopf.FDRep.pivotalCategory hg
  have key (f : Module.Dual k (Module.Dual k M.V) →ₗ[k] M.V) :
      dualTensorHom k M.V M.V
          (TensorProduct.map LinearMap.id f (coevaluation k (Module.Dual k M.V) 1)) =
        f ∘ₗ Module.Dual.eval k M.V := by
    ext v
    rw [coevaluation_apply_one]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.sum_apply,
      dualTensorHom_apply, LinearMap.comp_apply]
    simp_rw [← map_smul f, ← map_sum f]
    congr 1
    ext φ
    have h := congrArg (fun ψ : Module.Dual k M.V => ψ v)
      ((Module.Basis.ofVectorSpace k (Module.Dual k M.V)).sum_repr φ)
    simpa [mul_comm] using h
  refine (key (pivotalIso M).inv.1).trans ?_
  ext v
  change M.ρ _ ((Module.evalEquiv k M.V).symm (Module.evalEquiv k M.V v)) = _
  rw [LinearEquiv.symm_apply_apply]

end Representations

section Pointed

open TensorCat

variable {k : Type w} [CommRing k] {A : Type u} [Group A]

/-- In the pointed category of a group with the pivotal structure of the character `χ`, the
right evaluation of the object `a` is the scalar `χ a`. -/
theorem rightEvaluation_pointed (χ : A →* kˣ) (X : PointedSkel k A) :
    (@rightEvaluation _ _ _ _ (PointedSkel.charPivotal χ) X).1 = χ X.as := by
  simp [rightEvaluation, PointedSkel.charPivotal_hom_val]

/-- In the pointed category of a group with the pivotal structure of the character `χ`, the
right coevaluation of the object `a` is the scalar `(χ a)⁻¹`. -/
theorem rightCoevaluation_pointed (χ : A →* kˣ) (X : PointedSkel k A) :
    (@rightCoevaluation _ _ _ _ (PointedSkel.charPivotal χ) X).1 = ((χ X.as)⁻¹ : kˣ) := by
  simp [rightCoevaluation, PointedSkel.charPivotal_inv_val]

end Pointed

section Ribbon

open TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- In a ribbon category, pivotal through its twist `θ`, the right evaluation is the one formed
with the braiding and the twist. -/
theorem rightEvaluation_ribbon {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X : C) :
    @rightEvaluation _ _ _ _ (twistPivotal θ h.1) X = ModifiedTrace.twistedEvaluation θ X := by
  have h' := drinfeldMorphism_whiskerRight_comp_evaluation X
  change (θ.hom.app X ≫ drinfeldMorphism X) ▷ _ ≫ _ =
    θ.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ
  rw [← h', comp_whiskerRight, Category.assoc]

/-- In a ribbon category, pivotal through its twist `θ`, the right coevaluation is the one formed
with the braiding and the twist. -/
theorem rightCoevaluation_ribbon {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X : C) :
    @rightCoevaluation _ _ _ _ (twistPivotal θ h.1) X = ModifiedTrace.twistedCoevaluation θ X := by
  exact (coevaluation_comp_whiskerLeft_inv_of_hom_eq θ _ rfl).trans
    (ModifiedTrace.coevaluation_comp_braiding_comp_twist h X).symm

end Ribbon

end PivotalDualitySanity

end Published3
