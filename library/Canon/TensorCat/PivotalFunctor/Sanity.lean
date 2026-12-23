import Canon.TensorCat.PivotalFunctor
import Canon.Lemmas.TensorCat.PointedSkelPivotal
import Canon.Lemmas.TensorCat.PivotalFunctorDim

/-!
# Tests for pivotal functors

* The identity functor is pivotal and composites of pivotal functors are pivotal.
* A relabelling of pointed categories is pivotal exactly when it carries the character of the
  source to the one of the target (`isPivotalFunctor_mapFunctor_iff`); for two different
  characters of the same group the identity is not pivotal.
* A functor is pivotal exactly when the comparison of double duals carries pivotal isomorphism
  to pivotal isomorphism, and pivotal functors preserve left traces.
* The morphism `F(Xᘁ) ⟶ (F X)ᘁ` is determined by the first equation (`hom_unique`).
-/

namespace TensorCat.PivotalFunctorSanity

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe v₃ u₃ v₂ u₂ v u w

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  [RightRigidCategory D] [PivotalCategoryB D] {E : Type u₃} [Category.{v₃} E]
  [MonoidalCategory E] [RightRigidCategory E] [PivotalCategoryB E]

/-- The identity functor is pivotal. -/
theorem isPivotalFunctor_id : IsPivotalFunctor (𝟭 C) := fun X => by
  refine ⟨𝟙 _, ?_, ?_⟩ <;> simp

omit [PivotalCategoryB C] [PivotalCategoryB D] in
/-- The morphism comparing the duals is determined by the evaluations. -/
theorem hom_unique (F : C ⥤ D) (X : C) (φ ψ : F.obj (Xᘁ : C) ⟶ ((F.obj X)ᘁ : D))
    (h : φ ▷ F.obj X ≫ ε_ (F.obj X) ((F.obj X)ᘁ : D) =
      ψ ▷ F.obj X ≫ ε_ (F.obj X) ((F.obj X)ᘁ : D)) : φ = ψ := by
  have h' := congrArg (tensorRightHomEquiv _ _ ((F.obj X)ᘁ : D) _) h
  rwa [tensorRightHomEquiv_whiskerRight_comp_evaluation,
    tensorRightHomEquiv_whiskerRight_comp_evaluation, cancel_mono] at h'

/-- Composites of pivotal functors are pivotal. -/
theorem isPivotalFunctor_comp (F : C ⥤ D) [F.Monoidal] (H : D ⥤ E) [H.Monoidal]
    (hF : IsPivotalFunctor F) (hH : IsPivotalFunctor H) : IsPivotalFunctor (F ⋙ H) := by
  intro X
  obtain ⟨φ, hφ₁, hφ₂⟩ := hF X
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hH (F.obj X)
  refine ⟨H.map φ ≫ ψ, ?_, ?_⟩
  · change (H.map φ ≫ ψ) ▷ H.obj (F.obj X) ≫ _ = _
    rw [comp_whiskerRight, Category.assoc]
    change _ ≫ ψ ▷ H.obj (F.obj X) ≫ ε_ (H.obj (F.obj X)) _ = _
    rw [hψ₁, ← Category.assoc, μ_natural_left, Category.assoc, ← H.map_comp_assoc, hφ₁]
    simp
  · change H.obj (F.obj X) ◁ (H.map φ ≫ ψ) ≫
      (PivotalCategoryB.pivotalIso (H.obj (F.obj X))).hom ▷ ((H.obj (F.obj X))ᘁ : E) ≫
        ε_ ((H.obj (F.obj X))ᘁ : E) (((H.obj (F.obj X))ᘁ : E)ᘁ : E) = _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hψ₂, ← Category.assoc, μ_natural_right, Category.assoc, ← H.map_comp_assoc, hφ₂]
    simp

/-- The criterion on double duals: a functor is pivotal exactly when the comparison of double
duals carries the image of the pivotal isomorphism to the pivotal isomorphism. -/
theorem isPivotalFunctor_iff_doubleDual (F : C ⥤ D) [F.Monoidal] :
    IsPivotalFunctor F ↔ ∀ X : C,
      F.map (PivotalCategoryB.pivotalIso X).hom ≫ (mapDoubleDualIso F X).hom =
        (PivotalCategoryB.pivotalIso (F.obj X)).hom :=
  isPivotalFunctor_iff

/-- Pivotal functors preserve left traces. -/
theorem map_leftTrace (F : C ⥤ D) [F.Monoidal] (hF : IsPivotalFunctor F) {X : C} (f : X ⟶ X) :
    PivotalCategoryB.leftTrace (F.map f) =
      ε F ≫ F.map (PivotalCategoryB.leftTrace f) ≫ Functor.OplaxMonoidal.η F :=
  hF.leftTrace_map f

end General

section Pointed

variable {k : Type w} [Field k] {A B : Type u} [Group A] [Group B]

/-- A relabelling of pointed categories is pivotal exactly when it carries the character of
the source to that of the target. -/
theorem isPivotalFunctor_mapFunctor_iff (χ : A →* kˣ) (ψ : B →* kˣ) (f : A →* B) :
    @IsPivotalFunctor _ _ _ _ (PointedSkel.charPivotal χ) _ _ _ _ (PointedSkel.charPivotal ψ)
      (PointedSkel.mapFunctor k f) _ ↔ ∀ a, ψ (f a) = χ a := by
  let := PointedSkel.charPivotal χ
  let := PointedSkel.charPivotal ψ
  constructor
  · intro h a
    obtain ⟨φ, h1, h2⟩ := h ⟨a⟩
    have e1 := congrArg Subtype.val h1
    have e2 := congrArg Subtype.val h2
    simp at e1 e2
    rw [e1, one_mul, PointedSkel.charPivotal_hom_val, PointedSkel.charPivotal_hom_val] at e2
    exact Units.ext e2
  · intro h X
    refine ⟨PointedSkel.ofScalar (by simp) 1, ?_, ?_⟩
    · exact PointedSkel.hom_ext (by simp [PointedSkel.ofScalar])
    · refine PointedSkel.hom_ext ?_
      simp only [PointedSkel.comp_val, PointedSkel.whiskerLeft_val, PointedSkel.whiskerRight_val,
        PointedSkel.charPivotal_hom_val, PointedSkel.evaluation_val, PointedSkel.mapFunctor_μ_val,
        PointedSkel.mapFunctor_map_val, PointedSkel.mapFunctor_η_val, PointedSkel.mapFunctor_obj_as,
        mul_one, one_mul, h, PointedSkel.ofScalar]

/-- Relabelling along inversion is pivotal for a character with values of square one. -/
theorem isPivotalFunctor_inv_of_sq {A : Type u} [CommGroup A] (χ : A →* kˣ)
    (hχ : ∀ a, χ a * χ a = 1) :
    @IsPivotalFunctor _ _ _ _ (PointedSkel.charPivotal χ) _ _ _ _ (PointedSkel.charPivotal χ)
      (PointedSkel.mapFunctor k (invMonoidHom : A →* A)) _ :=
  (isPivotalFunctor_mapFunctor_iff χ χ invMonoidHom).2 fun a => by
    rw [invMonoidHom_apply, map_inv, inv_eq_iff_mul_eq_one]
    exact hχ a

end Pointed

/-- The identity of the lines graded by the group with two elements is not pivotal from the
trivial pivotal structure to that of the sign. -/
theorem not_isPivotalFunctor_sign :
    ¬ @IsPivotalFunctor _ _ _ _ (PointedSkel.charPivotal (1 : ℤˣ →* ℚˣ)) _ _ _ _
      (PointedSkel.charPivotal (Units.map (Int.castRingHom ℚ).toMonoidHom))
      (PointedSkel.mapFunctor ℚ (MonoidHom.id ℤˣ)) _ := by
  rw [isPivotalFunctor_mapFunctor_iff]
  intro h
  have := congrArg Units.val (h (-1))
  norm_num at this

end TensorCat.PivotalFunctorSanity
