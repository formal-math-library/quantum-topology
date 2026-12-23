import Canon.Published2.ComponentAlgebra
import Canon.TensorCat.ComponentCategory.Sanity

/-!
# Tests for the algebra objects of a diagonal component

* Every algebra object of the component comes from exactly one algebra object of `C` with the
  same underlying object, and the morphisms of algebra objects agree: the algebra objects of the
  component are those of `C` whose underlying object lies in it.
* The summand `U` of the unit object, with the unit `𝟙 ⟶ U` given by the projection, becomes the
  unit algebra of the component.
* In the direct sum `C₁ × C₂` of two monoidal categories the algebra objects of the component of
  `(𝟙, 0)` are those of `C₁`: the algebra object `(A, 0)` becomes `A`. An algebra object `(A, B)`
  with `B` not zero, such as the unit object, lies outside the component.
* For the whole unit object the structure is the given one.
-/

namespace Published2.ComponentAlgebra.Sanity

open CategoryTheory MonoidalCategory MonObj TensorCat Limits

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- The idempotent of the summand fixes the unit of an algebra object of its component: the unit
factors through the projection to the summand. -/
theorem idem_comp_one {A : C} (hA : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) A) [MonObj A] :
    R.r ≫ R.i ≫ η[A] = η[A] := by
  have h := whisker_exchange (R.r ≫ R.i) η[A]
  rw [hA.1, Category.comp_id, whiskerRight_id, id_whiskerLeft, ← unitors_equal,
    ← unitors_inv_equal] at h
  rw [← cancel_mono (λ_ A).inv]
  simpa using h.symm

/-- An algebra object of the component comes from exactly one algebra object of `C` on the same
underlying object. -/
theorem bijective (X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    Function.Bijective fun m : MonObj X.obj => @monObj C _ _ U R X m := by
  refine ⟨fun m m' h => MonObj.ext _ _ (congrArg (fun n => n.mul.hom) h), fun n => ?_⟩
  have h₁ : n.one.hom ▷ X.obj ≫ n.mul.hom = R.i ▷ X.obj ≫ (λ_ X.obj).hom :=
    congrArg (fun f => f.hom) n.one_mul
  have h₂ : X.obj ◁ n.one.hom ≫ n.mul.hom = X.obj ◁ R.i ≫ (ρ_ X.obj).hom :=
    congrArg (fun f => f.hom) n.mul_one
  have h₃ := X.property.1
  have h₄ := X.property.2
  rw [comp_whiskerRight] at h₃
  rw [MonoidalCategory.whiskerLeft_comp] at h₄
  refine ⟨{ one := R.r ≫ n.one.hom
            mul := n.mul.hom
            one_mul := ?_
            mul_one := ?_
            mul_assoc := congrArg (fun f => f.hom) n.mul_assoc }, MonObj.ext _ _ rfl⟩
  · rw [comp_whiskerRight, Category.assoc, h₁, reassoc_of% h₃]
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h₂, reassoc_of% h₄]

/-- A morphism of the component is a morphism of algebra objects there exactly when it is one in
`C`. -/
theorem isMonHom_iff {A B : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory}
    [MonObj A.obj] [MonObj B.obj] (f : A ⟶ B) :
    (letI := monObj R A; letI := monObj R B; IsMonHom f) ↔ IsMonHom f.hom := by
  let := monObj R A
  let := monObj R B
  constructor
  · intro h
    have h₁ : (R.i ≫ η[A.obj]) ≫ f.hom = R.i ≫ η[B.obj] :=
      congrArg (fun f => f.hom) h.one_hom
    refine ⟨?_, congrArg (fun f => f.hom) h.mul_hom⟩
    rw [← idem_comp_one R A.property, ← idem_comp_one R B.property, ← h₁]
    simp only [Category.assoc]
  · intro h
    refine ⟨ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ h.mul_hom⟩
    change (R.i ≫ η[A.obj]) ≫ f.hom = R.i ≫ η[B.obj]
    rw [Category.assoc, h.one_hom]

/-- The summand `U` of the unit object is an algebra object of `C`: its unit is the projection of
the unit object to `U`, its multiplication the canonical isomorphism `U ⊗ U ≅ U`. The algebra
object of the component that it gives is the unit object of the component with its structure of an
algebra object. -/
theorem exists_monObj_eq_unit :
    ∃ m : MonObj U, m.one = R.r ∧ m.mul = R.i ▷ U ≫ (λ_ U).hom ∧
      @monObj C _ _ U R (𝟙_ _) m = inferInstanceAs (MonObj (𝟙_ _)) := by
  obtain ⟨m, hm⟩ := (bijective R (𝟙_ _)).2 (inferInstanceAs (MonObj (𝟙_ _)))
  have h₁ : R.i ≫ m.one = 𝟙 U := congrArg (fun n => n.one.hom) hm
  refine ⟨m, ?_, congrArg (fun n => n.mul.hom) hm, hm⟩
  rw [← @idem_comp_one C _ _ U R U (componentSubcategory_retract R) m, h₁, Category.comp_id]

/-- For the whole unit object as its own summand, the unit and the multiplication are those of the
algebra object of `C`. -/
theorem refl_one_mul (A : (componentSubcategory ((Retract.refl (𝟙_ C)).r ≫ (Retract.refl (𝟙_ C)).i)
      ((Retract.refl (𝟙_ C)).r ≫ (Retract.refl (𝟙_ C)).i)).FullSubcategory) [MonObj A.obj] :
    (monObj (Retract.refl (𝟙_ C)) A).one.hom = η[A.obj] ∧
      (monObj (Retract.refl (𝟙_ C)) A).mul.hom = μ[A.obj] :=
  ⟨Category.id_comp _, rfl⟩

end General

section Product

open ComponentCategorySanity ZeroObject

variable (C₁ : Type u) [Category.{v} C₁] [MonoidalCategory C₁]
  (C₂ : Type u) [Category.{v} C₂] [MonoidalCategory C₂] [Preadditive C₂] [HasZeroObject C₂]
  [MonoidalPreadditive C₂]

/-- In the direct sum `C₁ × C₂` an algebra object `A` of `C₁` gives an algebra object `(A, 0)`,
which lies in the component of the summand `(𝟙, 0)` of the unit object `(𝟙, 𝟙)`. The projection to
`C₁`, an equivalence of this component with `C₁`, carries the algebra object of the component back
to `A`. -/
theorem exists_fst (A : C₁) [MonObj A] :
    ∃ m : MonObj ((A, 0) : C₁ × C₂),
      ∃ h : componentSubcategory ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i)
        ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i) ((A, 0) : C₁ × C₂),
      (fstComponent C₁ C₂).map (@monObj _ _ _ _ (fstRetract C₁ C₂) ⟨(A, 0), h⟩ m).one = η[A] ∧
      (fstComponent C₁ C₂).map (@monObj _ _ _ _ (fstRetract C₁ C₂) ⟨(A, 0), h⟩ m).mul = μ[A] := by
  have hz : ∀ {X : C₂} (f g : X ⟶ 0), f = g := fun f g => (isZero_zero C₂).eq_of_tgt f g
  exact ⟨{ one := Prod.mkHom η[A] 0
           mul := Prod.mkHom μ[A] 0
           one_mul := Prod.ext (MonObj.one_mul A) (hz _ _)
           mul_one := Prod.ext (MonObj.mul_one A) (hz _ _)
           mul_assoc := Prod.ext (MonObj.mul_assoc A) (hz _ _) },
    (fstRetract_mem_iff C₁ C₂ A 0).2 (isZero_zero C₂), Category.id_comp _, rfl⟩

/-- An algebra object `(A, B)` of `C₁ × C₂` with `B` not zero does not lie in the component of
`(𝟙, 0)`. If the unit object of `C₂` is not zero, the unit object of `C₁ × C₂` is an example. -/
theorem unit_not_mem (h : ¬ IsZero (𝟙_ C₂)) :
    ¬ componentSubcategory ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i)
        ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i) (𝟙_ (C₁ × C₂)) :=
  fun hm => h ((fstRetract_mem_iff C₁ C₂ _ _).1 hm)

end Product

end Published2.ComponentAlgebra.Sanity
