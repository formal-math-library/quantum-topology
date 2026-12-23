import Canon.TensorCat.QuotientCategory
import Canon.TensorCat.QuotientBraided
import Canon.TensorCat.QuotientPivotal
import Canon.TensorCat.TensorIdeal.Sanity

/-!
# Tests for the quotient monoidal category with its quotient functor

* `quotientCategory_eq`: the two components are the quotient by the tensor ideal and its
  quotient monoidal functor.
* `quotientCategory_obj_bijective`: the objects of the quotient are those of the category.
* `quotientCategory_map_surjective_and_eq_iff`, `nonempty_quotientCategory_linearEquiv`,
  `exists_quotientCategory_linearEquiv_mk`: the morphisms of the quotient from `X` to `Y` are
  the quotient of the space of morphisms of the category by the members of the ideal, through
  the quotient functor.
* `quotientCategory_map_add_and_smul`: the quotient functor is linear on morphisms.
* `quotientCategory_map_tensor`, `quotientCategory_map_associator_and_unitors`,
  `quotientCategory_μ_and_ε`: the tensor product is computed on representatives, the rest of
  the monoidal structure is the image of that of the category, and the quotient functor is a
  strict monoidal functor.
* `existsUnique_quotientCategory_comp`: the universal property of the quotient functor.
* `exists_quotientCategory_exactPairing`, `exists_quotientCategory_braidedCategory`,
  `quotientCategory_map_braiding_comp`: duals, a braiding and a symmetry of the category pass
  to the quotient, as the images of those of the category.
* `quotientCategory_map_injective_of_bot`, `quotientCategory_subsingleton_of_top`: the quotient
  by the zero ideal identifies nothing, and the quotient by all morphisms identifies all
  parallel morphisms.
* `quotientCategory_thresholdIdeal_map_eq_zero`, `quotientCategory_thresholdIdeal_end_injective`:
  in the quotient of the linear category of the integers by the morphisms between different
  objects the generator from `0` to `1` becomes zero and the endomorphisms survive.
-/

namespace CategoryTheory

namespace QuotientCategorySanity

open MonoidalCategory TensorCat TensorIdealSanity

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The first component is the quotient by the tensor ideal, and the second is its quotient
monoidal functor. -/
theorem quotientCategory_eq (I : TensorIdeal k C) :
    I.quotientCategory.1 = I.Quotient ∧ I.quotientCategory.2 = I.quotientMonoidalFunctor :=
  ⟨rfl, rfl⟩

/-- The quotient functor is a bijection on objects: the objects of the quotient are the
objects of the category. -/
theorem quotientCategory_obj_bijective (I : TensorIdeal k C) :
    Function.Bijective I.quotientCategory.2.1.obj :=
  ⟨fun _ _ h => congrArg CategoryTheory.Quotient.as h, I.quotientFunctor_obj_surjective⟩

/-- The quotient functor is surjective on morphisms, and it identifies two morphisms exactly
when their difference is a member of the ideal. -/
theorem quotientCategory_map_surjective_and_eq_iff (I : TensorIdeal k C) (X Y : C) :
    Function.Surjective (I.quotientCategory.2.1.map : (X ⟶ Y) → _) ∧
      ∀ f g : X ⟶ Y,
        I.quotientCategory.2.1.map f = I.quotientCategory.2.1.map g ↔ f - g ∈ I.hom X Y :=
  ⟨I.quotientFunctor_map_surjective X Y, I.quotientFunctor_map_eq_iff⟩

/-- The morphisms of the quotient from `X` to `Y` are the quotient of the space of morphisms
of the category by the subspace of the members of the ideal. -/
theorem nonempty_quotientCategory_linearEquiv (I : TensorIdeal k C) (X Y : C) :
    Nonempty (((X ⟶ Y) ⧸ I.hom X Y) ≃ₗ[k]
      (I.quotientCategory.2.1.obj X ⟶ I.quotientCategory.2.1.obj Y)) := by
  let φ : (X ⟶ Y) →ₗ[k] (I.quotientCategory.2.1.obj X ⟶ I.quotientCategory.2.1.obj Y) :=
    I.quotientFunctor.mapLinearMap k
  have hker : LinearMap.ker φ = I.hom X Y := by
    ext f
    exact I.quotientFunctor_map_eq_zero_iff f
  have hsurj : Function.Surjective φ := I.quotientFunctor_map_surjective X Y
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩

/-- The identification of the morphisms of the quotient with the quotient space is the one
given by the quotient functor: there is a linear equivalence from the quotient of the space of
morphisms by the members of the ideal that sends the class of a morphism to its image under
the quotient functor. -/
theorem exists_quotientCategory_linearEquiv_mk (I : TensorIdeal k C) (X Y : C) :
    ∃ e : ((X ⟶ Y) ⧸ I.hom X Y) ≃ₗ[k]
        (I.quotientCategory.2.1.obj X ⟶ I.quotientCategory.2.1.obj Y),
      ∀ f : X ⟶ Y, e (Submodule.Quotient.mk f) = I.quotientCategory.2.1.map f := by
  let φ : (X ⟶ Y) →ₗ[k] (I.quotientCategory.2.1.obj X ⟶ I.quotientCategory.2.1.obj Y) :=
    I.quotientFunctor.mapLinearMap k
  have hker : LinearMap.ker φ = I.hom X Y := by
    ext f
    exact I.quotientFunctor_map_eq_zero_iff f
  have hsurj : Function.Surjective φ := I.quotientFunctor_map_surjective X Y
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj),
    fun f => rfl⟩

/-- The quotient functor is linear on morphisms: it sends sums to sums and scalar multiples to
scalar multiples. -/
theorem quotientCategory_map_add_and_smul (I : TensorIdeal k C) {X Y : C} (f g : X ⟶ Y)
    (c : k) :
    I.quotientCategory.2.1.map (f + g) =
        I.quotientCategory.2.1.map f + I.quotientCategory.2.1.map g ∧
      I.quotientCategory.2.1.map (c • f) = c • I.quotientCategory.2.1.map f :=
  ⟨I.quotientFunctor.map_add, I.quotientFunctor.map_smul c f⟩

/-- The quotient functor sends tensor products of objects and of morphisms to tensor products,
and the unit object to the unit object: the tensor product of the quotient is computed on
representatives. -/
theorem quotientCategory_map_tensor (I : TensorIdeal k C) {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) :
    I.quotientCategory.2.1.obj (X₁ ⊗ X₂) =
        I.quotientCategory.2.1.obj X₁ ⊗ I.quotientCategory.2.1.obj X₂ ∧
      I.quotientCategory.2.1.obj (𝟙_ C) = 𝟙_ I.quotientCategory.1 ∧
      I.quotientCategory.2.1.map (f ⊗ₘ g) =
        I.quotientCategory.2.1.map f ⊗ₘ I.quotientCategory.2.1.map g :=
  ⟨rfl, rfl, I.quotientFunctor_map_tensorHom f g⟩

/-- The associator and the unitors of the quotient are the images of those of the category. -/
theorem quotientCategory_map_associator_and_unitors (I : TensorIdeal k C) (X Y Z : C) :
    I.quotientCategory.2.1.map (α_ X Y Z).hom =
        (α_ (I.quotientCategory.2.1.obj X) (I.quotientCategory.2.1.obj Y)
          (I.quotientCategory.2.1.obj Z)).hom ∧
      I.quotientCategory.2.1.map (λ_ X).hom = (λ_ (I.quotientCategory.2.1.obj X)).hom ∧
      I.quotientCategory.2.1.map (ρ_ X).hom = (ρ_ (I.quotientCategory.2.1.obj X)).hom :=
  ⟨rfl, rfl, rfl⟩

/-- The monoidal structure of the quotient functor is strict: its structure morphisms are
identities. -/
theorem quotientCategory_μ_and_ε (I : TensorIdeal k C) (X Y : C) :
    @Functor.LaxMonoidal.μ _ _ _ _ _ _ I.quotientCategory.2.1
        I.quotientCategory.2.2.toLaxMonoidal X Y = 𝟙 (I.quotientCategory.2.1.obj (X ⊗ Y)) ∧
      @Functor.LaxMonoidal.ε _ _ _ _ _ _ I.quotientCategory.2.1
        I.quotientCategory.2.2.toLaxMonoidal = 𝟙 (I.quotientCategory.2.1.obj (𝟙_ C)) :=
  ⟨rfl, rfl⟩

/-- The universal property of the quotient: a functor that identifies the morphisms that
differ by a member of the ideal factors through the quotient functor, in exactly one way. -/
theorem existsUnique_quotientCategory_comp (I : TensorIdeal k C) {D : Type u} [Category.{v} D]
    (F : C ⥤ D)
    (hF : ∀ (X Y : C) (f g : X ⟶ Y), f - g ∈ I.hom X Y → F.map f = F.map g) :
    ∃! G : I.quotientCategory.1 ⥤ D, I.quotientCategory.2.1 ⋙ G = F :=
  ⟨CategoryTheory.Quotient.lift I.homRel F (fun X Y f g h => hF X Y f g h),
    CategoryTheory.Quotient.lift_spec I.homRel F (fun X Y f g h => hF X Y f g h),
    fun G hG => CategoryTheory.Quotient.lift_unique I.homRel F
      (fun X Y f g h => hF X Y f g h) G hG⟩

/-- Duals pass to the quotient: the image of a right dual of an object is a right dual of its
image, with the images of the evaluation and of the coevaluation. -/
theorem exists_quotientCategory_exactPairing [RightRigidCategory C] (I : TensorIdeal k C)
    (X : C) :
    ∃ p : ExactPairing (I.quotientCategory.2.1.obj X) (I.quotientCategory.2.1.obj (Xᘁ)),
      p.evaluation' = I.quotientCategory.2.1.map (ε_ X (Xᘁ)) ∧
        p.coevaluation' = I.quotientCategory.2.1.map (η_ X (Xᘁ)) :=
  ⟨(I.quotientRightRigid.rightDual (I.quotientFunctor.obj X)).exact, rfl, rfl⟩

/-- A braiding passes to the quotient: the quotient of a braided category has a braiding
whose components are the images of the braidings of the category. -/
theorem exists_quotientCategory_braidedCategory [BraidedCategory C] (I : TensorIdeal k C) :
    ∃ b : BraidedCategory I.quotientCategory.1, ∀ X Y : C,
      (b.braiding (I.quotientCategory.2.1.obj X) (I.quotientCategory.2.1.obj Y)).hom =
        I.quotientCategory.2.1.map (β_ X Y).hom :=
  ⟨TensorIdeal.Quotient.braidedCategory I, fun _ _ => rfl⟩

/-- A symmetry passes to the quotient: the images of the braidings of a symmetric category
are inverse to their transposes. -/
theorem quotientCategory_map_braiding_comp [SymmetricCategory C] (I : TensorIdeal k C)
    (X Y : C) :
    I.quotientCategory.2.1.map (β_ X Y).hom ≫ I.quotientCategory.2.1.map (β_ Y X).hom =
      𝟙 (I.quotientCategory.2.1.obj (X ⊗ Y)) := by
  rw [← Functor.map_comp, SymmetricCategory.symmetry, Functor.map_id]

/-- The quotient by the zero ideal has the morphisms of the category: the quotient functor is
faithful. -/
theorem quotientCategory_map_injective_of_bot (I : TensorIdeal k C)
    (h : ∀ X Y : C, I.hom X Y = ⊥) (X Y : C) :
    Function.Injective (I.quotientCategory.2.1.map : (X ⟶ Y) → _) := fun f g hfg => by
  have := (I.quotientFunctor_map_eq_iff f g).1 hfg
  rw [h, Submodule.mem_bot] at this
  exact sub_eq_zero.1 this

/-- In the quotient by the ideal of all morphisms any two parallel morphisms are equal. -/
theorem quotientCategory_subsingleton_of_top (I : TensorIdeal k C)
    (h : ∀ X Y : C, I.hom X Y = ⊤) (X Y : I.quotientCategory.1) : Subsingleton (X ⟶ Y) := by
  refine ⟨fun f g => ?_⟩
  obtain ⟨f', rfl⟩ := I.quotientFunctor_map_surjective X.as Y.as f
  obtain ⟨g', rfl⟩ := I.quotientFunctor_map_surjective X.as Y.as g
  refine (I.quotientFunctor_map_eq_iff f' g').2 ?_
  rw [h]
  exact Submodule.mem_top

end General

section Models

variable (k : Type) [Field k]

/-- In the quotient of the linear category of the integers by the ideal of threshold `1`
every morphism between different objects becomes zero, in particular the generator from `0`
to `1`. -/
theorem quotientCategory_thresholdIdeal_map_eq_zero {X Y : LinInt k} (h : X.as ≠ Y.as)
    (f : X ⟶ Y) : (thresholdIdeal k 1).quotientCategory.2.1.map f = 0 := by
  refine ((thresholdIdeal k 1).quotientFunctor_map_eq_zero_iff f).2 ?_
  rw [mem_thresholdIdeal_iff]
  by_cases hle : X.as ≤ Y.as
  · exact Or.inl (by
      simp only [Nat.cast_one]
      omega)
  · exact Or.inr (HomSystem.eq_zero_of_not_le f hle)

/-- In the quotient of the linear category of the integers by the ideal of threshold `1` the
endomorphisms of every object survive: the quotient functor is injective on them. -/
theorem quotientCategory_thresholdIdeal_end_injective (X : LinInt k) :
    Function.Injective ((thresholdIdeal k 1).quotientCategory.2.1.map : (X ⟶ X) → _) := by
  intro f g hfg
  have := ((thresholdIdeal k 1).quotientFunctor_map_eq_iff f g).1 hfg
  rw [mem_thresholdIdeal_iff] at this
  rcases this with h | h
  · simp at h
  · exact sub_eq_zero.1 h

end Models

end QuotientCategorySanity

end CategoryTheory
