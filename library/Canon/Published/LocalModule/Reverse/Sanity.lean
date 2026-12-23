/-
Tests for local modules for the reversed braiding.
-/
import Canon.Lemmas.TensorCat.ToricRep
import Canon.Published.LocalModule.Reverse

/-!
# Tests for local modules for the reversed braiding

* The identification does not change the underlying object, the action or the underlying morphism, and it
  is an equivalence.
* Its comparison isomorphisms carry the projection `M ⊗ N ⟶ M ⊗_A N` for the reversed braiding to the
  projection for the given braiding. No other family of comparison morphisms does so.
* It carries the inverse of the braiding of local modules to the braiding for the reversed braiding.
* In the toric code it does not carry the braiding of the two lines `e` and `m` to the braiding for the
  reversed braiding, so the reversal of the braiding of local modules is needed.
-/

namespace Published.LocalModule

namespace ReverseSanity

open CategoryTheory MonoidalCategory Limits MonObj TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Value. The identification keeps the underlying objects and morphisms. -/
theorem reverse_comp_forget (A : C) [MonObj A] :
    reverse A ⋙ @LocalMod.forget C _ _ (reverseBraiding C) A _ = LocalMod.forget A :=
  rfl

/-- Value. The identification keeps the action. -/
theorem reverse_obj_act (A : C) [MonObj A] (M : LocalMod A) :
    @LocalMod.act C _ _ (reverseBraiding C) A _ ((reverse A).obj M) = M.act :=
  rfl

/-- Property. The identification is an equivalence of categories. -/
theorem reverse_isEquivalence (A : C) [MonObj A] : (reverse A).IsEquivalence :=
  inferInstance

/-- An object as a module over the unit object. -/
abbrev unitModule (X : C) : LocalMod (𝟙_ C) where
  X := X
  act := (ρ_ X).hom
  act_one := by
    change X ◁ 𝟙 _ ≫ _ = _
    simp
  act_mul := by
    change X ◁ (λ_ _).hom ≫ _ = _
    monoidal
  act_local := by simp

/-- The identity of `X ⊗ Y` is balanced over the unit object. -/
theorem unitModule_condition (X Y : C) :
    (unitModule X).act ▷ Y ≫ 𝟙 (X ⊗ Y) = (α_ X (𝟙_ C) Y).hom ≫
      X ◁ ((β_ (𝟙_ C) Y).hom ≫ (unitModule Y).act) ≫ 𝟙 (X ⊗ Y) := by
  change (ρ_ X).hom ▷ Y ≫ _ = _ ≫ X ◁ (_ ≫ (ρ_ Y).hom) ≫ _
  simp

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable {A : C} [MonObj A] [IsCommMonObj A]

attribute [local instance] isCommMonObj_reverseBraiding

/-- The comparison of the tensor products of the braided structure. -/
noncomputable abbrev comparison (M N : LocalMod A) :
    (reverse A).obj M ⊗ (reverse A).obj N ⟶ (reverse A).obj (M ⊗ N) :=
  (reverseBraided A).toMonoidal.toLaxMonoidal.μ M N

/-- Property. The comparison carries the projection onto the tensor product over `A` for the reversed
braiding to the projection for the given braiding. -/
theorem tensorπ_comparison (M N : LocalMod A) :
    @LocalMod.tensorπ C _ _ (reverseBraiding C) A _ _ _ _ _ ((reverse A).obj M)
      ((reverse A).obj N) ≫ ((reverseBraided A).toMonoidal.toLaxMonoidal.μ M N).1 =
        LocalMod.tensorπ M N :=
  @IsLaxLift.tensorπ_tensorIso C _ _ (reverseBraiding C) A _ _ _ _ _ _ _ _ (reverse A) _
    isLaxLift_reverse M N

/-- Property. A morphism that carries the projection for the reversed braiding to the projection for the
given braiding is the comparison. -/
theorem eq_comparison (M N : LocalMod A)
    (f : (reverse A).obj M ⊗ (reverse A).obj N ⟶ (reverse A).obj (M ⊗ N))
    (h : @LocalMod.tensorπ C _ _ (reverseBraiding C) A _ _ _ _ _ ((reverse A).obj M)
      ((reverse A).obj N) ≫ f.1 = LocalMod.tensorπ M N) : f = comparison M N := by
  refine Subtype.ext ?_
  have : Epi (@LocalMod.tensorπ C _ _ (reverseBraiding C) A _ _ _ _ _ ((reverse A).obj M)
      ((reverse A).obj N)) := @LocalMod.epi_tensorπ C _ _ (reverseBraiding C) A _ _ _ _ _ _ _
  exact this.left_cancellation _ _ (h.trans (tensorπ_comparison M N).symm)

/-- Property. The identification carries the inverse of the braiding of local modules to the braiding of
local modules for the reversed braiding. -/
theorem comparison_braiding (M N : LocalMod A) :
    comparison M N ≫ (reverse A).map (β_ N M).inv =
      (β_ ((reverse A).obj M) ((reverse A).obj N)).hom ≫ comparison N M :=
  letI := reverseBraiding (LocalMod A)
  letI := reverseBraided A
  Functor.LaxBraided.braided (F := reverse A) M N

/-- Property. If the comparison carried the braiding of local modules over the unit object to the braiding
for the reversed braiding, then the ambient category would be symmetric. -/
theorem braiding_comp_braiding (h : ∀ M N : LocalMod (𝟙_ C),
    comparison M N ≫ (reverse _).map (β_ M N).hom =
      (β_ ((reverse _).obj M) ((reverse _).obj N)).hom ≫ comparison N M) (X Y : C) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  have : IsIso (comparison (unitModule X) (unitModule Y)) :=
    let := reverseBraiding (LocalMod (𝟙_ C))
    let := reverseBraided (𝟙_ C)
    inferInstanceAs (IsIso (Functor.LaxMonoidal.μ (reverse (𝟙_ C)) _ _))
  have h₁ : (β_ (unitModule X) (unitModule Y)).hom = (β_ (unitModule Y) (unitModule X)).inv :=
    (reverse (𝟙_ C)).map_injective ((cancel_epi (comparison _ _)).1
      ((h _ _).trans (comparison_braiding _ _).symm))
  have h₂ : LocalMod.tensorπ (unitModule X) (unitModule Y) ≫
      (β_ (unitModule X) (unitModule Y)).hom.1 =
      (β_ X Y).hom ≫ LocalMod.tensorπ (unitModule Y) (unitModule X) :=
    LocalMod.tensorπ_braiding (unitModule X) (unitModule Y)
  have h₃ : LocalMod.tensorπ (unitModule X) (unitModule Y) ≫
      (β_ (unitModule Y) (unitModule X)).inv.1 =
      (β_ Y X).inv ≫ LocalMod.tensorπ (unitModule Y) (unitModule X) :=
    tensorπ_braiding_inv (unitModule X) (unitModule Y)
  have h₄ : LocalMod.tensorπ (unitModule Y) (unitModule X) ≫
      LocalMod.tensorDesc (𝟙 (Y ⊗ X)) (unitModule_condition Y X) = 𝟙 (Y ⊗ X) :=
    LocalMod.tensorπ_desc _ _
  rw [h₁, h₃] at h₂
  have h₅ : (β_ Y X).inv = (β_ X Y).hom := by
    simpa [h₄] using congrArg (· ≫ LocalMod.tensorDesc (𝟙 (Y ⊗ X)) (unitModule_condition Y X)) h₂
  rw [← h₅, Iso.inv_hom_id]

/-- Example. In the toric code the comparison does not carry the braiding of local modules to the braiding
of local modules for the reversed braiding. -/
theorem toric_comparison_braiding_ne : ¬ ∀ M N : LocalMod (𝟙_ ToricRep),
    comparison M N ≫ (reverse _).map (β_ M N).hom =
      (β_ ((reverse _).obj M) ((reverse _).obj N)).hom ≫ comparison N M := fun h =>
  ToricRep.neg_id_e_m_ne (ToricRep.braiding_e_m_comp_braiding_m_e.symm.trans
    (braiding_comp_braiding h ToricRep.e ToricRep.m))

end ReverseSanity

end Published.LocalModule
