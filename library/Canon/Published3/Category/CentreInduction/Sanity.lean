/-
Tests for induction to the Drinfeld centre.
-/
import Canon.CategoryTheory.Monoidal.Center.InducedObject
import Canon.Lemmas.Center.ForgetMultiplicity
import Canon.Lemmas.Links3.Category.InductionMap
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.SemisimpleSpherical
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Published2.DrinfeldCenter.Induction
import Canon.Published3.Category.CentreInduction
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section

namespace Published3.DrinfeldCenter.InductionSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat.DrinfeldCenter

universe w v u

section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [HasFiniteBiproducts C] {ι : Type*} [Fintype ι] {S : ι → C}
  (hS : IsSplittingFamily k S)

/-- The object of `C` below the induced object. -/
theorem forget_obj_induction_obj (V : C) :
    (forget C).obj ((induction hS).obj V) = ⨁ fun i => S i ⊗ V ⊗ (S i)ᘁ :=
  rfl

/-- Induction is left adjoint to forgetting the half-braidings. -/
theorem nonempty_adjunction : Nonempty (induction hS ⊣ forget C) := by
  unfold induction
  exact ⟨Adjunction.adjunctionOfEquivLeft _ _⟩

/-- **Link.**  Induction is isomorphic to `Published2.DrinfeldCenter.induction`, the chosen left
adjoint of the functor that forgets the half-braidings. -/
theorem nonempty_iso [(forget C).IsRightAdjoint] :
    Nonempty (induction hS ≅ Published2.DrinfeldCenter.induction C) := by
  obtain ⟨a⟩ := nonempty_adjunction hS
  exact ⟨a.leftAdjointUniq (Adjunction.ofIsRightAdjoint (forget C))⟩

/-- The value at `V` is the object of the centre that is induced from `V`. -/
theorem exists_isInducedObject (V : C) :
    ∃ i : V ⟶ (forget C).obj ((induction hS).obj V),
      Center.IsInducedObject ((induction hS).obj V) i := by
  obtain ⟨a⟩ := nonempty_adjunction hS
  refine ⟨a.unit.app V, fun Z => ?_⟩
  exact (a.homEquiv V Z).bijective

/-- On the objects of `C` a morphism is induced on each summand. -/
theorem forget_map_induction_map {V V' : C} (f : V ⟶ V') :
    (forget C).map ((induction hS).map f) = biproduct.map fun i => S i ◁ f ▷ (S i)ᘁ := by
  let _ := PivotalCategoryB.rigidCategory C
  let _ := fun i => PivotalCategoryB.leftDualPairing (S i)
  have h : CenterInduction.IsSplitSemisimple k fun i => (S i)ᘁ :=
    isSplitSemisimple_dual (isSplitSemisimple_of_isSplittingFamily hS)
  refine Eq.trans ?_ (adjHom_comp_inductionUnit S h f)
  exact congrArg (fun u => CenterInduction.adjHom S V (CenterInduction.halfBraiding S V' h) (f ≫ u))
    (Category.comp_id (CenterInduction.inductionUnit S V' h))

/-- The endomorphisms of the object induced from the unit form a space whose dimension is the number
of simple objects. -/
theorem finrank_end_induction_unit :
    Module.finrank k (End ((induction hS).obj (𝟙_ C))) = Fintype.card ι := by
  let _ := PivotalCategoryB.rigidCategory C
  let _ := fun i => PivotalCategoryB.leftDualPairing (S i)
  have h : CenterInduction.IsSplitSemisimple k fun i => (S i)ᘁ :=
    isSplitSemisimple_dual (isSplitSemisimple_of_isSplittingFamily hS)
  have h1 : ∀ i, Module.finrank k (𝟙_ C ⟶ S i ⊗ 𝟙_ C ⊗ (S i)ᘁ) = 1 := fun i => by
    rw [(Linear.homCongr k (Iso.refl (𝟙_ C)) (whiskerLeftIso (S i) (λ_ (S i)ᘁ))).finrank_eq,
      ((Semisimple.tensorRightHomLinearEquiv (k := k) (𝟙_ C) (S i) (S i)ᘁ (S i)).symm.trans
        (Linear.homCongr k (λ_ (S i)) (Iso.refl (S i)))).finrank_eq]
    exact (isSimpleObject_iff_finrank _).1 (hS.isSimpleObject i)
  have h2 : ∀ i, Module.Finite k (𝟙_ C ⟶ S i ⊗ 𝟙_ C ⊗ (S i)ᘁ) := fun i =>
    Module.finite_of_finrank_eq_succ (h1 i)
  refine (CenterInduction.finrank_induction_hom S h ((induction hS).obj (𝟙_ C))).trans ?_
  refine (Semisimple.finrank_hom_biproduct_eq_sum (k := k) (fun i => S i ⊗ 𝟙_ C ⊗ (S i)ᘁ)
    (𝟙_ C)).trans ?_
  simp [h1]

end

/-- For vector spaces graded by a finite group the one-dimensional object of degree `h` induces the
sum of the one-dimensional objects whose degrees are the conjugates of `h`. -/
theorem nonempty_forget_obj_induction_single_iso {k : Type u} [Field k] {G : Type v} [Group G]
    [Fintype G] {ω : groupCohomology.mulCocycles₃ G kˣ} (h : G) :
    Nonempty ((forget (TensorCat.VecG k ω)).obj
        ((induction TensorCat.VecG.isSplittingFamily_single).obj (TensorCat.VecG.single k ω h)) ≅
      ⨁ fun g : G => TensorCat.VecG.single k ω (g * (h * g⁻¹))) := by
  have e : ∀ g : G, Nonempty (TensorCat.VecG.single k ω g ⊗ TensorCat.VecG.single k ω h ⊗
      (TensorCat.VecG.single k ω g)ᘁ ≅ TensorCat.VecG.single k ω (g * (h * g⁻¹))) := fun g => by
    obtain ⟨a⟩ := TensorCat.VecG.nonempty_rightDual_single_iso (k := k) (ω := ω) g
    obtain ⟨b⟩ := TensorCat.VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω) h g⁻¹
    obtain ⟨c⟩ := TensorCat.VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω) g (h * g⁻¹)
    exact ⟨whiskerLeftIso _ (whiskerLeftIso _ a ≪≫ b) ≪≫ c⟩
  exact ⟨biproduct.mapIso fun g => (e g).some⟩

end Published3.DrinfeldCenter.InductionSanity

end
