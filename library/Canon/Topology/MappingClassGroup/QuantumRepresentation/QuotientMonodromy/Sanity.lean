import Canon.Lemmas.ComplementaryLemmas.QuotientMonodromy
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Monodromy
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Thirteen
import Canon.TensorCat.ThreeModular

/-!
# Tests for the monodromies of a quotient of the coend

* Properties: the monodromies of a quotient are unique; on the morphisms `𝟙 ⟶ f ⊗ Y` the right
  monodromy is the inverse twist of `Y`; for the coend as a quotient of itself they are the official
  monodromies of the coend.
* Examples: the coend of a rigid braided category; in a symmetric category the unit object as a
  quotient of the coend by its counit.
* Non-example: for the modular category of `ℤ/3` the identity is not the monodromy of the coend.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat ComplementaryLemmas

universe v₁ v₂ u₁ u₂

namespace ComplementaryLemmas.QuotientMonodromyTest

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {ι : C ⥤ D} [ι.Monoidal] {F : D} {f : C}

/-- Property: the monodromy of a quotient of the coend is unique. -/
theorem isQuotientMonodromy_unique [LeftRigidCategory C] [ι.Faithful]
    {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {π : F ⟶ ι.obj f} {Ω Ω' : f ⊗ f ≅ f ⊗ f}
    (h : IsQuotientMonodromy ι i π Ω) (h' : IsQuotientMonodromy ι i π Ω') : Ω = Ω' :=
  h.unique h'

/-- Property: the right monodromy of a quotient of the coend and an object is unique. -/
theorem isQuotientRightMonodromy_unique [LeftRigidCategory C] [ι.Faithful]
    {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {π : F ⟶ ι.obj f} {X : C} {Ω Ω' : f ⊗ X ≅ f ⊗ X}
    (h : IsQuotientRightMonodromy ι i π X Ω) (h' : IsQuotientRightMonodromy ι i π X Ω') : Ω = Ω' :=
  h.unique h'

/-- Property: on the morphisms `𝟙 ⟶ f ⊗ Y` the right monodromy is the inverse twist of `Y`. -/
theorem comp_twist [RigidCategory C] [ι.Full] [ι.Faithful]
    {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {π : F ⟶ ι.obj f} {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    {Ω : ∀ X : C, f ⊗ X ≅ f ⊗ X} (hΩ : ∀ X, IsQuotientRightMonodromy ι i π X (Ω X)) {Y : C}
    (v : 𝟙_ C ⟶ f ⊗ Y) : v ≫ f ◁ θ.hom.app Y ≫ (Ω Y).hom = v :=
  IsQuotientRightMonodromy.comp_twist hθ hΩ v

end General

section Coend

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Property (a perfect modular category, where `f` is the coend `F`): the monodromies of the coend
as a quotient of itself are the official ones. -/
theorem isQuotientMonodromy_id_iff [BraidedCategory C] [LeftRigidCategory C] {F : C}
    {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} (Ω : F ⊗ F ≅ F ⊗ F) (X : C) (Ω' : F ⊗ X ≅ F ⊗ X) :
    (IsQuotientMonodromy (𝟭 C) i (𝟙 F) Ω ↔ IsCoendMonodromy (𝟭 C) F i Ω.hom) ∧
      (IsQuotientRightMonodromy (𝟭 C) i (𝟙 F) X Ω' ↔ IsRightMonodromy (𝟭 C) F i X Ω'.hom) :=
  ⟨isQuotientMonodromy_id, isQuotientRightMonodromy_id⟩

/-- Example: the coend of a rigid braided category, as a quotient of itself, has both
monodromies. -/
theorem exists_of_isDualCoend [BraidedCategory C] [RigidCategory C] {F : C}
    {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) :
    (∃ Ω, IsQuotientMonodromy (𝟭 C) i (𝟙 F) Ω) ∧
      ∀ X : C, ∃ Ω, IsQuotientRightMonodromy (𝟭 C) i (𝟙 F) X Ω :=
  ⟨(StatementNotions.exists_coendMonodromyIso hF).imp fun _ => isQuotientMonodromy_id.2,
    fun X => (StatementNotions.exists_rightMonodromyIso hF X).imp fun _ =>
      isQuotientRightMonodromy_id.2⟩

/-- Example (a quotient smaller than the coend): in a symmetric category the pairing of the coend
factors through its counit `ε : F ⟶ 𝟙`, so that `f` is the unit object; its monodromies are the
identities. -/
theorem isQuotientMonodromy_counit [SymmetricCategory C] [RigidCategory C] {F : C}
    {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {ε : F ⟶ 𝟙_ C} (hε : IsCoendCounit (𝟭 C) F i ε) :
    IsQuotientMonodromy (𝟭 C) i ε (Iso.refl _) ∧
      ∀ X : C, IsQuotientRightMonodromy (𝟭 C) i ε X (Iso.refl _) := by
  have hepi : Epi ε := by
    let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
    let a : 𝟙_ C ⟶ (ᘁ(𝟙_ C) : C) := η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom
    have hc : (a ≫ (λ_ _).inv) ≫ i (𝟙_ C) ≫ ε = 𝟙 _ := by
      have he : i (𝟙_ C) ≫ ε = ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) := by simpa using hε.2 (𝟙_ C)
      calc _ = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (α_ _ _ _).inv ≫
              ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ _).hom := by
            rw [he]; simp only [a, unitors_equal]; monoidal
        _ = 𝟙 _ := by rw [ExactPairing.coevaluation_evaluation]; simp
    exact (SplitEpi.mk ((a ≫ (λ_ _).inv) ≫ i (𝟙_ C)) (by rw [Category.assoc, hc])).epi
  obtain ⟨Ω, hΩ⟩ := StatementNotions.exists_coendMonodromyIso hε.1
  exact ⟨⟨hepi, 𝟙 _, ⟨hε.1, hΩ.2.1, fun L M => by simp [onTensor]⟩, by simp [onTensor]⟩,
    fun X => ⟨hepi, 𝟙 _, ⟨hε.1, fun L => by simp [onTensor]⟩, by simp [onTensor]⟩⟩

end Coend

section Cyclic

open TensorCat.VecG Lyubashenko.Graded StatementNotions

attribute [local instance] fact_prime_thirteen

/-- Non-example: for the modular category of `ℤ/3` the identity of `F ⊗ F` is not the monodromy. -/
theorem not_isQuotientMonodromy_refl_thirteen :
    ¬ IsQuotientMonodromy (𝟭 _) coendι (𝟙 thirteenCoend) (Iso.refl _) := by
  intro h
  have h1 := congrArg Iso.hom (h.unique (isQuotientMonodromy_id.2 isCoendMonodromy_thirteen))
  let p : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) := (.ofAdd 1, .ofAdd 1)
  have h2 := congrArg (fun f => mat f p p) h1
  revert h2
  decide

end Cyclic

end ComplementaryLemmas.QuotientMonodromyTest

end
