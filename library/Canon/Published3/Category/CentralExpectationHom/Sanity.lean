/-
Tests for the conditional expectation with values in the Drinfeld centre.
-/
import Canon.Published3.Category.CentralExpectationHom
import Canon.Lemmas.TensorCat.VecG.CharacterHalfBraiding
import Canon.Lemmas.TensorCat.VecG.SemisimpleSpherical

/-!
# The conditional expectation with values in the Drinfeld centre, tested

* The underlying morphism of `C` is the value of `Published3.centralExpectation`.
* In a spherical category of non-zero dimension the map is a retraction of the inclusion of the
  morphisms of the Drinfeld centre, so it is onto, and a morphism of `C` is a morphism of the centre
  exactly if the map does not change it.  It commutes with composition by morphisms of the centre.
* Example: for two different characters of a finite group, the unit object of the category of graded
  vector spaces carries two half-braidings, every morphism between them is sent to zero, and so
  there is no morphism but zero between them in the Drinfeld centre.
-/

noncomputable section

namespace Published3.CentralExpectationHomSanity

open CategoryTheory MonoidalCategory
open TensorCat TensorCat.DrinfeldCenter

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {ι : Type*} [Fintype ι] {S : ι → C}

/-- The morphism of `C` under the value is the value of the conditional expectation. -/
theorem forget_map_centralExpectationHom (hS : IsSplittingFamily k S) (h1 : IsSimpleObject k (𝟙_ C))
    (X Y : TensorCat.DrinfeldCenter C) (t : (forget C).obj X ⟶ (forget C).obj Y) :
    (forget C).map (centralExpectationHom hS h1 X Y t) = centralExpectation k S X Y t :=
  rfl

/-- The map is a retraction of the inclusion of the morphisms of the Drinfeld centre. -/
theorem centralExpectationHom_forget_map [IsSpherical C] (hS : IsSplittingFamily k S)
    (h1 : IsSimpleObject k (𝟙_ C)) (hdim : PivotalCategoryB.categoryDim k S ≠ 0)
    {X Y : TensorCat.DrinfeldCenter C} (φ : X ⟶ Y) :
    centralExpectationHom hS h1 X Y ((forget C).map φ) = φ := by
  refine hom_ext ((congrArg ((PivotalCategoryB.categoryDim k S)⁻¹ • ·)
    (average_map_of_isSpherical h1 S φ)).trans ?_)
  rw [smul_smul, inv_mul_cancel₀ hdim, one_smul]

/-- The map is onto. -/
theorem centralExpectationHom_surjective [IsSpherical C] (hS : IsSplittingFamily k S)
    (h1 : IsSimpleObject k (𝟙_ C)) (hdim : PivotalCategoryB.categoryDim k S ≠ 0)
    (X Y : TensorCat.DrinfeldCenter C) : Function.Surjective (centralExpectationHom hS h1 X Y) :=
  fun φ => ⟨_, centralExpectationHom_forget_map hS h1 hdim φ⟩

/-- A morphism of `C` commutes with the half-braidings exactly if the map does not change it. -/
theorem forget_map_centralExpectationHom_eq_iff [IsSpherical C] (hS : IsSplittingFamily k S)
    (h1 : IsSimpleObject k (𝟙_ C)) (hdim : PivotalCategoryB.categoryDim k S ≠ 0)
    {X Y : TensorCat.DrinfeldCenter C} (t : (forget C).obj X ⟶ (forget C).obj Y) :
    (forget C).map (centralExpectationHom hS h1 X Y t) = t ↔
      ∀ U, t ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ t := by
  refine ⟨fun h U => h ▸ halfBraiding_comm (centralExpectationHom hS h1 X Y t) U, fun h => ?_⟩
  exact congrArg (forget C).map (centralExpectationHom_forget_map hS h1 hdim (homMk t h))

/-- The maps commute with composition by morphisms of the Drinfeld centre on either side. -/
theorem centralExpectationHom_comp (hS : IsSplittingFamily k S) (h1 : IsSimpleObject k (𝟙_ C))
    {X Y Z T : TensorCat.DrinfeldCenter C} (a : X ⟶ Y) (b : (forget C).obj Y ⟶ (forget C).obj Z)
    (c : Z ⟶ T) :
    centralExpectationHom hS h1 X T ((forget C).map a ≫ b ≫ (forget C).map c) =
      a ≫ centralExpectationHom hS h1 Y Z b ≫ c := by
  let _ := fun i => PivotalCategoryB.leftDualPairing (S i)
  refine hom_ext ((congrArg ((PivotalCategoryB.categoryDim k S)⁻¹ • ·)
    (CenterAveraging.average_comp S (fun i => (S i)ᘁ) _ a b c)).trans ?_)
  rw [← Linear.comp_smul, ← Linear.smul_comp]
  rfl

end General

section Example

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- Between the unit objects with the half-braidings of two different characters, the only morphism
of the Drinfeld centre is zero, and so every morphism is sent to zero. -/
theorem centralExpectationHom_eq_zero {χ ψ : G →* kˣ} (h : χ ≠ ψ) {a b : HalfBraiding (𝟙_ (VecG k ω))}
    (ha : ∀ g, (a.β (VecG.single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv))
    (hb : ∀ g, (b.β (VecG.single k ω g)).hom =
      ((ψ g : kˣ) : k) • ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv))
    (t : 𝟙_ (VecG k ω) ⟶ 𝟙_ (VecG k ω)) :
    centralExpectationHom (VecG.isSplittingFamily_single (k := k) (ω := ω)) IsFusion.unit_end
      (DrinfeldCenter.mk _ a) (DrinfeldCenter.mk _ b) t = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, χ g ≠ ψ g := by
    by_contra! h'
    exact h (MonoidHom.ext h')
  have key : ∀ s : 𝟙_ (VecG k ω) ⟶ 𝟙_ (VecG k ω),
      s ▷ VecG.single k ω g ≫ (b.β (VecG.single k ω g)).hom =
        (a.β (VecG.single k ω g)).hom ≫ VecG.single k ω g ◁ s → s = 0 := fun s hs => by
    obtain ⟨c, rfl⟩ := IsSimpleObject.exists_smul_id_eq
      (show IsSimpleObject k (𝟙_ (VecG k ω)) from IsFusion.unit_end) s
    rw [ha, hb] at hs
    have hs' := (λ_ _).inv ≫= (hs =≫ (ρ_ _).hom)
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id,
      smul_smul] at hs'
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_left (VecG.isSimpleObject_single g).id_ne_zero,
      mul_comm c, ← sub_mul, mul_eq_zero, sub_eq_zero] at hs'
    rw [hs'.resolve_left fun h' => hg (Units.ext h'.symm), zero_smul]
  exact hom_ext (key _ (halfBraiding_comm (centralExpectationHom VecG.isSplittingFamily_single
    IsFusion.unit_end (DrinfeldCenter.mk _ a) (DrinfeldCenter.mk _ b) t) (VecG.single k ω g)))

end Example

end Published3.CentralExpectationHomSanity

end
