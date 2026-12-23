import Canon.Lemmas.Links3.TensorCat.BosonModule
import Canon.Lemmas.TensorCat.LocalModule.FreeFunctor
import Canon.Lemmas.TensorCat.VecG.Colimits
import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.Published3.TensorCat.BosonCondensation

/-!
# Tests for the condensation of a boson

* A boson of order two other than the unit object has a condensation: the free module functor to the
  local modules over `𝟙 ⊕ b`.
* Only such bosons have one: the braiding of `b` with itself is the identity, and `b` is not the
  unit object.
* In the condensation `b` becomes the unit object.
* Among the lines of a pointed braided category, exactly those of order two with trivial braiding
  have a condensation. So the toric code has two bosons to condense, and the odd line of the super
  vector spaces, a fermion, has no condensation.
-/

namespace Published3.BosonCondensationTest

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat Links
  groupCohomology

section General

variable {k : Type} [Field k] {C : Type 1} [Category.{0} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {P : Type 1} [Category.{0} P] [Preadditive P] [Linear k P] [MonoidalCategory P] [BraidedCategory P]
  (b : C) (F : (centralizer (ObjectProperty.singleton b)).FullSubcategory ⥤ P) [F.Braided]

/-- A boson other than the unit object has a condensation. -/
theorem exists_isBosonCondensation [HasFiniteBiproducts C] (h2 : (2 : k) ≠ 0) (ε : b ⊗ b ≅ 𝟙_ C)
    (hβ : (β_ b b).hom = 𝟙 (b ⊗ b)) (hU : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C))
    (h1 : 𝟙 (𝟙_ C) ≠ 0) (hb : ∀ f : 𝟙_ C ⟶ b, f = 0) :
    ∃ (A : C) (_ : MonObj A) (_ : IsCommMonObj A)
      (F : (centralizer (ObjectProperty.singleton b)).FullSubcategory ⥤ LocalMod A) (_ : F.Braided),
      IsBosonCondensation k b F := by
  obtain ⟨A, _, _, j, hA, ⟨hc⟩, hμ⟩ := BosonModule.exists_algebra k h2 b ε hβ hU h1 hb
  have h : ∀ X : (centralizer (ObjectProperty.singleton b)).FullSubcategory, Centralize X.obj A :=
    fun X => BosonModule.centralize_of_isColimit j hc (X.property b (by simp))
  refine ⟨A, inferInstance, inferInstance, LocalMod.freeFunctor (ObjectProperty.ι _) h, inferInstance,
    A, inferInstance, inferInstance, j, ε, hA, ⟨hc⟩, hμ, 𝟭 _, inferInstance, inferInstance,
    inferInstance, inferInstance, LocalMod.freeUnit (ObjectProperty.ι _) h, ?_,
    LocalMod.isIso_freeUnit_app_whiskerRight_act _ h⟩
  have hm := LocalMod.freeUnit_isMonoidal (ObjectProperty.ι _) h
  refine ⟨hm.unit.trans ?_, fun X Y => (hm.tensor X Y).trans ?_⟩
  · simp
  · simp

/-- The condensed object is a boson. -/
theorem braiding_self_eq_id (h : IsBosonCondensation k b F) : (β_ b b).hom = 𝟙 (b ⊗ b) := by
  obtain ⟨A, _, _, j, ε, -, ⟨hc⟩, hμ, -⟩ := h
  have := BosonModule.mono_one j hc
  exact BosonModule.braiding_self_eq_id j ε hμ

/-- The condensed object is not the unit object. -/
theorem isEmpty_iso_unit (h : IsBosonCondensation k b F) : IsEmpty (b ≅ 𝟙_ C) := by
  obtain ⟨A, _, _, j, ε, ⟨-, -, hA⟩, ⟨hc⟩, -⟩ := h
  refine ⟨fun e => ?_⟩
  have := BosonModule.mono_one j hc
  have h0 : η[A] ≠ 0 := fun h => by
    have h1 : ∀ f : 𝟙_ C ⟶ A, f = 0 := fun f => by
      rw [← Category.id_comp f, (cancel_mono η[A]).1 ((Category.id_comp _).trans (h.trans zero_comp.symm)),
        zero_comp]
    have := subsingleton_of_forall_eq 0 h1
    exact zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans hA)
  obtain ⟨c, hc'⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 hA (e.inv ≫ j)
  obtain ⟨r, hr, hr'⟩ : ∃ r : A ⟶ b, η[A] ≫ r = 0 ∧ j ≫ r = 𝟙 b :=
    ⟨hc.desc (BinaryCofan.mk 0 (𝟙 b)), hc.fac _ ⟨WalkingPair.left⟩, hc.fac _ ⟨WalkingPair.right⟩⟩
  have h2 : e.inv = 0 := by
    rw [← Category.comp_id e.inv, ← hr', ← Category.assoc, ← hc', Linear.smul_comp, hr, smul_zero]
  refine h0 ?_
  rw [← Category.id_comp η[A], ← e.inv_hom_id, h2, zero_comp, zero_comp]

/-- The condensed object becomes the unit object. -/
theorem nonempty_obj_iso_unit (h : IsBosonCondensation k b F)
    (X : (centralizer (ObjectProperty.singleton b)).FullSubcategory) (e : X.obj ≅ b) :
    Nonempty (F.obj X ≅ 𝟙_ P) := by
  obtain ⟨A, _, _, j, ε, -, -, hμ, H, _, _, -, -, u, -, hu⟩ := h
  let g : X.obj ⟶ (H.obj (F.obj X)).X := u.app X
  have hg : IsIso (g ▷ A ≫ (H.obj (F.obj X)).act) := hu X
  have hg' : IsIso ((e.inv ≫ g) ▷ A ≫ (H.obj (F.obj X)).act) := by
    rw [comp_whiskerRight, Category.assoc]
    infer_instance
  obtain ⟨i⟩ := BosonModule.nonempty_iso_unit j ε hμ _ _ hg'
  exact ⟨H.preimageIso (i ≪≫ Functor.Monoidal.εIso H)⟩

end General

section Lines

attribute [local instance] VecG.hasCoequalizers VecG.preservesColimits_tensorLeft
  VecG.preservesColimits_tensorRight

/-- The graded lines with a condensation: in the vector spaces graded by a finite abelian group,
with the associativity and the braiding of an abelian 3-cocycle `(ω, c)`, they are the lines of
degree `g ≠ 1` with `g² = 1` and `c(g, g) = 1`. -/
theorem exists_isBosonCondensation_single_iff {G : Type} [CommGroup G] [Finite G]
    (ζ : mulAbelianCocycles₃ G ℚˣ) (g : G) :
    (∃ (P : Type 1) (_ : Category.{0} P) (_ : Preadditive P) (_ : Linear ℚ P) (_ : MonoidalCategory P)
      (_ : BraidedCategory P) (F : (centralizer (ObjectProperty.singleton
        (VecG.single ℚ (mulAbelianCocycles₃.toCocycle ζ) g))).FullSubcategory ⥤ P) (_ : F.Braided),
      IsBosonCondensation ℚ (VecG.single ℚ (mulAbelianCocycles₃.toCocycle ζ) g) F) ↔
      g ≠ 1 ∧ g * g = 1 ∧ ζ.1.2 g g = 1 := by
  have h0 : 𝟙 (VecG.single ℚ (mulAbelianCocycles₃.toCocycle ζ) g ⊗ VecG.single ℚ _ g) ≠ 0 :=
    VecG.id_single_tensor_single_ne_zero g g
  obtain ⟨t⟩ := VecG.nonempty_single_tensor_single_iso (k := ℚ)
    (ω := mulAbelianCocycles₃.toCocycle ζ) g g
  constructor
  · rintro ⟨P, _, _, _, _, _, F, _, h⟩
    have hβ := braiding_self_eq_id _ F h
    have h1 := isEmpty_iso_unit _ F h
    obtain ⟨-, -, -, -, ε, -⟩ := h
    refine ⟨fun hg => h1.false (VecG.single_iso_iff.2 hg).some, VecG.single_iso_iff.1 ⟨t.symm ≪≫ ε⟩,
      Units.ext (smul_left_injective ℚ h0 ?_)⟩
    rw [VecG.braiding_hom_single_self] at hβ
    exact hβ.trans (one_smul ℚ _).symm
  · rintro ⟨hg, hgg, hc⟩
    obtain ⟨A, _, _, F, _, h⟩ := exists_isBosonCondensation (k := ℚ)
      (VecG.single ℚ (mulAbelianCocycles₃.toCocycle ζ) g) two_ne_zero
      (t ≪≫ (VecG.single_iso_iff.2 hgg).some)
      (by rw [VecG.braiding_hom_single_self, hc, Units.val_one, one_smul])
      (fun f => ⟨_, VecG.single_hom_eq_smul_id f⟩) (VecG.id_single_ne_zero 1) (VecG.single_hom_eq_zero hg.symm)
    exact ⟨_, _, _, _, _, _, F, _, h⟩

end Lines

end Published3.BosonCondensationTest
