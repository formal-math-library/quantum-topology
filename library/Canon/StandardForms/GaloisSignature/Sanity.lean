import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.StandardForms.GaloisSignature.Models
import Canon.Lemmas.TensorCat.RelativeCenter
import Canon.Lemmas.TensorCat.SlightlyDegenerate
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.FluxInclusion
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.Lemmas.TensorCat.VecG.SymmetricTwo
import Canon.Lemmas.TensorCat.WittGroup.RelativeCenters
import Canon.Lemmas.TensorCat.WittGroup.RelativeCentreRecognition
import Canon.Lemmas.StandardForms.GaloisSignature.RelativeCenterDim
import Canon.StandardForms.GaloisSignature
import Canon.TensorCat.SuperVec.Sanity
import Canon.TensorCat.SuperWitt

/-!
# Tests for (braided) fusion categories over a symmetric fusion category

* The braided fusion categories over super vector spaces are exactly the slightly degenerate
  ones, as the source says; super vector spaces and their product with the toric code are
  examples, and the toric code, which is one over vector spaces, is none.  Super vector spaces
  are not one over vector spaces, and vector spaces are not one over `Rep(ℤ/2)` by the fibre
  functor, which is onto the Müger centre and not full.
* A symmetric fusion category is a fusion category over itself by its braiding, in particular
  super vector spaces; vector spaces give another fusion category structure on super vector
  spaces, with the whole Drinfeld centre as relative centre.
* Vector spaces graded by `ℤ/2` are not a fusion category over `Rep(ℤ/2)` by the charges: the
  functor to the centre is full, its composite with the forgetful functor is not.
* The relative centre is that of Witt equivalence over super vector spaces, and the relative
  centres there are exactly the relative centres of fusion categories over `sVec`.
* `Z(C, C) = C` for symmetric `C`; over `sVec` the odd line is in the relative centre and the
  unit object with the parity half-braiding is not.
* The relative centre of every fusion category `A` over `sVec` is a braided fusion category over
  `sVec` and has twice its dimension equal to `(dim A)²`.
-/

namespace StandardForms.GaloisSignature.Sanity

universe w v u

open CategoryTheory MonoidalCategory TensorCat groupCohomology

section Symmetric

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [SymmetricCategory C]

/-- Example. A symmetric fusion category is a fusion category over itself. -/
theorem isFusionOver_self (h : IsFusion k C) : IsFusionOver k (DrinfeldCenter.ofBraided C) :=
  ⟨h, h, DrinfeldCenter.additive_ofBraided, DrinfeldCenter.linear_ofBraided (k := k),
    (inferInstance : (𝟭 C).Full), (inferInstance : (𝟭 C).Faithful)⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Example. The relative centre of a symmetric category over itself is the category. -/
theorem relativeCentre_self :
    relativeCentre (DrinfeldCenter.ofBraided C) = (DrinfeldCenter.ofBraided C).essImage :=
  centralizer_essImage_ofBraided_of_symmetric C

end Symmetric

section Link

/-- Link. The relative centre is the one of Witt equivalence over super vector spaces. -/
theorem relativeCentre_eq_relativeCenter {E : Type*} [Category E] {A : Type u} [Category.{v} A]
    [MonoidalCategory A] (s : E ⥤ DrinfeldCenter A) :
    relativeCentre s = IsSuperWittEquivalent.relativeCenter s :=
  rfl

/-- Link. The relative centres over super vector spaces of Witt equivalence over `sVec` are
exactly the relative centres of the fusion categories over `sVec`. -/
theorem isRelativeCenter_iff {Z : Type u} [Category.{v} Z] [Preadditive Z] (k : Type v) [Field k]
    [Linear k Z] [MonoidalCategory Z] [BraidedCategory Z] (f : (SuperVec k).1 ⥤ Z) [f.Braided] :
    IsSuperWittEquivalent.IsRelativeCenter k f ↔
      ∃ (A : Type (v + 1)) (_ : Category.{v} A) (_ : Preadditive A) (_ : Linear k A)
        (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A)
        (s : (SuperVec k).1 ⥤ DrinfeldCenter A) (_ : s.Braided)
        (F : Z ⥤ (relativeCentre s).FullSubcategory) (_ : F.Braided),
        IsFusionOver k s ∧ IsBraidedEquivalence k F ∧
          ∃ α : f ⋙ F ⋙ (relativeCentre s).ι ≅ s, NatTrans.IsMonoidal α.hom := by
  constructor
  · rintro ⟨A, i₁, i₂, i₃, i₄, i₅, i₆, s, hs, F, hF, hA, ha, hl, hf, hfa, he, hα⟩
    exact ⟨A, i₁, i₂, i₃, i₄, i₅, i₆, s, hs, F, hF,
      ⟨SuperVecSanity.isFusion k, hA, ha, hl, hf, hfa⟩, he, hα⟩
  · rintro ⟨A, i₁, i₂, i₃, i₄, i₅, i₆, s, hs, F, hF, ⟨-, hA, ha, hl, hf, hfa⟩, he, hα⟩
    exact ⟨A, i₁, i₂, i₃, i₄, i₅, i₆, s, hs, F, hF, hA, ha, hl, hf, hfa, he, hα⟩

/-- Property. The relative centre consists of the objects whose double braiding with every
object of the image is the identity. -/
theorem relativeCentre_iff {E : Type*} [Category E] {A : Type u} [Category.{v} A]
    [MonoidalCategory A] (s : E ⥤ DrinfeldCenter A) (X : DrinfeldCenter A) :
    relativeCentre s X ↔
      ∀ V : E, (β_ X (s.obj V)).hom ≫ (β_ (s.obj V) X).hom = 𝟙 (X ⊗ s.obj V) :=
  ⟨fun h V => h _ (s.obj_mem_essImage V), fun h _ ⟨V, ⟨e⟩⟩ => Centralize.of_iso_right e (h V)⟩

/-- Property. The image of a symmetric category lies in its relative centre. -/
theorem essImage_le_relativeCentre {E : Type u} [Category.{v} E] [MonoidalCategory E]
    [SymmetricCategory E] {A : Type u} [Category.{v} A] [MonoidalCategory A]
    (s : E ⥤ DrinfeldCenter A) [s.Braided] : s.essImage ≤ relativeCentre s :=
  essImage_le_centralizer_essImage s

/-- Property. The relative centre is a braided category over the source: the objects of the
image are transparent in it. -/
theorem mugerCenter_relativeCentre_obj {E : Type u} [Category.{v} E] [MonoidalCategory E]
    [SymmetricCategory E] {A : Type u} [Category.{v} A] [MonoidalCategory A]
    (s : E ⥤ DrinfeldCenter A) [s.Braided] (V : E) :
    ∃ h : relativeCentre s (s.obj V),
      mugerCenter (relativeCentre s).FullSubcategory ⟨s.obj V, h⟩ := by
  refine ⟨essImage_le_relativeCentre s _ (s.obj_mem_essImage V), (mugerCenter_iff _).2 fun Y => ?_⟩
  exact Centralize.of_map (relativeCentre s).ι (Y.property _ (s.obj_mem_essImage V)).symm

end Link

section BraidedOver

variable (k : Type w) [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C]

/-- Example. A braided fusion category over `E`, by a fully faithful braided linear functor from
`E` to it, is a fusion category over `E` by `X ↦ (X, c_{X,-})`. -/
theorem isFusionOver_of_braided (hE : IsFusion k E) (hC : IsFusion k C) (e : E ⥤ C) [e.Braided]
    [e.Additive] [e.Linear k] [e.Full] [e.Faithful] :
    IsFusionOver k (e ⋙ DrinfeldCenter.ofBraided C) := by
  have := DrinfeldCenter.additive_ofBraided (C := C)
  have := DrinfeldCenter.linear_ofBraided (C := C) (k := k)
  exact ⟨hE, hC, inferInstance, inferInstance, (inferInstance : e.Full),
    (inferInstance : e.Faithful)⟩

end BraidedOver

section SuperVec

/-- Example. Super vector spaces are a fusion category over themselves. -/
theorem isFusionOver_superVec :
    IsFusionOver ℂ (DrinfeldCenter.ofBraided (SuperVec ℂ).1) :=
  isFusionOver_self ℂ _ (SuperVecSanity.isFusion ℂ)

/-- Example and non-example. The image of the odd line lies in `Z(sVec, sVec)` although it is
not transparent in the centre, and the unit object with the parity half-braiding does not. -/
theorem relativeCentre_superVec :
    relativeCentre (DrinfeldCenter.ofBraided (SuperVec ℂ).1)
        ((DrinfeldCenter.ofBraided (SuperVec ℂ).1).obj (SuperVec.fermionLine ℂ)) ∧
      ¬ mugerCenter (DrinfeldCenter (SuperVec ℂ).1)
        ((DrinfeldCenter.ofBraided (SuperVec ℂ).1).obj (SuperVec.fermionLine ℂ)) ∧
      ¬ relativeCentre (DrinfeldCenter.ofBraided (SuperVec ℂ).1) (SuperVec.parityUnit ℂ) :=
  ⟨essImage_le_centralizer_essImage _ _ (Functor.obj_mem_essImage _ _),
    SuperVec.not_mugerCenter_ofBraided_fermionLine ℂ two_ne_zero,
    fun h => SuperVec.not_centralize_parityUnit ℂ two_ne_zero
      (h _ ((DrinfeldCenter.ofBraided (SuperVec ℂ).1).obj_mem_essImage
        (SuperVec.fermionLine ℂ))).symm⟩

end SuperVec

section Point

/-- The symmetry of vector spaces graded by the group with one element. -/
noncomputable local instance instSymmetricPoint :
    SymmetricCategory (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.pointCocycle)) where
  symmetry X Y := (VecG.centralize_iff X Y).2 fun _ _ => by
    simp [VecG.pointCocycle_apply]

/-- The inclusion of vector spaces in super vector spaces, on the cocycles. -/
noncomputable def pointToSuper :
    VecG.AbelianCocycleHom VecG.pointCocycle (VecG.sVecCocycle ℂ) :=
  VecG.AbelianCocycleHom.ofSubsingleton _ _

/-- Vector spaces mapped to the centre of super vector spaces. -/
noncomputable abbrev vecToCentre :
    VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.pointCocycle) ⥤
      DrinfeldCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))) :=
  VecG.pushforward pointToSuper.toCocycleHom ⋙ DrinfeldCenter.ofBraided _

/-- The monoidal and braided structure of `vecToCentre`. -/
noncomputable local instance instBraidedVecToCentre : vecToCentre.Braided :=
  inferInstanceAs (VecG.pushforward pointToSuper.toCocycleHom ⋙
    DrinfeldCenter.ofBraided _).Braided

/-- Example. Super vector spaces are a fusion category over vector spaces, and the relative
centre is then the whole Drinfeld centre: `Z(A, Vec) = Z(A)`. -/
theorem isFusionOver_vec :
    IsFusionOver ℂ vecToCentre ∧ relativeCentre vecToCentre = ⊤ := by
  have := DrinfeldCenter.additive_ofBraided
    (C := VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)))
  have := DrinfeldCenter.linear_ofBraided
    (C := VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))) (k := ℂ)
  refine ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩,
    top_unique fun X _ => ?_⟩
  · exact VecG.pushforward_full_ofSubsingleton _ _
  · exact (inferInstance : (VecG.pushforward pointToSuper.toCocycleHom).Faithful)
  · rw [relativeCentre_iff]
    intro V
    let F := DrinfeldCenter.ofBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)))
    obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := VecG.exists_bicone_unit
      ((VecG.pushforward pointToSuper.toCocycleHom).obj V) fun _ => rfl
    have hsum : Centralize (F.mapBicone b).pt X :=
      Centralize.of_isBilimit (Limits.isBilimitOfPreserves F hb) fun _ =>
        (centralize_unit_left X).of_iso_left (Functor.Monoidal.εIso F)
    exact hsum.symm.of_iso_right (F.mapIso e).symm

end Point

section BraidedFusionOver

attribute [local instance] instSymmetricPoint

/-- Link. The braided fusion categories over super vector spaces are the slightly degenerate
ones. -/
theorem isSlightlyDegenerate_iff (k : Type v) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] :
    IsSlightlyDegenerate k C ↔
      ∃ (e : (SuperVec k).1 ⥤ C) (_ : e.Braided), IsBraidedFusionOver k e := by
  constructor
  · intro h
    obtain ⟨G, iG, ⟨_, _, _, _, _⟩, hG⟩ :=
      (h : IsBraidedEquivalent k (mugerCenter C).FullSubcategory (SuperVec k).1).symm
    have := iG
    refine ⟨G ⋙ (mugerCenter C).ι, inferInstance, SuperVecSanity.isFusion k, ‹_›, inferInstance,
      inferInstance, inferInstance, inferInstance, ?_⟩
    ext X
    refine ⟨fun ⟨V, ⟨i⟩⟩ => (mugerCenter C).prop_of_iso i (G.obj V).property, fun hX => ?_⟩
    exact ⟨G.objPreimage ⟨X, hX⟩, ⟨(mugerCenter C).ι.mapIso (G.objObjPreimageIso ⟨X, hX⟩)⟩⟩
  · rintro ⟨e, _, h⟩
    have := h.additive
    have := h.linear
    have := h.full
    have := h.faithful
    exact (isBraidedEquivalent_mugerCenter_of_essImage k e h.essImage_eq).symm

/-- Property. A braided fusion category over `E` is a fusion category over `E`. -/
theorem IsBraidedFusionOver.isFusionOver {k : Type w} [Field k] {E : Type u} [Category.{v} E]
    [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] {e : E ⥤ C} [e.Braided]
    (h : IsBraidedFusionOver k e) : IsFusionOver k (e ⋙ DrinfeldCenter.ofBraided C) := by
  have := h.additive
  have := h.linear
  have := h.full
  have := h.faithful
  exact isFusionOver_of_braided k h.isFusion_base h.isFusion e

/-- Example. Super vector spaces are a braided fusion category over themselves. -/
theorem isBraidedFusionOver_superVec :
    IsBraidedFusionOver ℂ (𝟭 (SuperVec ℂ).1) := by
  refine ⟨SuperVecSanity.isFusion ℂ, SuperVecSanity.isFusion ℂ, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩
  ext X
  exact ⟨fun _ => (mugerCenter_iff (SuperVec ℂ).1).2 fun Y => SymmetricCategory.symmetry X Y,
    fun _ => Functor.obj_mem_essImage (𝟭 _) X⟩

/-- The symmetry of super vector spaces in the matrix model. -/
noncomputable local instance instSymmetricSVec :
    SymmetricCategory (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))) where
  symmetry := VecG.braiding_comp_braiding_sVecCocycle ℂ

/-- Example. The product of super vector spaces and the toric code is a braided fusion category
over super vector spaces by the first factor. -/
theorem isBraidedFusionOver_sVecToric :
    IsBraidedFusionOver ℂ (VecG.pushforward (VecG.sVecToSVecToric ℂ).toCocycleHom) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    VecG.pushforward_sVecToSVecToric_full ℂ, inferInstance,
    VecG.essImage_sVecToSVecToric ℂ two_ne_zero⟩

/-- Non-example. The toric code is not a braided fusion category over super vector spaces. -/
theorem not_isBraidedFusionOver_toric
    (e : (SuperVec ℂ).1 ⥤ VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle ℂ)))
    [e.Braided] : ¬ IsBraidedFusionOver ℂ e := fun h =>
  ((isSlightlyDegenerate_iff ℂ).2 ⟨e, ‹_›, h⟩).not_hasTrivialMugerCenter two_ne_zero
    (VecG.hasTrivialMugerCenter (VecG.toricCocycle_nondegenerate two_ne_zero))

/-- Example. The toric code, being non-degenerate, is a braided fusion category over vector
spaces. -/
theorem isBraidedFusionOver_vec_toric :
    IsBraidedFusionOver ℂ (VecG.pushforward
      (VecG.AbelianCocycleHom.ofSubsingleton VecG.pointCocycle
        (VecG.toricCocycle ℂ)).toCocycleHom) := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    VecG.pushforward_full_ofSubsingleton _ _, inferInstance, ?_⟩
  ext X
  rw [VecG.essImage_pushforward_iff, VecG.mugerCenter_iff]
  refine forall_congr' fun i => ⟨?_, fun h => ⟨1, ?_⟩⟩
  · rintro ⟨a, ha⟩ g
    rw [← ha, VecG.toricCocycle_pairing]
    simp [VecG.AbelianCocycleHom.ofSubsingleton, VecG.zsign]
  · rw [map_one]
    exact (VecG.toricCocycle_nondegenerate two_ne_zero _ h).symm

/-- Non-example. Super vector spaces are not a braided fusion category over vector spaces: the
image is inside the Müger centre and is smaller. -/
theorem not_isBraidedFusionOver_point :
    ¬ IsBraidedFusionOver ℂ (VecG.pushforward pointToSuper.toCocycleHom) := fun h => by
  have hf : (VecG.pushforward pointToSuper.toCocycleHom).essImage
      (VecG.single ℂ _ (Multiplicative.ofAdd (1 : ZMod 2))) := by
    rw [h.essImage_eq, VecG.mugerCenter_sVec]
    trivial
  obtain ⟨a, ha⟩ := (VecG.essImage_pushforward_iff _ _).1 hf PUnit.unit
  exact absurd (congrArg Multiplicative.toAdd ha) (by
    change ¬ ((0 : ZMod 2) = 1)
    decide)

/-- Non-example. Vector spaces graded by `ℤ` with the braiding `2^(ab)` are not a braided fusion
category over vector spaces, although vector spaces are their Müger centre. -/
theorem not_isBraidedFusionOver_int :
    ¬ IsBraidedFusionOver ℂ (VecG.pushforward (VecG.AbelianCocycleHom.ofSubsingleton
      VecG.pointCocycle intCocycle).toCocycleHom) := fun h =>
  not_isFusion_intCocycle h.isFusion

attribute [local instance] symmetricRepTwo

/-- Non-example. Vector spaces are not a braided fusion category over `Rep(ℤ/2)` by forgetting
the grading, although that functor is faithful and onto the Müger centre. -/
theorem not_isBraidedFusionOver_forgetGrading :
    ¬ IsBraidedFusionOver ℂ (VecG.pushforward forgetGrading.toCocycleHom) := fun h =>
  not_full_forgetGrading h.full

end BraidedFusionOver

section Charge

/-- The symmetric braiding without signs of vector spaces graded by the group with two elements:
the category of representations of that group. -/
noncomputable local instance instSymmetricGradedByTwo :
    SymmetricCategory (VecG.GradedByTwo ℂ) where
  toBraidedCategory := VecG.braidedOfScalars 1 isAbelianMulCocycle₃_one
  symmetry X Y := by
    change (VecG.braidingIso 1 X Y).hom ≫ (VecG.braidingIso 1 Y X).hom = 𝟙 (X ⊗ Y)
    rw [VecG.braidingIso_hom, VecG.braidingIso_hom, VecG.mono_comp_mono, VecG.id_eq_mono]
    exact VecG.mono_congr (fun _ => rfl) fun _ => by simp

/-- The charges are a braided functor. -/
noncomputable local instance instBraidedChargeLift : (VecG.chargeLift ℂ).Braided :=
  VecG.centerLiftBraided _ _ 1 isAbelianMulCocycle₃_one fun x _ => by
    symm
    change (_ : VecG.GroupTwo →* ℂˣ) 1 = 1
    exact map_one _

/-- Non-example. Vector spaces graded by `ℤ/2` are not a fusion category over `Rep(ℤ/2)` by the
charges: this braided linear functor to the Drinfeld centre is full and faithful, but its
composite with the forgetful functor sends every line to the unit and is not full. -/
theorem not_isFusionOver_charge : ¬ IsFusionOver ℂ (VecG.chargeLift ℂ) := by
  rintro ⟨-, -, -, -, hfull, -⟩
  let one : VecG.GradedByTwo ℂ := VecG.single ℂ _ 1
  let gen : VecG.GradedByTwo ℂ := VecG.single ℂ _ VecG.genTwo
  let f : (VecG.chargeLift ℂ ⋙ DrinfeldCenter.forget _).obj one ⟶
      (VecG.chargeLift ℂ ⋙ DrinfeldCenter.forget _).obj gen :=
    VecG.mono (Equiv.refl PUnit) (fun _ => rfl) fun _ => (1 : ℂ)
  obtain ⟨g, hg⟩ := hfull.map_surjective f
  have h0 : VecG.mat g PUnit.unit PUnit.unit = 0 := VecG.mat_eq_zero g VecG.one_ne_genTwo
  have h1 := congrArg (fun m => VecG.mat m PUnit.unit PUnit.unit) hg
  refine one_ne_zero (α := ℂ) (Eq.trans ?_ h0)
  exact (if_pos rfl).symm.trans ((VecG.mat_mono_apply _ _ _ _ _).symm.trans h1.symm)

/-- Property. The charges themselves, before forgetting the half-braiding, are full. -/
theorem full_charge : (VecG.chargeLift ℂ).Full :=
  VecG.centerLift_full _ _ fun x y _ h => by
    have hu := h VecG.genTwo
    change VecG.toricSignChar ℂ (Multiplicative.ofAdd (Multiplicative.toAdd x * 1)) =
      VecG.toricSignChar ℂ (Multiplicative.ofAdd (Multiplicative.toAdd y * 1)) at hu
    simp only [mul_one, ofAdd_toAdd, VecG.toricSignChar_apply] at hu
    rcases VecG.eq_one_or_eq_zmodTwoGen x with rfl | rfl <;>
      rcases VecG.eq_one_or_eq_zmodTwoGen y with rfl | rfl
    · rfl
    · simp [VecG.zmodTwoGen_ne_one, ← Units.val_inj] at hu; norm_num at hu
    · simp [VecG.zmodTwoGen_ne_one, ← Units.val_inj] at hu; norm_num at hu
    · rfl

end Charge

section RelativeCentre

variable {A : Type 1} [Category.{0} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear ℂ A]

attribute [local instance] liftCentralizerBraided

/-- Property. The relative centre of a fusion category over super vector spaces is a braided
fusion category over them: the image of super vector spaces is its whole Müger centre. -/
theorem isBraidedFusionOver_relativeCentre (s : (SuperVec ℂ).1 ⥤ DrinfeldCenter A) [s.Braided]
    (h : IsFusionOver ℂ s) :
    IsBraidedFusionOver ℂ ((relativeCentre s).lift s (centralizer_essImage_obj s)) := by
  obtain ⟨hE, hA, _, _, _, _⟩ := h
  obtain ⟨hK, ha, hl, hf, hff, -, hrel⟩ := exists_relativeCenter_of_fusion ℂ s
  exact ⟨hE, hK, ha, hl, hf, hff,
    IsSuperWittEquivalent.IsRelativeCenter.essImage_eq_mugerCenter (k := ℂ) hrel⟩

/-- Property. Twice the dimension of the relative centre of a fusion category over super vector
spaces is the square of the dimension of the category. -/
theorem two_mul_globalDim_relativeCentre (s : (SuperVec ℂ).1 ⥤ DrinfeldCenter A) [s.Braided]
    [RightRigidCategory A] [RightRigidCategory (relativeCentre s).FullSubcategory]
    (h : IsFusionOver ℂ s) :
    2 * globalDim ℂ (relativeCentre s).FullSubcategory = globalDim ℂ A ^ 2 := by
  obtain ⟨-, hA, _, _, _, _⟩ := h
  exact @two_mul_globalDim_relativeCenter A _ _ _ _ _ _ _ hA s _ _ _ _ _
    ‹RightRigidCategory (relativeCentre s).FullSubcategory›

end RelativeCentre

end StandardForms.GaloisSignature.Sanity
