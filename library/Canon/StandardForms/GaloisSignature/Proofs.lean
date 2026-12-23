import Canon.Lemmas.StandardForms.GaloisSignature.SuperSignature
import Canon.Lemmas.TensorCat.GlobalDimOne
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.WittGroup.ClassGroup
import Canon.Lemmas.TensorCat.WittGroup.RelativeCenters
import Canon.Lemmas.TensorCat.WittGroup.SuperClassGroup
import Canon.Lemmas.TensorCat.WittGroup.SuperReverse
import Canon.StandardForms.GaloisSignature.Statements
import Canon.TensorCat.WittTheorems.Proofs

/-!
# Signatures as characters of the Witt groups over `Vec` and `sVec`: proof

Over vector spaces this is the signature homomorphism of the Witt group; over super vector spaces
it rests on the global dimensions of tensor products over `sVec` and of relative centres.
-/

universe u u₃

namespace StandardForms.GaloisSignature

open CategoryTheory MonoidalCategory TensorCat

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive SuperBraidedFusionCat.linear
  SuperBraidedFusionCat.monoidalCategory SuperBraidedFusionCat.braidedCategory
  SuperBraidedFusionCat.embBraided SuperBraidedFusionCat.isFusion
  SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear SuperBraidedFusionCat.embFull
  SuperBraidedFusionCat.embFaithful

/-- The signature of the square root of the global dimension is a character of the Witt groups
over vector spaces and over super vector spaces.

Route: the published proof (Ng, Rowell, Wang, Zhang) repeats the one for Frobenius–Perron
dimensions with two formulas taken from Drinfeld, Gelaki, Nikshych and Ostrik.  For
`dim Z(A, E) = (dim A)² / dim E` (their Theorems 2.5 and 3.10) we use
`StandardForms.GaloisSignature.two_mul_globalDim_relativeCenter`; for
`dim (A ⊠_E B) = dim A dim B / dim E` (their Proposition 4.26, by de-equivariantisation) we use
`StandardForms.GaloisSignature.two_mul_globalDim_of_isSuperTensorProduct`, a departure that counts
the simple local modules over `𝟙 ⊕ (f ⊠ f)` directly, so that no group action and no pivotal
structure is needed.  For `E = Vec` the two formulas and the homomorphism are those of
`TensorCat.dimensionSignature_wittInvariant_and_monoidHom_proved`.  The group facts, which the
source takes from Davydov, Nikshych and Ostrik, are
`TensorCat.NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittEquivalent` and
`TensorCat.SuperBraidedFusionCat.superClass_eq_iff`, with the reversed braidings as inverses. -/
theorem dimensionSignature_monoidHom_vec_and_superVec_proved
    (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) :
    Nonempty (RightRigidCategory (SuperVec ℂ).1) ∧
    (∀ (A : Type u) [Category.{0} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
      [MonoidalPreadditive A] [MonoidalLinear ℂ A], IsFusion ℂ A →
        Nonempty (RightRigidCategory (DrinfeldCenter A))) ∧
    ∀ [RightRigidCategory (SuperVec ℂ).1],
    (∀ (A : Type u) [Category.{0} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
      [RightRigidCategory A], IsFusion ℂ A →
        IsTotallyPositiveB (globalDim ℂ A) ∧
        ∃ (hdim : globalDim ℂ A ∈ algebraicClosure ℚ ℂ)
          (hroot : ((Real.sqrt (globalDim ℂ A).re : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ),
          ((dimensionSignature σ A : ℤ) : ℂ) =
            ((σ ⟨_, hroot⟩ : algebraicClosure ℚ ℂ) : ℂ) /
              (Real.sqrt ((σ ⟨_, hdim⟩ : algebraicClosure ℚ ℂ) : ℂ).re : ℝ)) ∧
    (∀ x : WittGroup.{0, 0} ℂ, ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C)
      (_ : Linear ℂ C) (_ : MonoidalCategory C) (_ : BraidedCategory C) (hC : IsFusion ℂ C)
      (h : HasTrivialMugerCenter C), wittClass ℂ C hC h = x) ∧
    (∀ y : SuperWittGroup.{0, 0} ℂ, ∃ (D : Type 1) (_ : Category.{0} D) (_ : Preadditive D)
      (_ : Linear ℂ D) (_ : MonoidalCategory D) (_ : BraidedCategory D) (_ : IsFusion ℂ D)
      (e : (SuperVec ℂ).1 ⥤ D) (_ : e.Braided) (h : IsBraidedFusionOver ℂ e),
      haveI := h.additive; haveI := h.linear; haveI := h.full; haveI := h.faithful
      superWittClass ℂ e h.essImage_eq = y) ∧
    (∃ h h', wittClass ℂ (FGModuleCat.{0} ℂ) h h' = 1) ∧
    (∃ h : IsBraidedFusionOver ℂ (𝟭 (SuperVec ℂ).1),
      haveI := h.isFusion
      superWittClass ℂ (𝟭 (SuperVec ℂ).1) h.essImage_eq = 1) ∧
    (∃ (ε : WittGroup.{0, 0} ℂ →* ℤˣ) (εs : SuperWittGroup.{0, 0} ℂ →* ℤˣ),
      ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
        [BraidedCategory C] [RightRigidCategory C] [hC : IsFusion ℂ C]
        (D : Type 1) [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
        [BraidedCategory D] [RightRigidCategory D] [hD : IsFusion ℂ D],
        (∀ (hc : HasTrivialMugerCenter C) (hd : HasTrivialMugerCenter D),
          ε (wittClass ℂ C hC hc) =
            dimensionSignature σ C * dimensionSignature σ (FGModuleCat.{0} ℂ) ∧
          (wittClass ℂ C hC hc = wittClass ℂ D hD hd ↔ IsWittEquivalent ℂ C D) ∧
          (IsWittEquivalent ℂ C D → dimensionSignature σ C = dimensionSignature σ D) ∧
          (∃ x, x = (wittClass ℂ C hC hc)⁻¹ ∧
            (letI := reverseBraidedCategory C; ∃ h, wittClass ℂ C hC h = x)) ∧
          ∀ (P : Type u₃) [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
            [MonoidalPreadditive P] [MonoidalLinear ℂ P] [BraidedCategory P] [RightRigidCategory P]
            (T : C × D ⥤ P) [T.Monoidal], IsDeligneProduct ℂ T → IsProdBraided T →
              dimensionSignature σ P * dimensionSignature σ (FGModuleCat.{0} ℂ) =
                dimensionSignature σ C * dimensionSignature σ D) ∧
        ∀ (e : (SuperVec ℂ).1 ⥤ C) [e.Braided] (he : IsBraidedFusionOver ℂ e)
          (f : (SuperVec ℂ).1 ⥤ D) [f.Braided] (hf : IsBraidedFusionOver ℂ f),
          haveI := he.additive; haveI := he.linear; haveI := he.full; haveI := he.faithful
          haveI := hf.additive; haveI := hf.linear; haveI := hf.full; haveI := hf.faithful
          εs (superWittClass ℂ e he.essImage_eq) =
            dimensionSignature σ C * dimensionSignature σ (SuperVec ℂ).1 ∧
          (superWittClass ℂ e he.essImage_eq = superWittClass ℂ f hf.essImage_eq ↔
            IsSuperWittEquivalent ℂ e f) ∧
          (IsSuperWittEquivalent ℂ e f → dimensionSignature σ C = dimensionSignature σ D) ∧
          (∃ x, x = (superWittClass ℂ e he.essImage_eq)⁻¹ ∧
            (letI := reverseBraidedCategory C
             ∃ (_ : e.Braided) (h : _), superWittClass ℂ e h = x)) ∧
          ∀ (P : Type u₃) [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
            [BraidedCategory P] [RightRigidCategory P], IsSuperTensorProduct ℂ e f P →
              dimensionSignature σ P * dimensionSignature σ (SuperVec ℂ).1 =
                dimensionSignature σ C * dimensionSignature σ D) ∧
    ∀ (A : Type u) [Category.{0} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
      [MonoidalPreadditive A] [MonoidalLinear ℂ A] [RightRigidCategory (DrinfeldCenter A)],
      IsFusion ℂ A →
        dimensionSignature σ (DrinfeldCenter A) = dimensionSignature σ (FGModuleCat.{0} ℂ) ∧
        ∀ (s : (SuperVec ℂ).1 ⥤ DrinfeldCenter A) [s.Braided], IsFusionOver ℂ s →
          dimensionSignature σ (relativeCentre s).FullSubcategory =
            dimensionSignature σ (SuperVec ℂ).1 := by
  refine ⟨(SuperVec.isFusion ℂ).rigid.map (fun h => h.toRightRigidCategory),
    fun A _ _ _ _ _ _ hA => ?_, fun {_} => ?_⟩
  · let _ : RigidCategory A := IsMultitensor.rigidCategory ℂ A
    have := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ (C := A)
    exact (IsMultitensor.rigid (k := ℂ) (C := DrinfeldCenter A)).map
      fun h => h.toRightRigidCategory
  obtain ⟨hsign, -, -, -, -, hcentre⟩ :=
    dimensionSignature_wittInvariant_and_monoidHom_proved.{0, u, u, u} σ
  obtain ⟨-, -, hwitt, ⟨ε, hε⟩, hprod, -⟩ :=
    dimensionSignature_wittInvariant_and_monoidHom_proved.{0, 1, 1, u₃} σ
  obtain ⟨εs, hεs⟩ := exists_superWittGroup_monoidHom σ
  have hVF : IsFusion ℂ (FGModuleCat.{0} ℂ) := fgModuleCat_isFusion
  have hV : dimensionSignature σ (FGModuleCat.{0} ℂ) = 1 := by
    have h1 : globalDim ℂ (FGModuleCat.{0} ℂ) = 1 :=
      globalDim_eq_one_of_forall_iso_unit ℂ fun X _ => fgModuleCat_simple_iso X
    unfold dimensionSignature algebraicSignature
    rw [if_neg]
    rintro ⟨h, hre⟩
    have h2 : (⟨_, h⟩ : algebraicClosure ℚ ℂ) = 1 := Subtype.ext (by simp [h1])
    rw [h2, map_one] at hre
    norm_num at hre
  have hS := SuperVec.isFusion ℂ
  refine ⟨hsign, fun x => ?_, fun y => ?_, ?_, ?_, ⟨ε, εs,
    fun C _ _ _ _ _ _ hC D _ _ _ _ _ _ hD => ⟨fun hc hd => ⟨?_, ?_, ?_, ?_, ?_⟩,
      fun e _ ⟨_, _, hea, hel, hef, hei, he⟩ f _ ⟨_, _, hfa, hfl, hff, hfi, hf⟩ =>
        ⟨?_, ?_, ?_, ?_, ?_⟩⟩⟩, fun A _ _ _ _ _ _ _ hA => ⟨?_, ?_⟩⟩
  · obtain ⟨C, rfl⟩ := WittGroup.mk_surjective x
    exact ⟨C.Obj, C.category, C.preadditive, C.linear, C.monoidalCategory, C.braidedCategory,
      C.2.2.2.2.2.2.1, NondegenerateBraidedFusionCat.hasTrivialMugerCenter_obj C, rfl⟩
  · obtain ⟨D, rfl⟩ := SuperBraidedFusionCat.of_surjective y
    exact ⟨D.Obj, D.category, D.preadditive, D.linear, D.monoidalCategory, D.braidedCategory,
      inferInstance, D.emb, inferInstance, ⟨hS, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, SuperBraidedFusionCat.essImage_emb_eq_mugerCenter D⟩, rfl⟩
  · obtain ⟨V, hV', hV1⟩ := NondegenerateBraidedFusionCat.exists_isBraidedEquivalent_fgModuleCat ℂ
    have hM : HasTrivialMugerCenter (FGModuleCat.{0} ℂ) := hV'.hasTrivialMugerCenter_iff.1
      (NondegenerateBraidedFusionCat.hasTrivialMugerCenter_obj V)
    refine ⟨hVF, hM, WittGroup.mk_eq_one_iff.2
      (NondegenerateBraidedFusionCat.wittClass_eq_one_iff.1 ?_)⟩
    refine (NondegenerateBraidedFusionCat.wittClass_eq_of_isBraidedEquivalent
      (C := V) hV').symm.trans ?_
    rw [NondegenerateBraidedFusionCat.wittClass,
      NondegenerateBraidedFusionCat.BraidedClass.mk_eq_one_of_FPdimCat_eq_one hV1, Con.coe_one]
  · have hM : (𝟭 (SuperVec ℂ).1).essImage = mugerCenter (SuperVec ℂ).1 := by
      ext X
      exact ⟨fun _ => (mugerCenter_iff (SuperVec ℂ).1).2 fun Y =>
        SymmetricCategory.symmetry X Y, fun _ => Functor.obj_mem_essImage (𝟭 _) X⟩
    exact ⟨⟨hS, hS, inferInstance, inferInstance, inferInstance, inferInstance, hM⟩,
      SuperBraidedFusionCat.of_eq_one
      (C := ⟨(SuperVec ℂ).1, _, _, _, _, _, 𝟭 _, _, hS, inferInstance, inferInstance,
        inferInstance, inferInstance, hM⟩) (exists_relativeCenter_superVec ℂ)⟩
  · rw [hε C hC hc, hV, mul_one]
  · exact WittGroup.mk_eq_mk_iff
  · exact hwitt C D hC hD hc hd
  · let C₀ : NondegenerateBraidedFusionCat.{0, 0} ℂ :=
      ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hC, hc⟩
    exact ⟨_, rfl, (NondegenerateBraidedFusionCat.hasTrivialMugerCenter_obj
      (NondegenerateBraidedFusionCat.reverse C₀) :), WittGroup.mk_reverse C₀⟩
  · intro P _ _ _ _ _ _ _ _ T _ hT hb
    rw [hV, mul_one, (hprod C D P T hC hD hc hd hT hb).2]
  · exact hεs ⟨C, _, _, _, _, _, e, _, hC, inferInstance, inferInstance, inferInstance,
      inferInstance, he⟩
  · exact SuperBraidedFusionCat.of_eq_of_iff
  · exact dimensionSignature_eq_of_isSuperWittEquivalent σ e f
  · let C₀ : SuperBraidedFusionCat.{0, 0} ℂ :=
      ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, e,
        inferInstance, hC, inferInstance, inferInstance, inferInstance, inferInstance, he⟩
    refine ⟨_, rfl, RevBraided.superEmbBraided e,
      (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter C₀.reverse :), ?_⟩
    refine eq_inv_of_mul_eq_one_right ?_
    change PresentedGroup.of (rels := superWittRelators.{0, 0} ℂ) C₀ *
      PresentedGroup.of C₀.reverse = 1
    obtain ⟨P, hP⟩ := SuperBraidedFusionCat.exists_isSuperTensorProduct C₀ C₀.reverse
    rw [← SuperBraidedFusionCat.of_eq_mul_of_isSuperTensorProduct hP]
    exact SuperBraidedFusionCat.of_eq_one
      (SuperBraidedFusionCat.isRelativeCenter_of_isSuperTensorProduct_reverse hP)
  · intro P _ _ _ _ _ _ h
    exact dimensionSignature_mul_of_isSuperTensorProduct σ e f h
  · rw [hV]
    exact (hcentre A hA ⟨fun _ _ => rfl, fun _ _ => rfl⟩).2
  · rintro s _ ⟨-, -, hsa, hsl, hsf, hsi⟩
    exact @dimensionSignature_relativeCenter σ A _ _ _ _ _ _ hA s _ hsa hsl hsf hsi _
      (inferInstance : RightRigidCategory (centralizer s.essImage).FullSubcategory)

end StandardForms.GaloisSignature
