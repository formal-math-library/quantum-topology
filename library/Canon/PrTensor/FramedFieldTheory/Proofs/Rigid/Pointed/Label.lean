/-
Labels of pointed 1-morphisms over the cp-rigid braided tensor categories.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitInclusionSnd
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PointAdjunctions
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Pairing
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.InvertibleClasses
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.PointWhisker
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Transport

/-!
# Labels of pointed 1-morphisms

Let `F` be a 1-morphism between two objects of `RigidBrTens` whose composite with the point of
the source is identified with a cp-rigid algebra `D`. Then `F` is isomorphic to an algebra `C`
with the tensor category of `D`, so in `RigidBrTens`, and in such a way that the identification
becomes free of rank one on the right: the central structure of `F` is carried along the two
invertible bimodule categories between its category, that of the composite and that of `D`.

* `BraidedDualizability.RigidField.exists_centred_transport`, `exists_transported_class`: the
  carried algebra.
* `BraidedDualizability.RigidField.exists_label_of_right_equivalence`, `exists_label`: the label.
* `BraidedDualizability.RigidField.isOneIn_of_toTensCat_eq`: `RigidBrTens` has such labels.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells
open scoped CategoryTheory.Prod

namespace BraidedDualizability.RigidField

open Reading LevelOne TensBridge

attribute [local instance] brBraided bimoduleCategory CentralAlg.leftAction
  CentralAlg.rightAction CenteredBimod.leftAction CenteredBimod.rightAction
  CentralAlg.Composite.monoidal

variable {k : Type u} [Field k]

/-- The central structure of an algebra carried along an invertible bimodule category. -/
theorem exists_centred_transport {X Y : BrTensCat k} (F : CentralAlg X Y) {T : TensCat k}
    (M : BimodCatB F.toTensCat T) {N : BimodCatB T F.toTensCat}
    (c₁ : BimodCatB.Composite M N (BimodCatB.regular F.toTensCat))
    (c₂ : BimodCatB.Composite N M (BimodCatB.regular T)) :
    letI := T.isPrTensor.monoidalPreadditiveB
    letI := T.isPrTensor.monoidalLinear
    ∃ (d : Canon.CentralStructure k (br X).carrier (br Y).carrier (tens T).carrier)
      (a : CenteredBimod F (algBack (Canon.CentralAlgebra.mk (tens T) d))),
      a.toBimodCatB = M := by
  obtain ⟨d, ⟨ηl⟩, ⟨ηr⟩⟩ := exists_transport (M := bimod M) (N := bimod N)
    (T₁ := bimodComposite c₁) (T₂ := bimodComposite c₂)
    (isBalancedDeligneKellyProduct_bimodComposite c₁)
    (isBalancedDeligneKellyProduct_bimodComposite c₂) (alg F).central
  exact ⟨d, centeredBack ((algBackIso (Canon.CentralAlgebra.mk (tens T) d)).symm.target
    ⟨bimod M, ηl, ηr⟩), rfl⟩

/-- Let the first factor `C` of two composites be free on the unit over the middle object and let
`Q` be the horizontal composite of `C` with `N`. If `N` is an inverse of `M` with the left action
restricted along the inclusion of the second factor, `M` composed with `Q` is free of rank one on
the right. -/
theorem exists_generator_composite_hcomposite {A₁ A₂ A₃ : BrTensCat k} {C : CentralAlg A₁ A₂}
    (hp : (C.right ⋙ Center.forget C.carrier).IsEquivalence) {C₂ D₂ : CentralAlg A₂ A₃}
    {CC DD : CentralAlg A₁ A₃} {cC : CentralAlg.Composite C C₂ CC}
    {cD : CentralAlg.Composite C D₂ DD} {N : CenteredBimod C₂ D₂} {Q : CenteredBimod CC DD}
    (h : CenteredBimod.HComposite (CenteredBimod.regular C) N cC cD Q)
    {M : BimodCatB D₂.toTensCat CC.toTensCat} {M' : BimodCatB CC.toTensCat D₂.toTensCat}
    {R : BimodCatB D₂.toTensCat DD.toTensCat} (c : BimodCatB.Composite M Q.toBimodCatB R)
    (c' : BimodCatB.Composite M M' (BimodCatB.regular D₂.toTensCat))
    (e : Nonempty (Bicategory.Equivalence
      (restrictLeft (sndInclusion cC) (isCocontinuousLinear_sndInclusion cC) M')
      N.toBimodCatB)) :
    ∃ r : R.carrier,
      ((MonoidalRightAction.curriedAction DD.carrier R.carrier).flip.obj r).IsEquivalence := by
  have := isEquivalence_sndInclusion hp cC
  have := isEquivalence_sndInclusion hp cD
  have := isEquivalence_hcomposite_snd hp h
  obtain ⟨t₀⟩ := e
  obtain ⟨t₁⟩ := nonempty_equivalence_of_linearOver
    (sndInclusion cC) (isCocontinuousLinear_sndInclusion cC) (sndInclusion cD)
    (isCocontinuousLinear_sndInclusion cD) (Q := Q.toBimodCatB) (N := N.toBimodCatB)
    (V := h.functor.functor.obj (𝟙_ C.carrier : (CenteredBimod.regular C).carrier))
    (h.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 _)
    (hcompositeSndLeftLinearOver h _) (hcompositeSndRightLinearOver h _)
    (isBilinearOver_hcomposite_snd h _)
  let t := Bicategory.Equivalence.mkOfAdjointifyCounit
    (t₀.unit ≪≫ whiskerLeftIso t₀.hom ((Bicategory.leftUnitor _).symm ≪≫
      whiskerRightIso t₁.unit t₀.inv ≪≫ Bicategory.associator _ _ _) ≪≫
      (Bicategory.associator _ _ _).symm)
    (Bicategory.associator _ _ _ ≪≫ whiskerLeftIso t₁.inv ((Bicategory.associator _ _ _).symm ≪≫
      whiskerRightIso t₀.counit _ ≪≫ Bicategory.leftUnitor _) ≪≫ t₁.counit)
  exact exists_generator_of_restrict_inverse c c' (sndInclusion cC)
    (isCocontinuousLinear_sndInclusion cC) (sndInclusion cD)
    (isCocontinuousLinear_sndInclusion cD) t

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {i j : (oneLabels P).Bicat C₀}

/-- Let `C` be free on the unit over its target and `E` a composite of `C` and `F`. The central
structure of `F` carried along the inclusion into `E` and an invertible bimodule category `N` out
of `E` gives an invertible class, with bimodule category `N` restricted along the inclusion. -/
theorem exists_transported_class {U V : (⊤ : SubBrTens k).Obj} {W : BrTensCat k}
    {C : CentralAlg W U.1} (hp : (C.right ⋙ Center.forget C.carrier).IsEquivalence)
    (F : (⊤ : SubBrTens k).One U V) {E : CentralAlg W V.1} (cF : CentralAlg.Composite C F.1 E)
    {Z : TensCat k} {N : BimodCatB E.toTensCat Z} {M : BimodCatB Z E.toTensCat}
    (c₁ : BimodCatB.Composite N M (BimodCatB.regular E.toTensCat))
    (c₂ : BimodCatB.Composite M N (BimodCatB.regular Z)) :
    letI := Z.isPrTensor.monoidalPreadditiveB
    letI := Z.isPrTensor.monoidalLinear
    ∃ (d : Canon.CentralStructure k (br U.1).carrier (br V.1).carrier (tens Z).carrier)
      (J : (⊤ : SubBrTens k).Two F ⟨algBack (Canon.CentralAlgebra.mk (tens Z) d), trivial⟩),
      IsIso (twoClass P J) ∧
        Nonempty (Bicategory.Equivalence
          (restrictLeft (sndInclusion cF) (isCocontinuousLinear_sndInclusion cF) N)
          J.1.toBimodCatB) := by
  have := isEquivalence_sndInclusion hp cF
  have he := isCocontinuousLinear_sndInclusion cF
  obtain ⟨L, K₁, K₂, ⟨a₁⟩, ⟨a₂⟩, hK₁, hK₂⟩ :=
    @exists_inverse_of_equivalence _ _ F.1.toTensCat E.toTensCat (sndInclusion cF).asEquivalence
      (inferInstanceAs (sndInclusion cF).Monoidal) he
  obtain ⟨f₁⟩ := hK₁.map fun e =>
    Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm
  obtain ⟨f₂⟩ := hK₂.map fun e =>
    Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm
  obtain ⟨b₁⟩ := nonempty_composite_of_equivalence a₁ f₁
  obtain ⟨b₂⟩ := nonempty_composite_of_equivalence a₂ f₂
  obtain ⟨dE, a, ha⟩ :=
    exists_centred_transport F.1
      (restrictLeft (sndInclusion cF) he (BimodCatB.regular E.toTensCat)) b₁ b₂
  let E₁ : (⊤ : SubBrTens k).One U V :=
    ⟨algBack (Canon.CentralAlgebra.mk (tens E.toTensCat) dE), trivial⟩
  obtain ⟨dZ, b, hb⟩ := exists_centred_transport E₁.1 (T := Z) N c₁ c₂
  let a' : (⊤ : SubBrTens k).Two F E₁ := ⟨a, trivial⟩
  let b' : (⊤ : SubBrTens k).Two E₁ ⟨algBack (Canon.CentralAlgebra.mk (tens Z) dZ), trivial⟩ :=
    ⟨b, trivial⟩
  have : IsIso (twoClass P a') := isIso_twoClass_of_inverse P a' (N := L) (ha ▸ b₁) (ha ▸ b₂)
  have : IsIso (twoClass P b') := isIso_twoClass_of_inverse P b' (N := M) (hb ▸ c₁) (hb ▸ c₂)
  refine ⟨dZ, (twoComposite a' b').1.2.2, ?_, ?_⟩
  · rw [← twoClass_composite P (twoComposite a' b').2]
    change IsIso (twoClass P a' ≫ twoClass P b')
    infer_instance
  · obtain ⟨c⟩ := nonempty_composite_restrictLeft_regular (F := sndInclusion cF) (hF := he) N
    exact nonempty_equivalence_composite c
      (ha ▸ hb ▸ (twoComposite a' b').2.toComposite :)

/-- Let `π` be free on the unit over its target. A 1-morphism `F` whose composite with `π` is
identified with `D` has a label with the tensor category of `D`, for which the identification has
a right generator. -/
theorem exists_label_of_right_equivalence {l : (oneLabels P).Bicat C₀} (π : l ⟶ i)
    (hp : (((oneLabels P).label C₀ π).1.right ⋙
      Center.forget ((oneLabels P).label C₀ π).1.carrier).IsEquivalence)
    {F : i ⟶ j} {D : l ⟶ j} (ε : D ≅ π ≫ F) :
    ∃ (C : i ⟶ j) (θ : C ≅ F),
      ((oneLabels P).label C₀ C).1.toTensCat = ((oneLabels P).label C₀ D).1.toTensCat ∧
        HasRightGenerator P (ε.hom ≫ π ◁ θ.inv) := by
  obtain ⟨M, hM⟩ := exists_twoMor_eq P ε.hom
  have hiso : IsIso (twoClass P M) := by
    refine ⟨(oneLabels P).cellHom C₀ ε.inv, ?_, ?_⟩
    · exact (congrArg (· ≫ _) (congrArg ((oneLabels P).cellHom C₀) hM)).trans
        (congrArg ((oneLabels P).cellHom C₀) ε.hom_inv_id)
    · exact (congrArg (_ ≫ ·) (congrArg ((oneLabels P).cellHom C₀) hM)).trans
        (congrArg ((oneLabels P).cellHom C₀) ε.inv_hom_id)
  obtain ⟨N, ⟨m₁⟩, ⟨m₂⟩⟩ := exists_inverse_of_isIso P M
  obtain ⟨d, J, hJ, hJ'⟩ := exists_transported_class P hp ((oneLabels P).label C₀ F)
    (oneComposite (⊤ : SubBrTens k) ((oneLabels P).label C₀ π) ((oneLabels P).label C₀ F)).2
    (Z := ((oneLabels P).label C₀ D).1.toTensCat) m₂ m₁
  let C : i ⟶ j := (⟨algBack (Canon.CentralAlgebra.mk
    (tens ((oneLabels P).label C₀ D).1.toTensCat) d), trivial⟩ :
      (⊤ : SubBrTens k).One i.val j.val)
  have : IsIso (twoMor P C₀ (f := F) (g := C) J) := by
    obtain ⟨ψ, h₁, h₂⟩ := hJ.out
    exact ⟨(oneLabels P).cell C₀ ψ, (oneLabels P).cellHom_injective C₀ h₁,
      (oneLabels P).cellHom_injective C₀ h₂⟩
  refine ⟨C, (asIso (twoMor P C₀ (f := F) (g := C) J)).symm, rfl, ?_⟩
  obtain ⟨Q, ⟨h⟩, hQ⟩ := exists_whiskerLeft P C₀ π (g := F) (g' := C) J
  rw [Iso.symm_inv, asIso_hom, hQ, ← hM]
  refine ⟨(twoComposite M Q).1.2.2, (twoMor_comp P (twoComposite M Q).2).symm, ?_⟩
  exact exists_generator_composite_hcomposite hp h (twoComposite M Q).2.toComposite m₁ hJ'

variable {R : SubBrTens k}

/-- A 1-morphism between objects of `RigidBrTens` with the tensor category of one of its
1-morphisms out of the vector spaces is one of them. -/
theorem isOneIn_of_toTensCat_eq (hR : R.IsRigidBrTens) (hi : R.obj i.val.1) (hj : R.obj j.val.1)
    {C : i ⟶ j} {D : vectObj P C₀ ⟶ j}
    (h : ((oneLabels P).label C₀ C).1.toTensCat = ((oneLabels P).label C₀ D).1.toTensCat)
    (hD : IsOneIn P C₀ R D) : IsOneIn P C₀ R C := by
  refine (hR.2.1 (X := ⟨i.val.1, hi⟩) (Y := ⟨j.val.1, hj⟩) _).2 ?_
  have hc : IsCpRigid k ((oneLabels P).label C₀ D).1.toTensCat.carrier :=
    (hR.2.1 (X := ⟨BrTensCat.vect k, R.obj_vect⟩) (Y := ⟨j.val.1, hj⟩) _).1 hD
  change IsCpRigid k ((oneLabels P).label C₀ C).1.toTensCat.carrier
  rw [h]
  exact hc

/-- A 1-morphism between objects of `R` whose composite with the point is identified with one of
`R` has a label there, for which the identification has a right generator, when the 1-morphisms
with the tensor category of one of `R` out of the vector spaces are in `R`. -/
theorem exists_label
    (hone : ∀ {C : i ⟶ j} {D : vectObj P C₀ ⟶ j},
      ((oneLabels P).label C₀ C).1.toTensCat = ((oneLabels P).label C₀ D).1.toTensCat →
        IsOneIn P C₀ R D → IsOneIn P C₀ R C)
    {F : i ⟶ j} {D : vectObj P C₀ ⟶ j} (hD : IsOneIn P C₀ R D)
    (ε : D ≅ pointLabel P C₀ i ≫ F) :
    ∃ (C : i ⟶ j) (θ : C ≅ F), IsOneIn P C₀ R C ∧
      HasRightGenerator P (ε.hom ≫ pointLabel P C₀ i ◁ θ.inv) := by
  obtain ⟨C, θ, e, h⟩ := exists_label_of_right_equivalence P (pointLabel P C₀ i)
    (isEquivalence_right_point i.val.1) ε
  exact ⟨C, θ, hone e hD, h⟩

end BraidedDualizability.RigidField

end
