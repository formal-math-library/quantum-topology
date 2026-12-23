/-
Domain walls between Reshetikhin–Turaev theories: proof.
-/
import Canon.Lemmas.DefectTQFT.Walls.FrobeniusInclusion
import Canon.Lemmas.DefectTQFT.Walls.Indecomposable.Walls
import Canon.Lemmas.DefectTQFT.Walls.Labels.Correspondence
import Canon.Lemmas.DefectTQFT.Walls.Labels.FrobeniusPseudofunctor
import Canon.Lemmas.DefectTQFT.Walls.Labels.Morita
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Classification
import Canon.Lemmas.DefectTQFT.Walls.Proofs.IsomorphicWalls
import Canon.Lemmas.DefectTQFT.Walls.UnderlyingPivotal
import Canon.Lemmas.DefectTQFT.Walls.WittLocalPair
import Canon.Lemmas.DefectTQFT.Walls.WittTrivialisation
import Canon.Lemmas.DefectTQFT.Walls.ZeroWalls
import Canon.Lemmas.FurtherNotions.CommutativeDatum.Proofs.RegionTheory
import Canon.Lemmas.FurtherNotions.WallStates.Proofs.SphereStates
import Canon.TensorCat.CentreFunctor.Nondegenerate.Proofs
import Canon.TensorCat.SurfaceDefects.DomainWalls.Statements

/-!
# Proof of the classification of domain walls

Witt equivalent modular categories are local modules of two algebras in one modular category.
For such a pair the regions carry the theories of the local modules, the states of a sphere around a
point on walls are the maps of bimodules, and the labels of walls are matched with symmetric
Frobenius algebras of bimodules over the pair, and these, through a simple summand of the unit, with
module categories with a trace.

## Main results

* `TensorCat.domainWalls_classified_proved`: the classification.
-/

universe u

open CategoryTheory MonoidalCategory Limits Bicategory MonObj ComonObj
open DefectTQFT RefinedNotions

namespace TensorCat

open DefectTQFT.Walls

/-- **Surface defects between Reshetikhin–Turaev theories and Frobenius algebras.**

Route: the results the source cites, with names in `DefectTQFT.Walls`.  Witt equivalent modular
categories as local modules of two algebras: `exists_localModulePair_of_center`; modularity of
local modules: `isModular_twistIso`; the bimodules over the pair are indecomposable multifusion:
`isMultifusion_bimodulesOverPair`, `isIndecomposableMultifusion_bimodulesOverPair`; the theories of
the regions: the orbifold by the datum of the label is the theory of the modules over the datum,
and these are the local modules (`FurtherNotions.CommutativeDatum.exists_isMonoidallyIsomorphic`); the
points: the solid balls with a coupon are the states of the sphere with two punctures
(`Supplements.bijective_fillingVector`), and by graphical calculus the cylinder with the walls
projects them onto the maps of bimodules (`FurtherNotions.WallStates.coe_sphereStates`), so that walls
are isomorphic in the theory exactly when their labels are equivalent
(`RefinedNotions.areIsomorphicWalls_iff`); the Witt trivialisation by a spherical component:
`exists_isRibbonWittTrivialisation`, `isDeligneProduct_wittFunctor`, `isSpherical_component`; wall
labels as algebras of bimodules: `RefinedNotions.isBicategoryEquivalence_frobeniusLabels`,
`exists_underlyingAlgebra_eq`, `exists_wallLabel_eq_underlyingAlgebra`; algebras and module
categories, without and with traces: `semisimpleRightModules_isBiequivalence`,
`frobeniusRightModules_isBiequivalence`, where every module category comes from an algebra by
Ostrik's theorem, `exists_semisimpleAlgebra_equivalence`, and with a trace from a symmetric
Frobenius algebra by Schaumann's, `exists_symmetricFrobeniusAlgebra_equivalence`; the inclusion of
the component: `isBicategoryEquivalence_includedSemisimple`,
`isBicategoryEquivalence_includedFrobeniusBicat`, full and faithful on bimodules by
`includedAlgebras_mapFunctor_isEquivalence`, while every algebra is Morita equivalent to one of the
component (Kong–Zheng, Remark 3.9) by `exists_included_equivalence`; walls are nonzero exactly when
their module categories are: `isZero_wallLabel_iff`, `isZero_iff_forall_isZero`.
Departures: indecomposability comes from the trivial Müger centre and not from a fusion centre of
the bimodules; the composite functor to the centre of the component is shown to be a Deligne
product by one count of Frobenius–Perron dimensions; its sphericity comes from a counit that does
not vanish on the idempotent of the summand.
-/
theorem domainWalls_classified_proved :
    (∀ C D : LinearRibbonCat.{u, 0} ℂ, IsRibbonWittEquivalent ℂ C.twist D.twist →
      DefectTQFT.AreLocalModulePair ℂ C.twist D.twist) ∧
    ∀ K : LinearRibbonCat.{u, 0} ℂ,
      let E := K.Obj
      let θ : 𝟭 E ≅ 𝟭 E := K.twist
      ∀ (hE : IsModular ℂ θ) (A B : E) [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
        [IsCommMonObj B] (hA : IsPhaseAlgebra ℂ θ hE.1.2.1 A) (hB : IsPhaseAlgebra ℂ θ hE.1.2.1 B),
      letI : PivotalCategoryB E := twistPivotal θ hE.1.2.1
      let LA := LocalMod A
      let LB := LocalMod B
      ∃ (_ : IsIdempotentComplete E) (_ : HasCoequalizers E)
        (_ : ∀ X : E, PreservesColimits (tensorLeft X))
        (_ : ∀ X : E, PreservesColimits (tensorRight X))
        (_ : RightRigidCategory LA) (_ : RightRigidCategory LB)
        (θA : 𝟭 LA ≅ 𝟭 LA) (θB : 𝟭 LB ≅ 𝟭 LB),
        (((∀ N : LA, (θA.hom.app N).1 = θ.hom.app N.X) ∧
          ∀ N : LB, (θB.hom.app N).1 = θ.hom.app N.X) ∧
        IsModular ℂ θA ∧ IsModular ℂ θB) ∧
        let M := BimodulesOverPair hA.2.comul_mul hB.2.comul_mul
        ∃ (_ : RightRigidCategory M) (p : PivotalCategoryB M) (_ : HasCoequalizers M)
          (_ : ∀ X : M, PreservesColimits (tensorLeft X))
          (_ : ∀ X : M, PreservesColimits (tensorRight X)),
          let AlgM := SymmetricFrobeniusAlgebra M
          let Wall := WallLabel A B
          let alg : Wall → Mon E := fun Φ => .mk (WallLabel.algebra Φ).obj
          let Lab : Wall → AlgM → Prop := fun Φ Ψ =>
            letI := Ψ.frobenius
            WallLabel.algebra Φ = BimodulesOverPair.underlyingAlgebra _ _ Ψ.obj
          ((∃ r : ℂ, Nonempty (RTTheory ℂ θ r)) ∧ ∀ {r : ℂ} (Z : RTTheory ℂ θ r),
            (∃ (s : ℂ) (Z' : RTTheory ℂ θA s)
              (O : OrbifoldRTTheory (commutativeDatum hE.1 A hA.2) Z),
              O.IsMonoidallyIsomorphic Z') ∧
            (∃ (s : ℂ) (Z' : RTTheory ℂ θB s)
              (O : OrbifoldRTTheory (commutativeDatum hE.1 B hB.2) Z),
              O.IsMonoidallyIsomorphic Z') ∧
            ∀ (Φ Φ' : Wall) (X Y : Bimod (alg Φ) (alg Φ')),
              (WallLabel.sphereStates Z X Y : Set (X.X ⟶ Y.X)) = Set.range Bimod.Hom.hom) ∧
          (IsUnderlyingPivotal p ∧
            IsIndecomposableMultifusion ℂ M ∧ ∃ (U : M) (_ : Retract U (𝟙_ M)), Simple U) ∧
          ((∃ v : Pseudofunctor Wall (FrobeniusAlgebraBicat M),
            IsBicategoryEquivalence v ∧ ∀ Φ : Wall, Lab Φ (v.obj Φ)) ∧
          (∀ Ψ : AlgM, ∃ Φ : Wall, Lab Φ Ψ) ∧
          (∀ {r : ℂ} (Z : RTTheory ℂ θ r) (Φ Φ' : Wall) (Ψ Ψ' : AlgM),
            Lab Φ Ψ → Lab Φ' Ψ' →
              (AreIsomorphicWalls Z Φ Φ' ↔
                Nonempty (Bicategory.Equivalence (B := FrobeniusAlgebraBicat M) Ψ Ψ'))) ∧
          ∀ Ψ : AlgM, letI := Ψ.frobenius; IsSemisimple (RightMod Ψ.obj)) ∧
          ∀ {U : M} (R : Retract U (𝟙_ M)) [Simple U],
            let e := R.r ≫ R.i
            let W := (componentSubcategory e e).FullSubcategory
            ∃ (_ : MonoidalPreadditive W) (_ : MonoidalLinear ℂ W) (_ : RigidCategory W)
              (_ : PivotalCategoryB W)
              (_ : ∀ X : W, PreservesColimits (tensorLeft X))
              (_ : ∀ X : W, PreservesColimits (tensorRight X)),
              let AlgW := SymmetricFrobeniusAlgebra W
              let Mods := fun F : AlgW => letI := F.frobenius; RightMod F.obj
              let Tr := TracedModuleCategory.{0, 0, u} ℂ W
              let Cat := fun N : Tr => N.toLinearModuleCat.carrier
              (IsRestrictedPivotal R ∧ DefectTQFT.IsRibbonWittTrivialisation ℂ θA θB W) ∧
              (∀ F : AlgW, ∃ Θ : ModuleTrace ℂ W (Mods F), ∀ (N : Mods F) (f : N ⟶ N),
                  Θ.tr N f • 𝟙 (𝟙_ W) = PivotalCategoryB.leftTrace f.1) ∧
              (∃ (i : Pseudofunctor (SemisimpleAlgebraBicat W)
                    (ModuleCategoryBicat.{0, 0, u} ℂ W))
                  (ii : Pseudofunctor (SemisimpleAlgebraBicat W) (SemisimpleAlgebraBicat M))
                  (iii : Pseudofunctor (FrobeniusAlgebraBicat W)
                    (TracedModuleCategoryBicat.{0, 0, u} ℂ W))
                  (iv : Pseudofunctor (FrobeniusAlgebraBicat W) (FrobeniusAlgebraBicat M)),
                (IsBicategoryEquivalence i ∧ IsBicategoryEquivalence ii ∧
                IsBicategoryEquivalence iii ∧ IsBicategoryEquivalence iv ∧
                IsRestriction i (rightModules (C := W) ℂ) ∧ IsRestriction ii (includedAlgebras R) ∧
                IsRestriction iii (rightModules (C := W) ℂ) ∧
                IsRestriction iv (includedAlgebras R)) ∧
              ((∀ F : AlgW, letI := F.frobenius
                letI : FrobeniusObj (iv.obj F).obj := (iv.obj F).frobenius
                HEq Δ[(iv.obj F).obj] Δ[F.obj].hom ∧ HEq ε[(iv.obj F).obj] (ε[F.obj].hom ≫ R.i)) ∧
              ∀ F F' : AlgW,
                Nonempty (Bicategory.Equivalence (B := FrobeniusAlgebraBicat W) F F') ↔
                  IsModuleEquivalent ℂ W (Mods F) (Mods F')) ∧
              let Fits : Wall → Tr → Prop :=
                fun Φ N => ∃ (Ψ : AlgM) (F : AlgW),
                  Lab Φ Ψ ∧
                  Nonempty (Bicategory.Equivalence (B := FrobeniusAlgebraBicat M) Ψ (iv.obj F)) ∧
                  IsModuleEquivalent ℂ W (Cat N) (Mods F)
              (∀ Φ, ∃ N, Fits Φ N) ∧ (∀ N, ∃ Φ, Fits Φ N) ∧
              ∀ Φ Φ' N N', Fits Φ N → Fits Φ' N' →
                (∀ {r : ℂ} (Z : RTTheory ℂ θ r),
                  AreIsomorphicWalls Z Φ Φ' ↔ IsModuleEquivalent ℂ W (Cat N) (Cat N')) ∧
                (¬ IsZero (alg Φ).X ↔ ∃ m : Cat N, ¬ IsZero m) ∧
                (WallLabel.IsIndecomposable Φ ↔
                  IsIndecomposableModuleCategory W (Cat N))) := by
  refine ⟨fun C D h => areLocalModulePair_of_isRibbonWittEquivalent h, ?_⟩
  intro K E θ hE A B _ _ _ _ hA hB LA LB
  let _ : PivotalCategoryB E := twistPivotal θ hE.1.2.1
  have := hE.1.1
  have : IsIdempotentComplete E := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite ℂ
  have : HasCoequalizers E := IsMultitensor.hasCoequalizers ℂ E
  have : ∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  have : ∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  have hcA := isCondensable_and_twist_app_eq_id (k := ℂ) hE.1.2 A hA.2 hA.1
  have hcB := isCondensable_and_twist_app_eq_id (k := ℂ) hE.1.2 B hB.2 hB.1
  obtain ⟨hcA, htA⟩ := hcA
  obtain ⟨hcB, htB⟩ := hcB
  have hrA := nonempty_rightRigid_localMod (k := ℂ) hE hcA
  have hrB := nonempty_rightRigid_localMod (k := ℂ) hE hcB
  obtain ⟨rA⟩ := hrA
  obtain ⟨rB⟩ := hrB
  have hc := (inferInstance : IsFusion ℂ E).toIsMultifusion.toIsMultitensor.rigid
  have hr := IsAlgClosed.exists_pow_nat_eq (premodularDim ℂ θ) two_pos
  obtain ⟨c⟩ := hc
  obtain ⟨r, hr⟩ := hr
  have hM := hasTrivialMugerCenter_of_isModular (k := ℂ) hE
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, rA, rB,
    LocalMod.twistIso hE.1.2.1 htA, LocalMod.twistIso hE.1.2.1 htB,
    ⟨⟨fun _ => rfl, fun _ => rfl⟩, isModular_twistIso hE hcA htA, isModular_twistIso hE hcB htB⟩,
    ?_⟩
  intro M
  let p : PivotalCategoryB M := BimodulesOverPair.pivotalCategory _ _ hA.2 hB.2
  have : MonoidalPreadditive M := by infer_instance
  have : MonoidalLinear ℂ M := by infer_instance
  have hmf : IsMultifusion ℂ M := isMultifusion_bimodulesOverPair _ _ ℂ
  have hind := isIndecomposableMultifusion_bimodulesOverPair hA.2.comul_mul hB.2.comul_mul ℂ hM
    hA.1 hB.1
  have : HasCoequalizers M := IsMultitensor.hasCoequalizers ℂ M
  have : ∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  have : ∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  refine ⟨inferInstance, p, inferInstance, inferInstance, inferInstance, ?_⟩
  intro AlgM Wall alg IsLab
  let _ : RigidCategory E :=
    { toRightRigidCategory := inferInstance, toLeftRigidCategory := c.toLeftRigidCategory }
  refine ⟨⟨⟨r, (RT.exists_rtTheory_of_isModular hE hr).nonempty⟩, fun Z =>
    ⟨FurtherNotions.CommutativeDatum.exists_isMonoidallyIsomorphic hE hA (fun _ => rfl) Z,
      FurtherNotions.CommutativeDatum.exists_isMonoidallyIsomorphic hE hB (fun _ => rfl) Z,
      fun _ _ => FurtherNotions.WallStates.coe_sphereStates Z⟩⟩, ?_⟩
  refine ⟨⟨isUnderlyingPivotal_pivotalCategory _ _ hA.2 hB.2, hind,
    DefectTQFT.Walls.exists_simple_retract_unit _ _ ℂ hM hA.1 hB.1⟩, ?_⟩
  have hlab : ∀ (Φ Φ' : Wall) (Ψ Ψ' : AlgM), IsLab Φ Ψ → IsLab Φ' Ψ' →
      (Nonempty (Bicategory.Equivalence Φ Φ') ↔
        Nonempty (Bicategory.Equivalence (B := FrobeniusAlgebraBicat M) Ψ Ψ')) :=
    fun Φ Φ' Ψ Ψ' h h' => (nonempty_equivalence_wallLabel_iff h h').trans
      (nonempty_equivalence_induced_iff (g := fun F : AlgM =>
        AlgebraBicat.mk { X := F.obj, mon := F.frobenius.toMonObj }) (x := Ψ) (y := Ψ')).symm
  have hto : ∀ Φ : Wall, ∃ Ψ : AlgM, IsLab Φ Ψ := fun Φ =>
    exists_underlyingAlgebra_eq _ _ hA.2 hB.2 Φ
  have hfrom : ∀ Ψ : AlgM, ∃ Φ : Wall, IsLab Φ Ψ :=
    exists_wallLabel_eq_underlyingAlgebra _ _ hA.2 hB.2
  refine ⟨⟨⟨frobeniusLabels hA.2 hB.2, isBicategoryEquivalence_frobeniusLabels hA.2 hB.2,
    frobeniusLabels_obj hA.2 hB.2⟩, hfrom,
    fun Z Φ Φ' Ψ Ψ' h h' => (areIsomorphicWalls_iff Z Φ Φ').trans (hlab Φ Φ' Ψ Ψ' h h'),
    fun Ψ => ModuleMorita.isSemisimple_of_isSeparableAlgebra ℂ
      (isSeparableAlgebra_of_comul_mul Ψ.isDeltaSeparableSymmetric.comul_mul)⟩, ?_⟩
  intro U R hU e W
  have hW := exists_isRibbonWittTrivialisation hE hA hB
    (θA := LocalMod.twistIso hE.1.2.1 htA) (θB := LocalMod.twistIso hE.1.2.1 htB)
    (fun _ => rfl) (fun _ => rfl) hA.2.comul_mul hB.2.comul_mul R hU
  obtain ⟨rW, pW, hR, hWitt⟩ := hW
  have hsf : IsSphericalFusion ℂ W := hWitt.1
  have : HasCoequalizers W := IsMultitensor.hasCoequalizers ℂ W
  have : ∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  have : ∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  have hC := hind.isIndecomposable
  refine ⟨inferInstance, inferInstance, rW, pW, inferInstance, inferInstance, ?_⟩
  intro AlgW Mods Tr Cat
  refine ⟨⟨hR, hWitt⟩, fun F => exists_moduleTrace_rightMod ℂ F.isDeltaSeparableSymmetric,
    semisimpleRightModules ℂ, includedSemisimple ℂ R, frobeniusRightModules ℂ,
    includedFrobeniusBicat R hR,
    ⟨semisimpleRightModules_isBiequivalence ℂ,
      isBicategoryEquivalence_includedSemisimple ℂ R hC,
      frobeniusRightModules_isBiequivalence ℂ,
      isBicategoryEquivalence_includedFrobeniusBicat ℂ R hR hC,
      semisimpleRightModules_comp_forget ℂ, includedSemisimple_comp_forget ℂ R,
      frobeniusRightModules_comp_forget ℂ, includedFrobeniusBicat_comp_forget R hR⟩, ?_⟩
  have hsep : ∀ F : AlgW, IsSeparableAlgebra F.obj := fun F =>
    isSeparableAlgebra_of_comul_mul F.isDeltaSeparableSymmetric.comul_mul
  have hmod : ∀ F F' : AlgW,
      Nonempty (Bicategory.Equivalence (B := FrobeniusAlgebraBicat W) F F') ↔
        IsModuleEquivalent ℂ W (Mods F) (Mods F') := fun F F' =>
    nonempty_equivalence_induced_iff.trans
      (nonempty_equivalence_of_iff_rightMod ℂ (hsep F) (hsep F'))
  refine ⟨⟨fun F => ⟨HEq.rfl, HEq.rfl⟩, hmod⟩, ?_⟩
  intro Fits
  have hiv := isBicategoryEquivalence_includedFrobeniusBicat ℂ R hR hC
  refine ⟨fun Φ => ?_, fun N => ?_, fun Φ Φ' N N' h h' => ?_⟩
  · obtain ⟨Ψ, hΨ⟩ := hto Φ
    obtain ⟨F, hF⟩ := hiv.1 Ψ
    obtain ⟨N, hN⟩ := exists_tracedModuleCategory ℂ F
    exact ⟨N, Ψ, F, hΨ, nonempty_equivalence_symm hF, hN⟩
  · obtain ⟨F, hF⟩ := exists_symmetricFrobeniusAlgebra ℂ N
    obtain ⟨Φ, hΦ⟩ := hfrom ((includedFrobeniusBicat R hR).obj F)
    exact ⟨Φ, (includedFrobeniusBicat R hR).obj F, F, hΦ, ⟨Bicategory.Equivalence.id _⟩, hF⟩
  · obtain ⟨Ψ, F, hΨ, hΨF, hN⟩ := h
    obtain ⟨Ψ', F', hΨ', hΨF', hN'⟩ := h'
    have hz : IsZero Φ.algebra.obj ↔ IsZero F.obj :=
      isZero_wallLabel_iff R Φ Ψ.obj hΨ F.obj (nonempty_equivalence_induced_iff.1 hΨF)
    have hNN : Nonempty (Bicategory.Equivalence Φ Φ') ↔ IsModuleEquivalent ℂ W (Cat N) (Cat N') := by
      refine (hlab Φ Φ' Ψ Ψ' hΨ hΨ').trans
        (Iff.trans ⟨fun g => ?_, fun g => ?_⟩
          ((nonempty_equivalence_map_iff (includedFrobeniusBicat R hR) (hiv.2 F F) (hiv.2 F F')
            (hiv.2 F' F) (hiv.2 F' F')).trans
            (nonempty_equivalence_induced_iff.trans
              (nonempty_equivalence_iff_tracedModuleCategory ℂ hN hN'))))
      · exact nonempty_equivalence_trans (nonempty_equivalence_symm hΨF)
          (nonempty_equivalence_trans g hΨF')
      · exact nonempty_equivalence_trans hΨF
          (nonempty_equivalence_trans g (nonempty_equivalence_symm hΨF'))
    exact ⟨fun Z => (areIsomorphicWalls_iff Z Φ Φ').trans hNN,
      (not_congr (hz.trans (isZero_iff_forall_isZero ℂ F.obj hN))).trans not_forall,
      wallLabel_isIndecomposable_iff_moduleCategory ℂ R Φ Ψ.obj hΨ F.obj (hsep F)
        hz (nonempty_equivalence_induced_iff.1 hΨF) (Cat N) hN⟩

end TensorCat
