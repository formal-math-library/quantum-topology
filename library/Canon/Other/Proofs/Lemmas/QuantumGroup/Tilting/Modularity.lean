import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.NegligibleQuotient.Braided
import Canon.Other.Proofs.Lemmas.Category.Modular.SMatrixFamily
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Geometry
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Twist
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.QuotientSemisimple

/-!
# The criterion for a modular quotient of tilting modules

Let the tilting modules carry a ribbon structure whose pivotal structure is that of `K_{2ρ}`, and
let a finite set `A` of dominant weights satisfy the hypotheses under which the classes of the
`T(n)`, `n ∈ A`, are the simple objects of the quotient by negligible morphisms. If the traces of
the double braidings of the `T(n)` form an invertible matrix, the quotient is modular.

## Main statements

* `Canon.LusztigSpecialisation.pivotalCategory_eq_of_isInverseRibbonAction`
* `Canon.LusztigSpecialisation.exists_isModularCategory_tiltingQuotient`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.LusztigSpecialisation

variable {I : Type} {D : CartanDatum I} {ζ : ℂˣ}

/-- A ribbon structure on tilting modules whose braiding is the R-matrix and whose twist is the
inverse ribbon element has the pivotal structure of `K_{2ρ}`. -/
theorem pivotalCategory_eq_of_isInverseRibbonAction [Fintype I] {s : ℂˣ} {word : List I}
    (hD : D.IsFiniteType) (hword : D.IsLongestWord word) (hs : s ^ D.weightDenominator = ζ)
    [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]
    [BraidedCategory (tiltingModules D ζ).FullSubcategory] :
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    ∀ [RibbonCategory (tiltingModules D ζ).FullSubcategory],
    (∀ X Y : (tiltingModules D ζ).FullSubcategory,
      IsRMatrixCommutor D ζ s word X.obj Y.obj (subMap (β_ X Y).hom)) →
    (∀ X : (tiltingModules D ζ).FullSubcategory,
      IsInverseRibbonAction D ζ s word X.obj (subMap (RibbonCategory.twist X).hom)) →
    (RibbonCategory.pivotalCategory : PivotalCategory (tiltingModules D ζ).FullSubcategory) =
      (letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD)
       DualClosed.pivotalCategory (tiltingModules D ζ)) := by
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  intro R hβ htw
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD)
  let Q := DualClosed.pivotalCategory (tiltingModules D ζ)
  have hext : ∀ P P' : PivotalCategory (tiltingModules D ζ).FullSubcategory,
      (∀ X, P.pivotalIso X = P'.pivotalIso X) → P = P' := by
    rintro ⟨p, _, _⟩ ⟨p', _, _⟩ h
    obtain rfl : p = p' := funext h
    rfl
  have h : ∀ X, RibbonCategory.pivotalIso X = Q.pivotalIso X := fun X => by
    have e : (RibbonCategory.twist X).hom = (pivotalTwist (tiltingModules D ζ) hD X).hom :=
      ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <| FGModuleCat.hom_ext <|
        (htw X).unique (isInverseRibbonAction_pivotalTwist (tiltingModules D ζ) hD hword
          (fun _ hX => hX.1) hβ hs X)
    refine Iso.ext ?_
    rw [RibbonCategory.pivotalIso, Iso.trans_hom, e, asIso_hom]
    exact pivotalBalancing_comp_drinfeldMorphism X
  exact hext _ Q h

/-- The criterion for the quotient of tilting modules to be modular. -/
theorem exists_isModularCategory_tiltingQuotient (hD : D.IsFiniteType)
    [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]
    [BraidedCategory (tiltingModules D ζ).FullSubcategory] :
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    ∀ [RibbonCategory (tiltingModules D ζ).FullSubcategory],
    (RibbonCategory.pivotalCategory : PivotalCategory (tiltingModules D ζ).FullSubcategory) =
      (letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD)
       DualClosed.pivotalCategory (tiltingModules D ζ)) →
    ∀ (A : Set (I → ℕ)) [Fintype A] [DecidableEq A]
      (T : A → (tiltingModules D ζ).FullSubcategory) (M : Matrix A A ℂ),
    (∀ a, IsHighestWeightTilting D ζ (T a).obj a.1) →
    (∀ (n : I → ℕ) (U : (tiltingModules D ζ).FullSubcategory), n ∈ A →
      IsHighestWeightTilting D ζ U.obj n → catDim U ≠ 0) →
    (∀ (n : I → ℕ) (U : (tiltingModules D ζ).FullSubcategory),
      IsIndecomposableModule (LusztigSpecialisation D ζ) U.obj →
      IsMaximalWeight D ζ U.obj (fun i => (n i : ℤ)) → n ∉ A → catDim U = 0) →
    (∀ a b, catTrace ((β_ (T a) (T b)).hom ≫ (β_ (T b) (T a)).hom) = M a b • 𝟙 _) →
    IsUnit M →
    ∃ (_ : IsNormalMonoCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : IsNormalEpiCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasFiniteProducts (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasKernels (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasCokernels (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (L : LeftRigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory)),
      letI : Abelian (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := {}
      letI : RigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) :=
        { L with }
      letI : PivotalCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) :=
        RibbonCategory.pivotalCategory
      IsModularCategory ℂ (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) ∧
        Finite (SimpleClass (NegligibleQuotient (tiltingModules D ζ).FullSubcategory)) := by
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  intro R hpiv A _ _ T M hT
  -- generalise the pivotal structure, so as to replace it by that of `K_{2ρ}`
  suffices key : ∀ P : PivotalCategory (tiltingModules D ζ).FullSubcategory,
      P = (letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD)
        DualClosed.pivotalCategory (tiltingModules D ζ)) →
      ∀ _ : IsSpherical (tiltingModules D ζ).FullSubcategory,
      (∀ (n : I → ℕ) (U : (tiltingModules D ζ).FullSubcategory), n ∈ A →
        IsHighestWeightTilting D ζ U.obj n → catDim U ≠ 0) →
      (∀ (n : I → ℕ) (U : (tiltingModules D ζ).FullSubcategory),
        IsIndecomposableModule (LusztigSpecialisation D ζ) U.obj →
        IsMaximalWeight D ζ U.obj (fun i => (n i : ℤ)) → n ∉ A → catDim U = 0) →
      ∃ (_ : IsNormalMonoCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
        (_ : IsNormalEpiCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
        (_ : HasFiniteProducts (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
        (_ : HasKernels (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
        (_ : HasCokernels (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
        (L : LeftRigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory)),
        letI : Abelian (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := {}
        letI : RigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) :=
          { L with }
        IsFusionCategory ℂ (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) ∧
        (∀ a, Simple ((NegligibleQuotient.functor
          (tiltingModules D ζ).FullSubcategory).obj (T a))) ∧
        (∀ a b, Nonempty ((NegligibleQuotient.functor
            (tiltingModules D ζ).FullSubcategory).obj (T a) ≅
          (NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj (T b)) → a = b) ∧
        ∀ S : (NegligibleQuotient (tiltingModules D ζ).FullSubcategory), Simple S →
          ∃ a, Nonempty (S ≅ (NegligibleQuotient.functor
            (tiltingModules D ζ).FullSubcategory).obj (T a)) by
    intro hne hzero htr hM
    obtain ⟨hNM, hNE, hFP, hK, hCK, L, hF, hsimple, hinj, hsurj⟩ :=
      key _ hpiv inferInstance hne hzero
    refine ⟨hNM, hNE, hFP, hK, hCK, L, ?_⟩
    let : Abelian (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := {}
    let : RigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := { L with }
    let : PivotalCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) :=
      RibbonCategory.pivotalCategory
    let F := NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory
    have hbij : Function.Bijective fun a => SimpleClass.mk (F.obj (T a)) := by
      refine ⟨fun a b e => hinj a b (SimpleClass.mk_eq_mk_iff.1 e), fun c => ?_⟩
      obtain ⟨a, ⟨e⟩⟩ := hsurj c.rep inferInstance
      exact ⟨a, by rw [← SimpleClass.mk_rep c]; exact SimpleClass.mk_eq_mk_iff.2 ⟨e.symm⟩⟩
    have : Finite (SimpleClass (NegligibleQuotient (tiltingModules D ζ).FullSubcategory)) :=
      Finite.of_surjective _ hbij.2
    have hh : (Matrix.of fun a b => hopfLinkScalar ℂ (F.obj (T a)) (F.obj (T b))) = M := by
      ext a b
      exact endScalar_eq_iff.2 (congrArg F.map (htr a b))
    have hmod : IsModularCategory ℂ
        (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) :=
      { hF with isUnit_sMatrix := fun {_} => isUnit_sMatrix_of_bijective _ hbij (hh ▸ hM) }
    exact ⟨hmod, this⟩
  intro P hP
  subst hP
  intro _ hne hzero
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  obtain ⟨⟨hNM, hNE, hFP, hK, hCK, L, hF⟩, -, hsimple, hinj, hsurj⟩ :=
    exists_isFusionCategory_simples_tiltingQuotient hD A (fun n hn => ⟨_, hT ⟨n, hn⟩⟩)
      (fun n hn U hU => hne n U hn hU) hzero
  refine ⟨hNM, hNE, hFP, hK, hCK, L, hF, fun a => hsimple _ _ a.2 (hT a),
    fun a b h => Subtype.ext (hinj _ _ _ _ a.2 b.2 (hT a) (hT b) h), fun S hS => ?_⟩
  obtain ⟨n, U, hn, hU, ⟨e⟩⟩ := hsurj S hS
  obtain ⟨e'⟩ := exists_iso_of_isHighestWeightTilting hD (hT ⟨n, hn⟩) hU
  exact ⟨⟨n, hn⟩, ⟨e ≪≫ (NegligibleQuotient.functor _).mapIso e'⟩⟩

/-- The dimension of a tilting module isomorphic to the Weyl module of a weight of the fundamental
alcove is not zero. -/
theorem catDim_ne_zero_of_linearEquiv_weylModule [Fintype I] (hD : D.IsSimple)
    (hg : D.symmetriserGcd = 1)
    [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]
    (X : (tiltingModules D ζ).FullSubcategory) {n : I → ℕ}
    (e : X.obj ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n)
    (hn : (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove (orderOf (ζ ^ 2))) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1)
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    letI := DualClosed.pivotalCategory (tiltingModules D ζ)
    catDim X ≠ 0 := by
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1)
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  intro h
  refine trace_pivotalElement_weylModule_ne_zero hD hg hn ?_
  rw [← catTrace_id] at h
  have h' := congrArg (fun m : 𝟙_ (tiltingModules D ζ).FullSubcategory ⟶ 𝟙_ _ =>
    (m.hom.hom.hom.hom (1 : ℂ) : ℂ)) h
  have h'' : LinearMap.trace ℂ X.obj (X.obj.action (pivotalElement D ζ)) = 0 :=
    (FGModuleCatPivotal.catTrace_eq_trace ℂ X.obj.toFGModuleCat
      (𝟙 _ ≫ FGModuleCat.ofHom (X.obj.action (pivotalElement D ζ)))).symm.trans h'
  rw [← h'', ← LinearMap.trace_conj' _ (e.restrictScalars ℂ).symm]
  congr 1
  ext w
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact (LinearMap.map_smul e.symm.toLinearMap (pivotalElement D ζ) (e w)).trans
    (congrArg (fun z => pivotalElement D ζ • z) (e.symm_apply_apply w))

end Canon.LusztigSpecialisation

end
