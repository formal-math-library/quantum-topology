import Canon.RepresentationTheory.GeometricLanglands.DrinfeldCompactification
import Canon.RepresentationTheory.GeometricLanglands.DrinfeldCompactification.Sanity
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.PicardGroup
import Mathlib.NumberTheory.Zsqrtd.Basic

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct DrinfeldCompactificationSanity

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.DrinfeldCompactification

/-- `ℚ[t]`, as polynomials in one variable indexed by `Unit`. -/
abbrev Pt : Type := MvPolynomial Unit ℚ

instance : IsPrincipalIdealRing Pt :=
  IsPrincipalIdealRing.of_surjective (MvPolynomial.uniqueAlgEquiv ℚ Unit).symm.toRingHom
    (MvPolynomial.uniqueAlgEquiv ℚ Unit).symm.surjective

/-- For `B` formally étale over `ℚ[t]`, `b ↦ b • dt` is a bijection `B ≃ Ω[B⁄ℚ]`. -/
theorem bijective_smul_dt (B : Type) [CommRing B] [Algebra Pt B] [Algebra.FormallyEtale Pt B]
    (j : ℚ →+* B) :
    letI := j.toAlgebra
    Function.Bijective fun b : B ↦
      b • KaehlerDifferential.D ℚ B (algebraMap Pt B (MvPolynomial.X ())) := by
  let := j.toAlgebra
  have : IsScalarTower ℚ Pt B := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ Pt B
  let bas := ((KaehlerDifferential.mvPolynomialBasis ℚ Unit).baseChange B).map e
  have hb : bas () = KaehlerDifferential.D ℚ B (algebraMap Pt B (MvPolynomial.X ())) := by
    simp [bas, e, KaehlerDifferential.mvPolynomialBasis_apply]
  have : (fun b : B ↦ b • KaehlerDifferential.D ℚ B (algebraMap Pt B (MvPolynomial.X ()))) =
      bas.equivFun.symm ∘ (Equiv.funUnique Unit B).symm := by
    funext b
    simp [Module.Basis.equivFun_symm_apply, hb]
  rw [this]
  exact bas.equivFun.symm.bijective.comp (Equiv.funUnique Unit B).symm.bijective

/-- Every open of `Spec ℚ[t]` is a basic open `D(g)`. -/
theorem exists_eq_basicOpen (U : TopologicalSpace.Opens (PrimeSpectrum Pt)) :
    ∃ g : Pt, U = PrimeSpectrum.basicOpen g := by
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal
    (PrimeSpectrum.vanishingIdeal (U : Set (PrimeSpectrum Pt))ᶜ)
  have h := PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure (U : Set (PrimeSpectrum Pt))ᶜ
  rw [U.isOpen.isClosed_compl.closure_eq, hg, Ideal.submodule_span_eq,
    PrimeSpectrum.zeroLocus_span] at h
  refine ⟨g, TopologicalSpace.Opens.ext ?_⟩
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, h, compl_compl]

/-- `𝔸¹_ℚ = Spec ℚ[t]`. -/
abbrev X1 : Scheme.{0} := Spec (CommRingCat.of Pt)

/-- The structure map `𝔸¹_ℚ → Spec ℚ`. -/
def proj : X1 ⟶ Spec (CommRingCat.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ Pt))

/-- The sections of `𝔸¹_ℚ` over `U`, with their `ℚ[t]`-algebra structure. -/
abbrev Sec (U : TopologicalSpace.Opens (PrimeSpectrum Pt)) : Type :=
  (Spec.structureSheaf Pt).obj.obj (.op U)

instance (U : TopologicalSpace.Opens (PrimeSpectrum Pt)) : Algebra Pt (Sec U) :=
  StructureSheaf.openAlgebra Pt (.op U)

/-- The sections of `𝔸¹_ℚ` over any open are formally étale over `ℚ[t]`. -/
instance formallyEtale_sections (U : TopologicalSpace.Opens (PrimeSpectrum Pt)) :
    Algebra.FormallyEtale Pt (Sec U) := by
  obtain ⟨g, rfl⟩ := exists_eq_basicOpen U
  have : IsLocalization (Submonoid.powers g) (Sec (PrimeSpectrum.basicOpen g)) :=
    StructureSheaf.IsLocalization.to_basicOpen Pt g
  exact Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)

instance (U : X1.Opens) : Algebra Pt (Sec U) := StructureSheaf.openAlgebra Pt (.op U)

instance (U : X1.Opens) : Algebra.FormallyEtale Pt (Sec U) := formallyEtale_sections U

/-- The presheaf `U ↦ Ω[O(U)⁄ℚ]`. -/
abbrev omegaPre : PresheafOfModules (X1.presheaf ⋙ forget₂ _ _) :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials' proj.constToPresheaf

/-- The ring `O(U)` of the presheaf of modules. -/
abbrev RU (U : X1.Opensᵒᵖ) : Type := (X1.presheaf ⋙ forget₂ CommRingCat RingCat).obj U

/-- `a ↦ a dt`. -/
def dtMap (U : X1.Opensᵒᵖ) : RU U →ₗ[RU U] omegaPre.obj U :=
  LinearMap.toSpanSingleton (RU U) (omegaPre.obj U)
    (CommRingCat.KaehlerDifferential.d (algebraMap Pt (Sec U.unop) (MvPolynomial.X ())))

theorem dtMap_bijective (U : X1.Opensᵒᵖ) : Function.Bijective (dtMap U) :=
  bijective_smul_dt (Sec U.unop) (proj.constToPresheaf.app U).hom

theorem dtMap_apply (U : X1.Opensᵒᵖ) (a : RU U) :
    dtMap U a = a • (show omegaPre.obj U from CommRingCat.KaehlerDifferential.d
      (algebraMap Pt (Sec U.unop) (MvPolynomial.X ()))) :=
  LinearMap.toSpanSingleton_apply _ _ _ _

/-- `dt` is natural: `(a|_V) dt = (a dt)|_V`. -/
theorem dtMap_natural {U V : X1.Opensᵒᵖ} (f : U ⟶ V) (a : RU U) :
    dtMap V ((X1.presheaf ⋙ forget₂ CommRingCat RingCat).map f a) =
      omegaPre.map f (dtMap U a) := by
  rw [dtMap_apply, dtMap_apply, PresheafOfModules.map_smul (M := omegaPre)]
  congr 1
  erw [PresheafOfModules.DifferentialsConstruction.relativeDifferentials'_map_d]
  rfl

/-- `O ≅ Ω'` as presheaves of modules on `𝔸¹_ℚ`: `a ↦ a dt`. -/
def presheafIso : (unitM X1).val ≅ omegaPre :=
  PresheafOfModules.isoMk
    (fun U ↦ (LinearEquiv.ofBijective (dtMap U) (dtMap_bijective U)).toModuleIso)
    (fun U V f ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
      exact dtMap_natural f a)

/-- `Ω_{𝔸¹/ℚ} ≅ O`: the sheafification of `presheafIso`. -/
def relDiffIso : Scheme.relativeDifferentials proj ≅ unitM X1 :=
  (PresheafOfModules.sheafification (𝟙 X1.ringCatSheaf.obj)).mapIso presheafIso.symm ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X1.ringCatSheaf.obj)).counit).app
      (unitM X1)

/-- The `ℤ`-powers `Ω^a` of the canonical bundle of the curve `𝔸¹_ℚ → Spec ℚ` (FGV §4.1): every
`Ω^a = O`, with `Ω^1 = O ≅ Ω_{𝔸¹/ℚ}` by `relDiffIso`, i.e. `dt` trivialises `Ω`. -/
def canonA1 : Scheme.CanonicalPowers proj :=
  { trivialLines X1 ℤ with one := relDiffIso.symm }

/-- The `𝔾_m`-torsor `ω_X` of the curve `𝔸¹_ℚ` in Tannakian form: its character line bundles
`L^a = Ω^a_{𝔸¹/ℚ}` (GLC III §8.8.14 applies this to `ρ_P(ω_X)`). -/
def lineA1 : X1.CharacterLineBundles ℤ := canonA1.toCharacterLineBundles

/-- The theta characteristic `Ω^{1/2} = O` of `𝔸¹_ℚ`: `O ⊗ O ≅ O ≅ Ω_{𝔸¹/ℚ}`. -/
def thetaA1 : Scheme.ThetaCharacteristic proj := ⟨unitM X1, tensorUnitIso X1 ≪≫ relDiffIso.symm,
  Scheme.Modules.isInvertible_unit _⟩

/-- The `ℤ`-powers `(ω^{1/2})^a` of the theta characteristic `O` of `𝔸¹_ℚ` (GLC III §8.8.14),
with `L^1 = θ.root`. -/
def halfA1 : thetaA1.Powers := { trivialLines X1 ℤ with one := Iso.refl _ }

theorem isIso_sheafification_of_basis {X : Scheme.{u}}
    {P Q : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat)} (φ : P ⟶ Q)
    (B : X.Opens → Prop) (hB : ∀ (U : X.Opens) (x : X), x ∈ U → ∃ V, B V ∧ x ∈ V ∧ V ≤ U)
    (hφ : ∀ V, B V → Function.Bijective (φ.app (Opposite.op V))) :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map φ) := by
  let J := Opens.grothendieckTopology X
  have hW : J.W ((PresheafOfModules.toPresheaf _).map φ) := by
    have : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map φ) := by
      constructor
      intro U x y h
      rw [Opens.mem_grothendieckTopology]
      intro z hz
      obtain ⟨V, hV, hzV, hVU⟩ := hB _ z hz
      refine ⟨V, homOfLE hVU, ?_, hzV⟩
      apply (hφ V hV).1
      have h1 := PresheafOfModules.naturality_apply φ (homOfLE hVU).op x
      have h2 := PresheafOfModules.naturality_apply φ (homOfLE hVU).op y
      erw [h1, h2]
      exact congrArg _ h
    have : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map φ) := by
      constructor
      intro U s
      rw [Opens.mem_grothendieckTopology]
      intro z hz
      obtain ⟨V, hV, hzV, hVU⟩ := hB _ z hz
      refine ⟨V, homOfLE hVU, ?_, hzV⟩
      obtain ⟨t, ht⟩ := (hφ V hV).2 (Q.map (homOfLE hVU).op s)
      exact ⟨t, ht⟩
    exact GrothendieckTopology.W_of_isLocallyBijective _ _
  have h := PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
    (𝟙 X.ringCatSheaf.obj)
  have h3 := congrArg (fun (W : MorphismProperty _) ↦ W φ) h
  have h4 : (MorphismProperty.isomorphisms _).inverseImage
      (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)) φ := by
    exact h3.mp hW
  exact h4

theorem isIso_of_basis {X : Scheme.{u}} {F G : X.Modules} (φ : F ⟶ G)
    (B : X.Opens → Prop) (hB : ∀ (U : X.Opens) (x : X), x ∈ U → ∃ V, B V ∧ x ∈ V ∧ V ≤ U)
    (hφ : ∀ V, B V → Function.Bijective (φ.val.app (Opposite.op V))) : IsIso φ := by
  have hS := isIso_sheafification_of_basis φ.val B hB hφ
  have h := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit.naturality φ
  have hc : IsIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit :=
    inferInstance
  let c := asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit
  have h' : IsIso ((c.app F).hom ≫ φ) := by
    have : IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map φ.val ≫
        (c.app G).hom) := IsIso.comp_isIso' hS (Iso.isIso_hom _)
    exact h ▸ this
  exact IsIso.of_isIso_comp_left (c.app F).hom φ

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R)

/-- `M → M~(U) ⊗ M~(U)`. -/
def secTensor (U : (Spec R).Opens) :
    M ⊗[R] M →ₗ[R] Γ(tilde M, U) ⊗[Γ(Spec R, U)] Γ(tilde M, U) :=
  TensorProduct.lift
    ((((TensorProduct.mk Γ(Spec R, U) Γ(tilde M, U) Γ(tilde M, U)).restrictScalars₁₂ R R).compl₁₂
      (tilde.toOpen M U).hom (tilde.toOpen M U).hom))

variable (c : M ⊗[R] M)

theorem secTensor_res {U V : (Spec R).Opens} (h : V ≤ U) (x : M ⊗[R] M) :
    (MonoidalCategory.tensorObj (C := PresheafOfModules.{u}
      ((Spec R).presheaf ⋙ forget₂ CommRingCat RingCat)) (tilde M).val (tilde M).val).map
        (homOfLE h).op (secTensor M U x) = secTensor M V x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact LinearMap.map_zero _
  | tmul m n =>
    simp only [secTensor, TensorProduct.lift.tmul]
    erw [PresheafOfModules.Monoidal.tensorObj_map_tmul]
  | add x y hx hy =>
    rw [map_add, map_add, ← hx, ← hy]; exact LinearMap.map_add _ _ _

/-- `ν : O → M~ ⊗ M~`, `a ↦ a c`. -/
def nu : (unitM (Spec R)).val ⟶ MonoidalCategory.tensorObj (C := PresheafOfModules.{u}
      ((Spec R).presheaf ⋙ forget₂ CommRingCat RingCat)) (tilde M).val (tilde M).val :=
  (PresheafOfModules.unitHomEquiv _).symm
    (PresheafOfModules.sectionsMk (fun U ↦ secTensor M U.unop c)
      (fun _ _ f ↦ secTensor_res M (leOfHom f.unop) c))

theorem nu_app (U : (Spec R).Opens) (a : Γ(Spec R, U)) :
    (nu M c).app (.op U) a = a • secTensor M U c := rfl

/-- `D(f)` as an open of `Spec R`. -/
def bo (f : R) : (Spec R).Opens := PrimeSpectrum.basicOpen f

instance isLocalization_basicOpen (f : R) : IsLocalization.Away f Γ(Spec R, bo f) :=
  StructureSheaf.IsLocalization.to_basicOpen R f

instance isLocalizedModule_toOpen (f : R) :
    IsLocalizedModule (Submonoid.powers f) (tilde.toOpen M (bo f)).hom :=
  inferInstanceAs (IsLocalizedModule.Away f (tilde.toOpen M (PrimeSpectrum.basicOpen f)).hom)

theorem bijective_nu_basicOpen (hc : Function.Bijective fun r : R ↦ r • c) (f : R) :
    Function.Bijective fun a : Γ(Spec R, bo f) ↦ a • secTensor M (bo f) c := by
  let V : (Spec R).Opens := bo f
  let A := Γ(Spec R, V)
  let L := Γ(tilde M, V)
  let t : M →ₗ[R] L := (tilde.toOpen M V).hom
  haveI : IsLocalizedModule (Submonoid.powers f) t := isLocalizedModule_toOpen M f
  let e : L ⊗[A] L ≃ₗ[A] L ⊗[R] L := IsLocalization.moduleTensorEquiv (Submonoid.powers f) A L L
  let g : M ⊗[R] M →ₗ[R] L ⊗[R] L := TensorProduct.map t t
  let φ : R →ₗ[R] M ⊗[R] M := LinearMap.toSpanSingleton R _ c
  let Φ : A →ₗ[R] L ⊗[R] L :=
    IsLocalizedModule.map (Submonoid.powers f) (Algebra.linearMap R A) g φ
  have hΦ : Function.Bijective Φ :=
    ⟨IsLocalizedModule.map_injective (Submonoid.powers f) (Algebra.linearMap R A) g φ hc.1,
      IsLocalizedModule.map_surjective (Submonoid.powers f) (Algebra.linearMap R A) g φ hc.2⟩
  have he : ∀ x, e (secTensor M V x) = g x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  let ψ : A →ₗ[R] L ⊗[R] L :=
    (e.toLinearMap.restrictScalars R) ∘ₗ
      (LinearMap.toSpanSingleton A _ (secTensor M V c)).restrictScalars R
  have hψ : ψ = Φ := by
    apply IsLocalizedModule.linearMap_ext (Submonoid.powers f) (Algebra.linearMap R A) g
    rw [IsLocalizedModule.map_comp]
    ext r
    simp [ψ, φ, he, algebraMap_smul]
  have : (fun a : A ↦ a • secTensor M V c) = e.symm ∘ ψ := by
    funext a
    simp [ψ]
  rw [this, hψ]
  exact e.symm.bijective.comp hΦ

theorem basis_spec (U : (Spec R).Opens) (x : Spec R) (hx : x ∈ U) :
    ∃ V, (∃ f, V = bo f) ∧ x ∈ V ∧ V ≤ U := by
  obtain ⟨_, ⟨f, rfl⟩, hxf, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx U.2
  exact ⟨bo f, ⟨f, rfl⟩, hxf, hfU⟩

/-- `M~ ⊗ M~ ≅ O` when `r ↦ r c` is an isomorphism `R ≅ M ⊗ M`. -/
def tildeSqIso (hc : Function.Bijective fun r : R ↦ r • c) :
    Scheme.Modules.tensorObj (tilde M) (tilde M) ≅ unitM (Spec R) :=
  haveI := isIso_sheafification_of_basis (nu M c) (fun V ↦ ∃ f, V = bo f) basis_spec
    (by rintro V ⟨f, rfl⟩; exact bijective_nu_basicOpen M c hc f)
  (asIso ((PresheafOfModules.sheafification (𝟙 (Spec R).ringCatSheaf.obj)).map (nu M c))).symm ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 (Spec R).ringCatSheaf.obj)).counit).app
      (unitM (Spec R))

/-- `O ⊗ F ≅ F`. -/
def leftUnitIso {Y : Scheme.{u}} (F : Y.Modules) : Scheme.Modules.tensorObj (unitM Y) F ≅ F :=
  (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).mapIso
      (MonoidalCategory.leftUnitor
        (C := _root_.PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ _ _)) F.val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).counit).app F

/-- `F ⊗ O ≅ F`. -/
def rightUnitIso {Y : Scheme.{u}} (F : Y.Modules) : Scheme.Modules.tensorObj F (unitM Y) ≅ F :=
  (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).mapIso
      (MonoidalCategory.rightUnitor
        (C := _root_.PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ _ _)) F.val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).counit).app F

/-- `O → M~`, `a ↦ a m`. -/
def rho (m : M) : unitM (Spec R) ⟶ tilde M where
  val := (PresheafOfModules.unitHomEquiv _).symm
    (PresheafOfModules.sectionsMk (fun U ↦ (tilde.toOpen M U.unop).hom m)
      (fun _ _ f ↦ by
        rw [← tilde.toOpen_res M _ _ f.unop]
        rfl))

/-- `m|_U`. -/
def tm (U : (Spec R).Opens) (m : M) : Γ(tilde M, U) := (tilde.toOpen M U).hom m

theorem bijective_rho (m : M) (f g h : R) (hg : g = f * h)
    (hinj : Function.Injective fun r : R ↦ r • m) (hm : ∀ x : M, ∃ r : R, f • x = r • m) :
    Function.Bijective fun a : Γ(Spec R, bo g) ↦ a • tm M (bo g) m := by
  let A := Γ(Spec R, bo g)
  let L := Γ(tilde M, bo g)
  let t : M →ₗ[R] L := (tilde.toOpen M (bo g)).hom
  have : IsLocalizedModule (Submonoid.powers g) t := isLocalizedModule_toOpen M g
  let φ : R →ₗ[R] M := LinearMap.toSpanSingleton R M m
  let Φ : A →ₗ[R] L := IsLocalizedModule.map (Submonoid.powers g) (Algebra.linearMap R A) t φ
  have hΦ : ∀ a : A, Φ a = a • t m := by
    intro a
    let ψ : A →ₗ[R] L := (LinearMap.toSpanSingleton A L (t m)).restrictScalars R
    change Φ a = ψ a
    congr 1
    apply IsLocalizedModule.linearMap_ext (Submonoid.powers g) (Algebra.linearMap R A) t
    rw [IsLocalizedModule.map_comp]
    ext
    simp [ψ, φ]
  have : (fun a : A ↦ a • tm M (bo g) m) = Φ := funext fun a ↦ (hΦ a).symm
  rw [this]
  refine ⟨IsLocalizedModule.map_injective (Submonoid.powers g) (Algebra.linearMap R A) t φ
    hinj, fun y ↦ ?_⟩
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective (Submonoid.powers g) t y
  obtain ⟨r, hr⟩ := hm x
  refine ⟨IsLocalizedModule.mk' (Algebra.linearMap R A) (h * r) (⟨g, 1, pow_one g⟩ * s), ?_⟩
  rw [IsLocalizedModule.map_mk']
  have : φ (h * r) = (⟨g, 1, pow_one g⟩ : Submonoid.powers g) • x := by
    simp only [φ, LinearMap.toSpanSingleton_apply, Submonoid.mk_smul, hg, mul_smul, hr]
    rw [← hr, smul_comm]
  simp only [Function.uncurry_apply_pair]
  rw [this, IsLocalizedModule.mk'_cancel_left]

theorem bo_mul (f h : R) : bo (f * h) = bo f ⊓ bo h := PrimeSpectrum.basicOpen_mul f h

theorem isInvertible_tilde_of_cover (hcover : ∀ y : Spec R, ∃ (f : R) (m : M), y ∈ bo f ∧
      (Function.Injective fun r : R ↦ r • m) ∧ ∀ x : M, ∃ r : R, f • x = r • m) :
    Scheme.Modules.IsInvertible (tilde M) := by
  intro y
  obtain ⟨f, m, hy, hinj, hm⟩ := hcover y
  let ι := (bo f).ι
  have key : ∀ (h : R) (U' : (Spec R).Opens), U' = bo (f * h) →
      Function.Bijective fun a : Γ(Spec R, U') ↦ a • tm M U' m := by
    rintro h _ rfl
    exact bijective_rho M m f _ h rfl hinj hm
  have : IsIso ((Scheme.Modules.restrictFunctor ι).map (rho M m)) := by
    refine isIso_of_basis _ (fun W ↦ ∃ h, ι ''ᵁ W = bo (f * h)) ?_ ?_
    · intro W x hx
      obtain ⟨V, ⟨h, rfl⟩, hxh, hhW⟩ := basis_spec (ι ''ᵁ W) (ι x) ⟨x, hx, rfl⟩
      have himg : ι ''ᵁ (ι ⁻¹ᵁ bo (f * h)) = bo (f * h) := by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, bo_mul]
        exact inf_eq_right.2 inf_le_left
      refine ⟨ι ⁻¹ᵁ bo (f * h), ⟨h, himg⟩, ?_, ?_⟩
      · show ι x ∈ bo (f * h)
        rw [bo_mul]
        exact ⟨x.2, hxh⟩
      · rw [← Scheme.Hom.preimage_image_eq ι W]
        exact ι.preimage_mono ((bo_mul f h ▸ inf_le_right).trans hhW)
    · rintro W ⟨h, hW⟩
      exact key h _ hW
  exact ⟨bo f, hy, ⟨(asIso ((Scheme.Modules.restrictFunctor ι).map (rho M m))).symm
    ≪≫ Scheme.Modules.restrictUnitIso ι⟩⟩

theorem tilde_rank (hcover : ∀ y : Spec R, ∃ (f : R) (m : M), y ∈ bo f ∧
      (Function.Injective fun r : R ↦ r • m) ∧ ∀ x : M, ∃ r : R, f • x = r • m) :
    Laumon.IsLocallyFreeWithRank (fun _ ↦ 1) (tilde M) := by
  intro y
  obtain ⟨U, hy, ⟨e⟩⟩ := isInvertible_tilde_of_cover M hcover y
  refine ⟨_, U.ι, inferInstance, ?_, ⟨e ≪≫ unitIsoFree _⟩⟩
  rw [Scheme.Opens.range_ι]
  exact hy

/-- The parity of `a`. -/
def pb (a : ℤ) : Bool := decide (Odd a)

theorem pb_add (a b : ℤ) : pb (a + b) = xor (pb a) (pb b) := by
  unfold pb
  by_cases ha : Odd a <;> by_cases hb : Odd b <;>
    simp [ha, hb, Int.odd_add, Int.not_odd_iff_even.mp, Int.not_even_iff_odd]

/-- The torsor on parities: `O` in even degree, `M~` in odd degree. -/
def lineB : Bool → (Spec R).Modules
  | false => unitM (Spec R)
  | true => tilde M

/-- The group law on parities. -/
def addB (hc : Function.Bijective fun r : R ↦ r • c) :
    ∀ p q : Bool, lineB M (xor p q) ≅ Scheme.Modules.tensorObj (lineB M p) (lineB M q)
  | false, false => (leftUnitIso _).symm
  | false, true => (leftUnitIso _).symm
  | true, false => (rightUnitIso _).symm
  | true, true => (tildeSqIso M c hc).symm

/-- The `𝔾_m`-torsor of a `2`-torsion line bundle `M~`: `L^a = M~^{⊗ a}`, i.e. `O` for even `a`
and `M~` for odd `a`. -/
def parityLines (hc : Function.Bijective fun r : R ↦ r • c)
    (hrank : Laumon.IsLocallyFreeWithRank (fun _ ↦ 1) (tilde M)) :
    (Spec R).CharacterLineBundles ℤ where
  line a := lineB M (pb a)
  line_rank a := by
    cases (pb a)
    · exact unitM_rank _
    · exact hrank
  zero := Iso.refl _
  add a b := eqToIso (congrArg (lineB M) (pb_add a b)) ≪≫ addB M c hc (pb a) (pb b)

instance : Zsqrtd.Nonsquare 10 := ⟨fun n h ↦ by
  have : n ≤ 4 := by nlinarith
  interval_cases n <;> omega⟩

/-- `ℤ[√10]`. -/
abbrev Z10 : Type := ℤ√((10 : ℕ) : ℤ)

/-- Its fraction field `ℚ(√10)`. -/
abbrev K10 : Type := FractionRing Z10

/-- `√10`. -/
def sq10 : Z10 := ⟨0, 1⟩

theorem sq10_mul_self : sq10 * sq10 = 10 := by decide

/-- The ideal `(2, √10)`, as a submodule of `ℚ(√10)`. -/
def I10 : Submodule Z10 K10 := Submodule.span Z10 {algebraMap Z10 K10 2, algebraMap Z10 K10 sq10}

local notation "ι" => algebraMap Z10 K10

theorem inj10 : Function.Injective ι := IsFractionRing.injective Z10 K10

theorem two_ne : (ι 2 : K10) ≠ 0 := by
  rw [← map_zero ι]; exact inj10.ne (by decide)

theorem mem_I10 {x : K10} : x ∈ I10 ↔ ∃ r t : Z10, ι (r * 2 + t * sq10) = x := by
  rw [I10, Submodule.mem_span_pair]
  simp [Algebra.smul_def, map_add, map_mul]

/-- `(2, √10)⁻¹ = (1, √10 / 2)`. -/
def J10 : Submodule Z10 K10 := Submodule.span Z10 {ι 1, ι sq10 * (ι 2)⁻¹}

theorem mem_J10 {x : K10} : x ∈ J10 ↔ ∃ u v : Z10, ι u + ι v * ι sq10 * (ι 2)⁻¹ = x := by
  rw [J10, Submodule.mem_span_pair]
  simp [Algebra.smul_def, map_add, map_mul, mul_assoc]

theorem I10_mul_self : I10 * I10 = Submodule.span Z10 {ι 2} := by
  apply le_antisymm
  · refine Submodule.mul_le.2 fun x hx y hy ↦ ?_
    obtain ⟨r, t, rfl⟩ := mem_I10.1 hx
    obtain ⟨r', t', rfl⟩ := mem_I10.1 hy
    refine Submodule.mem_span_singleton.2
      ⟨2 * r * r' + (r * t' + t * r') * sq10 + 5 * t * t', ?_⟩
    rw [Algebra.smul_def, ← map_mul, ← map_mul]
    congr 1
    linear_combination (-(t * t')) * sq10_mul_self
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    show ι 2 ∈ I10 * I10
    have h1 : ι 2 ∈ I10 := Submodule.subset_span (by simp)
    have h2 : ι sq10 ∈ I10 := Submodule.subset_span (by simp)
    have := Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.mul_mem_mul h2 h2)
      (Submodule.mul_mem_mul h1 h1)) (Submodule.mul_mem_mul h1 h1)
    convert this using 1
    rw [← map_mul, ← map_mul, ← map_sub, ← map_sub, sq10_mul_self]
    norm_num

theorem I10_mul_J10 : I10 * J10 = 1 := by
  rw [Submodule.one_eq_range]
  apply le_antisymm
  · refine Submodule.mul_le.2 fun x hx y hy ↦ ?_
    obtain ⟨r, t, rfl⟩ := mem_I10.1 hx
    obtain ⟨u, v, rfl⟩ := mem_J10.1 hy
    refine ⟨2 * r * u + t * u * sq10 + r * v * sq10 + 5 * t * v, ?_⟩
    have h2 := two_ne
    simp only [Algebra.linearMap_apply]
    field_simp
    simp only [← map_mul, ← map_add, ← map_ofNat ι]
    congr 1
    linear_combination (-(t * v)) * sq10_mul_self
  · rintro _ ⟨a, rfl⟩
    have h1 : ι 2 ∈ I10 := Submodule.subset_span (by simp)
    have h2 : ι sq10 ∈ I10 := Submodule.subset_span (by simp)
    have k1 : ι 1 ∈ J10 := Submodule.subset_span (by simp)
    have k2 : ι sq10 * (ι 2)⁻¹ ∈ J10 := Submodule.subset_span (by simp)
    have := Submodule.smul_mem _ a (Submodule.sub_mem _ (Submodule.mul_mem_mul h2 k2)
      (Submodule.smul_mem _ (2 : Z10) (Submodule.mul_mem_mul h1 k1)))
    convert this using 1
    have h2 := two_ne
    simp only [Algebra.linearMap_apply, Algebra.smul_def]
    field_simp
    rw [← map_pow, ← map_pow, ← map_mul (ι) (2 ^ 3), ← map_sub, ← map_mul]
    congr 1

/-- `(2, √10)` as an invertible submodule of `ℚ(√10)`. -/
def IU : (Submodule Z10 K10)ˣ :=
  ⟨I10, J10, I10_mul_J10, by rw [mul_comm]; exact I10_mul_J10⟩

/-- `R = ℤ[√10]` as a ring object. -/
abbrev R10 : CommRingCat.{0} := CommRingCat.of Z10

/-- The module `(2, √10)`. -/
abbrev M10 : ModuleCat.{0} R10 := ModuleCat.of R10 I10

theorem two_mem : ι 2 ∈ ((IU * IU : (Submodule Z10 K10)ˣ) : Submodule Z10 K10) := by
  rw [Units.val_mul]
  show ι 2 ∈ I10 * I10
  rw [I10_mul_self]
  exact Submodule.mem_span_singleton_self _

/-- The element of `I ⊗ I` corresponding to `2 ∈ I² = (2)`. -/
def c10 : M10 ⊗[R10] M10 := (Submodule.tensorEquivMul IU IU).symm ⟨ι 2, two_mem⟩

theorem c10_bijective : Function.Bijective fun r : R10 ↦ r • c10 := by
  let e := (Submodule.tensorEquivMul IU IU).symm
  have : (fun r : R10 ↦ r • c10) =
      e ∘ fun r : Z10 ↦ r • (⟨ι 2, two_mem⟩ : ((IU * IU : (Submodule Z10 K10)ˣ) :
        Submodule Z10 K10)) := by
    funext r
    change r • e _ = e _
    rw [← map_smul]
  rw [this]
  refine e.bijective.comp ⟨fun r r' h ↦ ?_, fun y ↦ ?_⟩
  · have h' := congrArg Subtype.val h
    simp only [Submodule.coe_smul, Algebra.smul_def, ← map_mul] at h'
    exact mul_right_cancel₀ (two_ne_zero) (inj10 h')
  · obtain ⟨y, hy⟩ := y
    have hy' : y ∈ I10 * I10 := by rwa [Units.val_mul] at hy
    rw [I10_mul_self] at hy'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy'
    exact ⟨a, rfl⟩

theorem smul_inj (a : Z10) (ha : a ≠ 0) (hm : ι a ∈ I10) :
    Function.Injective fun r : R10 ↦ r • (⟨ι a, hm⟩ : M10) := by
  intro r r' h
  have h' := congrArg Subtype.val h
  simp only [Submodule.coe_smul, Algebra.smul_def, ← map_mul] at h'
  exact mul_right_cancel₀ ha (inj10 h')

theorem cover10 (y : Spec R10) : ∃ (f : R10) (m : M10), y ∈ bo f ∧
    (Function.Injective fun r : R10 ↦ r • m) ∧ ∀ x : M10, ∃ r : R10, f • x = r • m := by
  have h1 : ι 2 ∈ I10 := Submodule.subset_span (by simp)
  have h2 : ι sq10 ∈ I10 := Submodule.subset_span (by simp)
  by_cases hy : (2 : Z10) ∈ y.asIdeal
  · refine ⟨(5 : Z10), ⟨ι sq10, h2⟩, ?_, smul_inj _ (by decide) h2, fun x ↦ ?_⟩
    · show (5 : Z10) ∉ y.asIdeal
      intro h5
      apply y.2.ne_top
      rw [Ideal.eq_top_iff_one]
      have : (1 : Z10) = 5 - 2 * 2 := by decide
      rw [this]
      exact y.asIdeal.sub_mem h5 (y.asIdeal.mul_mem_left _ hy)
    · obtain ⟨x, hx⟩ := x
      obtain ⟨r, t, rfl⟩ := mem_I10.1 hx
      refine ⟨r * sq10 + 5 * t, Subtype.ext ?_⟩
      simp only [Submodule.coe_smul, Algebra.smul_def, ← map_mul]
      congr 1
      linear_combination (-r) * sq10_mul_self
  · refine ⟨(2 : Z10), ⟨ι 2, h1⟩, hy, smul_inj _ (by decide) h1, fun x ↦ ?_⟩
    obtain ⟨x, hx⟩ := x
    obtain ⟨r, t, rfl⟩ := mem_I10.1 hx
    refine ⟨2 * r + t * sq10, Subtype.ext ?_⟩
    simp only [Submodule.coe_smul, Algebra.smul_def, ← map_mul]
    congr 1
    ring

/-- The `𝔾_m`-torsor of the `2`-torsion line bundle `L = (2, √10)~` on `Spec ℤ[√10]` in
Tannakian form (GLC III §8.8.14's `Scheme.CharacterLineBundles ℤ`): `L^a = O` for even `a`,
`L^a = L` for odd `a`; `L ⊗ L ≅ O` because `(2, √10)² = (2)`. `(2, √10)` is the non-principal
ideal class of `ℤ[√10]` (class number 2; no element has norm `±2`), so `L ≇ O`. -/
def lines10 : (Spec R10).CharacterLineBundles ℤ :=
  parityLines M10 c10 c10_bijective (tilde_rank M10 cover10)

/-- `ℤ[√10][t]`, as polynomials in one variable indexed by `Unit`. -/
abbrev A10 : Type := MvPolynomial Unit Z10

/-- `ℤ[√10][t]` as a ring object. -/
abbrev RA : CommRingCat.{0} := CommRingCat.of A10

/-- `𝔸¹_{ℤ[√10]} = Spec ℤ[√10][t]`. -/
abbrev XA : Scheme.{0} := Spec RA

/-- The structure map `𝔸¹_{ℤ[√10]} → Spec ℤ[√10]`. -/
def projA : XA ⟶ Spec R10 := Spec.map (CommRingCat.ofHom (algebraMap Z10 A10))

/-- The sections of `𝔸¹_{ℤ[√10]}` over `U`. -/
abbrev SecA (U : XA.Opens) : Type := (Spec.structureSheaf A10).obj.obj (.op U)

instance (U : XA.Opens) : Algebra A10 (SecA U) := StructureSheaf.openAlgebra A10 (.op U)

/-- The `ℤ[√10]`-structure of `O(U)` factors through `ℤ[√10][t]`. -/
theorem constA_app (U : XA.Opensᵒᵖ) :
    (projA.constToPresheaf.app U).hom =
      (algebraMap A10 (SecA U.unop)).comp (algebraMap Z10 A10) := by
  have h : projA.constToPresheaf.app U = CommRingCat.ofHom (algebraMap Z10 A10) ≫
      (Scheme.ΓSpecIso RA).inv ≫ XA.presheaf.map (homOfLE le_top).op := by
    simp only [Scheme.Hom.constToPresheaf, projA]
    rw [Scheme.ΓSpecIso_inv_naturality_assoc]
  rw [h]
  erw [← Scheme.toOpen_eq]
  rfl

/-- For `B` formally étale over `ℤ[√10][t]`, `b ↦ b • dt` is a bijection `B ≃ Ω[B⁄ℤ[√10]]`. -/
theorem bijective_smul_dtA (B : Type) [CommRing B] [Algebra A10 B] [Algebra.FormallyEtale A10 B]
    (j : Z10 →+* B) (hj : j = (algebraMap A10 B).comp (algebraMap Z10 A10)) :
    letI := j.toAlgebra
    Function.Bijective fun b : B ↦
      b • KaehlerDifferential.D Z10 B (algebraMap A10 B (MvPolynomial.X ())) := by
  let := j.toAlgebra
  have : IsScalarTower Z10 A10 B := IsScalarTower.of_algebraMap_eq' hj
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale Z10 A10 B
  let bas := ((KaehlerDifferential.mvPolynomialBasis Z10 Unit).baseChange B).map e
  have hb : bas () = KaehlerDifferential.D Z10 B (algebraMap A10 B (MvPolynomial.X ())) := by
    simp [bas, e, KaehlerDifferential.mvPolynomialBasis_apply]
  have : (fun b : B ↦ b • KaehlerDifferential.D Z10 B (algebraMap A10 B (MvPolynomial.X ()))) =
      bas.equivFun.symm ∘ (Equiv.funUnique Unit B).symm := by
    funext b
    simp [Module.Basis.equivFun_symm_apply, hb]
  rw [this]
  exact bas.equivFun.symm.bijective.comp (Equiv.funUnique Unit B).symm.bijective

/-- The sections of `𝔸¹_{ℤ[√10]}` over a basic open are formally étale over `ℤ[√10][t]`. -/
theorem formallyEtale_bo (g : A10) : Algebra.FormallyEtale A10 (SecA (bo (R := RA) g)) := by
  have : IsLocalization (Submonoid.powers g) (SecA (bo (R := RA) g)) :=
    StructureSheaf.IsLocalization.to_basicOpen A10 g
  exact Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)

/-- The presheaf `U ↦ Ω[O(U)⁄ℤ[√10]]` on `𝔸¹_{ℤ[√10]}`. -/
abbrev omegaPreA : PresheafOfModules (XA.presheaf ⋙ forget₂ _ _) :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials' projA.constToPresheaf

/-- The ring `O(U)` of the presheaf of modules. -/
abbrev RUA (U : XA.Opensᵒᵖ) : Type := (XA.presheaf ⋙ forget₂ CommRingCat RingCat).obj U

/-- `a ↦ a dt` on `𝔸¹_{ℤ[√10]}`. -/
def dtMapA (U : XA.Opensᵒᵖ) : RUA U →ₗ[RUA U] omegaPreA.obj U :=
  LinearMap.toSpanSingleton (RUA U) (omegaPreA.obj U)
    (CommRingCat.KaehlerDifferential.d (algebraMap A10 (SecA U.unop) (MvPolynomial.X ())))

theorem dtMapA_apply (U : XA.Opensᵒᵖ) (a : RUA U) :
    dtMapA U a = a • (show omegaPreA.obj U from CommRingCat.KaehlerDifferential.d
      (algebraMap A10 (SecA U.unop) (MvPolynomial.X ()))) :=
  LinearMap.toSpanSingleton_apply _ _ _ _

/-- `dt` is natural: `(a|_V) dt = (a dt)|_V`. -/
theorem dtMapA_natural {U V : XA.Opensᵒᵖ} (f : U ⟶ V) (a : RUA U) :
    dtMapA V ((XA.presheaf ⋙ forget₂ CommRingCat RingCat).map f a) =
      omegaPreA.map f (dtMapA U a) := by
  rw [dtMapA_apply, dtMapA_apply, PresheafOfModules.map_smul (M := omegaPreA)]
  congr 1
  erw [PresheafOfModules.DifferentialsConstruction.relativeDifferentials'_map_d]
  rfl

theorem dtMapA_bijective_bo (g : A10) :
    Function.Bijective (dtMapA (.op (bo (R := RA) g))) := by
  haveI := formallyEtale_bo g
  exact bijective_smul_dtA (SecA (bo (R := RA) g)) _ (constA_app _)

/-- `O → Ω'` on `𝔸¹_{ℤ[√10]}`: `a ↦ a dt`. -/
def dtHomA : (unitM XA).val ⟶ omegaPreA where
  app U := ModuleCat.ofHom (R := RUA U) (X := RUA U) (Y := omegaPreA.obj U) (dtMapA U)
  naturality f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
    exact dtMapA_natural f a

theorem dtHomA_app (U : XA.Opensᵒᵖ) : ⇑(dtHomA.app U) = ⇑(dtMapA U) := rfl

/-- `Ω_{𝔸¹/ℤ[√10]} ≅ O`: `dt` trivialises `Ω`, checked on basic opens. -/
def relDiffIsoA : Scheme.relativeDifferentials projA ≅ unitM XA :=
  haveI := isIso_sheafification_of_basis dtHomA (fun V ↦ ∃ f, V = bo f) basis_spec
    (by rintro V ⟨g, rfl⟩; exact dtHomA_app _ ▸ dtMapA_bijective_bo g)
  (asIso ((PresheafOfModules.sheafification (𝟙 XA.ringCatSheaf.obj)).map dtHomA)).symm ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 XA.ringCatSheaf.obj)).counit).app
      (unitM XA)

/-- Its fraction field `ℚ(√10)(t)`. -/
abbrev KA : Type := FractionRing A10

local notation "κ" => algebraMap A10 KA

/-- `√10 ∈ ℤ[√10][t]`. -/
def sA : A10 := MvPolynomial.C sq10

theorem sA_mul_self : sA * sA = 10 := by
  rw [sA, ← map_mul, sq10_mul_self]; rfl

theorem C_ne (z : Z10) (hz : z ≠ 0) : (MvPolynomial.C z : A10) ≠ 0 :=
  fun h ↦ hz (MvPolynomial.C_injective Unit Z10 (h.trans (map_zero _).symm))

theorem two_ne_zeroA : (2 : A10) ≠ 0 := C_ne 2 (by decide)

theorem sA_ne_zero : sA ≠ 0 := C_ne sq10 (by decide)

theorem five_ne_zeroA : (5 : A10) ≠ 0 := C_ne 5 (by decide)

theorem injA : Function.Injective κ := IsFractionRing.injective A10 KA

theorem two_neA : (κ 2 : KA) ≠ 0 := by
  rw [← map_zero κ]; exact injA.ne two_ne_zeroA

/-- The ideal `(2, √10)` of `ℤ[√10][t]`, as a submodule of `ℚ(√10)(t)`. -/
def IA : Submodule A10 KA := Submodule.span A10 {κ 2, κ sA}

theorem mem_IA {x : KA} : x ∈ IA ↔ ∃ r t : A10, κ (r * 2 + t * sA) = x := by
  rw [IA, Submodule.mem_span_pair]
  simp [Algebra.smul_def, map_add, map_mul]

/-- `(2, √10)⁻¹ = (1, √10 / 2)`. -/
def JA : Submodule A10 KA := Submodule.span A10 {κ 1, κ sA * (κ 2)⁻¹}

theorem mem_JA {x : KA} : x ∈ JA ↔ ∃ u v : A10, κ u + κ v * κ sA * (κ 2)⁻¹ = x := by
  rw [JA, Submodule.mem_span_pair]
  simp [Algebra.smul_def, mul_assoc]

theorem IA_mul_self : IA * IA = Submodule.span A10 {κ 2} := by
  apply le_antisymm
  · refine Submodule.mul_le.2 fun x hx y hy ↦ ?_
    obtain ⟨r, t, rfl⟩ := mem_IA.1 hx
    obtain ⟨r', t', rfl⟩ := mem_IA.1 hy
    refine Submodule.mem_span_singleton.2
      ⟨2 * r * r' + (r * t' + t * r') * sA + 5 * t * t', ?_⟩
    rw [Algebra.smul_def, ← map_mul, ← map_mul]
    congr 1
    linear_combination (-(t * t')) * sA_mul_self
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    show κ 2 ∈ IA * IA
    have h1 : κ 2 ∈ IA := Submodule.subset_span (by simp)
    have h2 : κ sA ∈ IA := Submodule.subset_span (by simp)
    have := Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.mul_mem_mul h2 h2)
      (Submodule.mul_mem_mul h1 h1)) (Submodule.mul_mem_mul h1 h1)
    convert this using 1
    rw [← map_mul, ← map_mul, ← map_sub, ← map_sub, sA_mul_self]
    norm_num

theorem IA_mul_JA : IA * JA = 1 := by
  rw [Submodule.one_eq_range]
  apply le_antisymm
  · refine Submodule.mul_le.2 fun x hx y hy ↦ ?_
    obtain ⟨r, t, rfl⟩ := mem_IA.1 hx
    obtain ⟨u, v, rfl⟩ := mem_JA.1 hy
    refine ⟨2 * r * u + t * u * sA + r * v * sA + 5 * t * v, ?_⟩
    have h2 := two_neA
    simp only [Algebra.linearMap_apply]
    field_simp
    simp only [← map_mul, ← map_add]
    congr 1
    linear_combination (-(t * v)) * sA_mul_self
  · rintro _ ⟨a, rfl⟩
    have h1 : κ 2 ∈ IA := Submodule.subset_span (by simp)
    have h2 : κ sA ∈ IA := Submodule.subset_span (by simp)
    have k1 : κ 1 ∈ JA := Submodule.subset_span (by simp)
    have k2 : κ sA * (κ 2)⁻¹ ∈ JA := Submodule.subset_span (by simp)
    have := Submodule.smul_mem _ a (Submodule.sub_mem _ (Submodule.mul_mem_mul h2 k2)
      (Submodule.smul_mem _ (2 : A10) (Submodule.mul_mem_mul h1 k1)))
    convert this using 1
    have h2 := two_neA
    simp only [Algebra.linearMap_apply, Algebra.smul_def]
    field_simp
    rw [← map_pow, ← map_pow, ← map_mul (κ) (2 ^ 3), ← map_sub, ← map_mul, ← map_mul]
    congr 1
    rw [sq, sA_mul_self]
    ring

/-- `(2, √10)` as an invertible submodule of `ℚ(√10)(t)`. -/
def IUA : (Submodule A10 KA)ˣ :=
  ⟨IA, JA, IA_mul_JA, by rw [mul_comm]; exact IA_mul_JA⟩

/-- The module `(2, √10) ⊂ ℤ[√10][t]`. -/
abbrev MA : ModuleCat.{0} RA := ModuleCat.of RA IA

theorem two_memA : κ 2 ∈ ((IUA * IUA : (Submodule A10 KA)ˣ) : Submodule A10 KA) := by
  rw [Units.val_mul]
  show κ 2 ∈ IA * IA
  rw [IA_mul_self]
  exact Submodule.mem_span_singleton_self _

/-- The element of `I ⊗ I` corresponding to `2 ∈ I² = (2)`. -/
def cA : MA ⊗[RA] MA := (Submodule.tensorEquivMul IUA IUA).symm ⟨κ 2, two_memA⟩

theorem cA_bijective : Function.Bijective fun r : RA ↦ r • cA := by
  let e := (Submodule.tensorEquivMul IUA IUA).symm
  have : (fun r : RA ↦ r • cA) =
      e ∘ fun r : A10 ↦ r • (⟨κ 2, two_memA⟩ : ((IUA * IUA : (Submodule A10 KA)ˣ) :
        Submodule A10 KA)) := by
    funext r
    change r • e _ = e _
    rw [← map_smul]
  rw [this]
  refine e.bijective.comp ⟨fun r r' h ↦ ?_, fun y ↦ ?_⟩
  · have h' := congrArg Subtype.val h
    simp only [Submodule.coe_smul, Algebra.smul_def, ← map_mul] at h'
    exact mul_right_cancel₀ two_ne_zeroA (injA h')
  · obtain ⟨y, hy⟩ := y
    have hy' : y ∈ IA * IA := by rwa [Units.val_mul] at hy
    rw [IA_mul_self] at hy'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy'
    exact ⟨a, rfl⟩

theorem smul_injA (a : A10) (ha : a ≠ 0) (hm : κ a ∈ IA) :
    Function.Injective fun r : RA ↦ r • (⟨κ a, hm⟩ : MA) := by
  intro r r' h
  have h' := congrArg Subtype.val h
  simp only [Submodule.coe_smul, Algebra.smul_def, ← map_mul] at h'
  exact mul_right_cancel₀ ha (injA h')

theorem coverA (y : Spec RA) : ∃ (f : RA) (m : MA), y ∈ bo f ∧
    (Function.Injective fun r : RA ↦ r • m) ∧ ∀ x : MA, ∃ r : RA, f • x = r • m := by
  have h1 : κ 2 ∈ IA := Submodule.subset_span (by simp)
  have h2 : κ sA ∈ IA := Submodule.subset_span (by simp)
  by_cases hy : (2 : A10) ∈ y.asIdeal
  · refine ⟨(5 : A10), ⟨κ sA, h2⟩, ?_, smul_injA _ sA_ne_zero h2, fun x ↦ ?_⟩
    · show (5 : A10) ∉ y.asIdeal
      intro h5
      apply y.2.ne_top
      rw [Ideal.eq_top_iff_one]
      have : (1 : A10) = 5 - 2 * 2 := by norm_num
      rw [this]
      exact y.asIdeal.sub_mem h5 (y.asIdeal.mul_mem_left _ hy)
    · obtain ⟨x, hx⟩ := x
      obtain ⟨r, t, rfl⟩ := mem_IA.1 hx
      refine ⟨r * sA + 5 * t, Subtype.ext ?_⟩
      simp only [Submodule.coe_smul, Algebra.smul_def, ← map_mul]
      congr 1
      linear_combination (-r) * sA_mul_self
  · refine ⟨(2 : A10), ⟨κ 2, h1⟩, hy, smul_injA _ two_ne_zeroA h1, fun x ↦ ?_⟩
    obtain ⟨x, hx⟩ := x
    obtain ⟨r, t, rfl⟩ := mem_IA.1 hx
    refine ⟨2 * r + t * sA, Subtype.ext ?_⟩
    simp only [Submodule.coe_smul, Algebra.smul_def, ← map_mul]
    congr 1
    ring

/-- The theta characteristic `θ = (2, √10)~` of the curve `𝔸¹_{ℤ[√10]} → Spec ℤ[√10]`:
`θ ⊗ θ ≅ O` because `(2, √10)² = (2)`, and `O ≅ Ω_{𝔸¹/ℤ[√10]}` by `dt`. `θ` is the pullback of the
non-principal ideal class of `ℤ[√10]` (class number 2), so `θ ≇ O`: a non-trivial square root. -/
def thetaA : Scheme.ThetaCharacteristic projA :=
  ⟨tilde MA, tildeSqIso MA cA cA_bijective ≪≫ relDiffIsoA.symm,
    isInvertible_tilde_of_cover MA coverA⟩

/-- The `ℤ`-powers `(ω^{1/2})^a` of the theta characteristic `θ = (2, √10)~` of `𝔸¹_{ℤ[√10]}`
(GLC III §8.8.14, the `𝔾_m`-torsor of `ω_X^{1/2}` in Tannakian form): `L^a = θ^{⊗ a}`, i.e.
`O` for even `a` and `θ` for odd `a`, with `L^1 = θ.root`. -/
def powersA : thetaA.Powers :=
  { parityLines MA cA cA_bijective (tilde_rank MA coverA) with
    one := eqToIso (congrArg (lineB MA) (by decide : pb 1 = true)) }

end RT.Witnesses.RepresentationTheory.GeometricLanglands.DrinfeldCompactification
