import Canon.AlgebraicGeometry.Curve.Pfaffian.LagrangianTriple
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Opposite MonoidalCategory

namespace RT.Witnesses.AlgebraicGeometry.Curve.Pfaffian.LagrangianTriple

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

/-- The structure sheaf `O` of `𝔸¹_ℚ` as a module over itself. -/
abbrev unitM : X1.Modules := SheafOfModules.unit X1.ringCatSheaf

/-- `O ≅ O^1`, the free module on one generator. -/
def unitIsoFree : unitM ≅ SheafOfModules.free (ULift.{0} (Fin 1)) where
  hom := (coproductUniqueIso fun _ : ULift.{0} (Fin 1) ↦ SheafOfModules.unit X1.ringCatSheaf).inv
  inv := (coproductUniqueIso fun _ : ULift.{0} (Fin 1) ↦ SheafOfModules.unit X1.ringCatSheaf).hom
  hom_inv_id := (coproductUniqueIso _).inv_hom_id
  inv_hom_id := (coproductUniqueIso _).hom_inv_id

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
def presheafIso : unitM.val ≅ omegaPre :=
  PresheafOfModules.isoMk
    (fun U ↦ (LinearEquiv.ofBijective (dtMap U) (dtMap_bijective U)).toModuleIso)
    (fun U V f ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
      exact dtMap_natural f a)

/-- `Ω_{𝔸¹/ℚ} ≅ O`: the sheafification of `presheafIso`. -/
def relDiffIso : Scheme.relativeDifferentials proj ≅ unitM :=
  (PresheafOfModules.sheafification (𝟙 X1.ringCatSheaf.obj)).mapIso presheafIso.symm ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X1.ringCatSheaf.obj)).counit).app
      unitM

/-- The sections `Ω_{𝔸¹/ℚ}(U)` of the sheaf of relative differentials. -/
abbrev OmU (U : X1.Opensᵒᵖ) : Type := (Scheme.relativeDifferentials proj).toCommPresheaf.obj U

/-- The canonical form `ι : O(U) → Ω(U)`, `a ↦ a dt`, on the sheaf `Ω_{𝔸¹/ℚ}`. -/
def iota (U : X1.Opensᵒᵖ) : RU U →ₗ[RU U] OmU U :=
  (relDiffIso.inv.val.app U).hom

/-- `ι` is a linear isomorphism on every open. -/
def iotaEquiv (U : X1.Opensᵒᵖ) : RU U ≃ₗ[RU U] OmU U :=
  ((PresheafOfModules.evaluation _ U).mapIso
    ((SheafOfModules.forget _).mapIso relDiffIso.symm)).toLinearEquiv

theorem iotaEquiv_apply (U : X1.Opensᵒᵖ) (a : RU U) : iotaEquiv U a = iota U a := rfl

/-- The bilinear form `(a, b) ↦ 2ab dt` on `O(U)`. -/
def pairingBil (U : X1.Opensᵒᵖ) : RU U →ₗ[RU U] RU U →ₗ[RU U] OmU U :=
  (2 : RU U) • (LinearMap.mul (RU U) (RU U)).compr₂ (iota U)

theorem pairingBil_apply (U : X1.Opensᵒᵖ) (a b : RU U) :
    pairingBil U a b = iota U (2 * (a * b)) := by
  simp only [pairingBil, LinearMap.smul_apply, LinearMap.compr₂_apply, LinearMap.mul_apply']
  rw [← smul_eq_mul (2 : RU U), map_smul]

/-- `ι` is natural: `ι(a|_V) = ι(a)|_V`. -/
theorem iota_natural {U V : X1.Opensᵒᵖ} (i : U ⟶ V) (a : RU U) :
    iota V ((X1.presheaf ⋙ forget₂ CommRingCat RingCat).map i a) =
      (Scheme.relativeDifferentials proj).toCommPresheaf.map i (iota U a) :=
  PresheafOfModules.naturality_apply relDiffIso.inv.val i a

/-- The pairing `O ⊗ O → Ω`, `a ⊗ b ↦ 2ab dt`. -/
def pairingO : unitM.toCommPresheaf ⊗ unitM.toCommPresheaf ⟶
    (Scheme.relativeDifferentials proj).toCommPresheaf where
  app U := ModuleCat.ofHom (Y := OmU U) (TensorProduct.lift (pairingBil U))
  naturality {U V} i := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun (a b : RU U) => ?_)
    change pairingBil V ((X1.presheaf ⋙ forget₂ CommRingCat RingCat).map i a)
        ((X1.presheaf ⋙ forget₂ CommRingCat RingCat).map i b) =
      (Scheme.relativeDifferentials proj).toCommPresheaf.map i (pairingBil U a b)
    rw [pairingBil_apply, pairingBil_apply, ← iota_natural]
    congr 1

/-- The quadratic form `q(a) = a² dt` on `O(U)`. -/
def quadO (U : X1.Opens) : QuadraticMap (X1.presheaf.obj (op U)) (unitM.toCommPresheaf.obj (op U))
    ((Scheme.relativeDifferentials proj).toCommPresheaf.obj (op U)) :=
  LinearMap.BilinMap.toQuadraticMap ((LinearMap.mul (RU (op U)) (RU (op U))).compr₂ (iota (op U)))

theorem quadO_apply (U : X1.Opens) (a : RU (op U)) : quadO U a = iota (op U) (a * a) := rfl

theorem sectionPairing_pairingO (U : X1.Opens) (a b : RU (op U)) :
    Scheme.Modules.sectionPairing pairingO U a b = iota (op U) (2 * (a * b)) :=
  pairingBil_apply (op U) a b

/-- `2` is a unit in `O(U)`: the sections are `ℚ`-algebras. -/
theorem isUnit_two (U : X1.Opensᵒᵖ) : IsUnit (2 : RU U) := by
  have h := (isUnit_iff_ne_zero.2 (two_ne_zero : (2 : ℚ) ≠ 0)).map
    (proj.constToPresheaf.app U).hom
  rwa [map_ofNat] at h

/-- The rank-one `ω`-orthogonal bundle `(O, q(a) = a² dt)` on the affine line `𝔸¹_ℚ` over `ℚ`,
with polar pairing `(a, b) ↦ 2ab dt`: the trivial theta characteristic `O`, `O ⊗ O ≅ Ω_{𝔸¹/ℚ}`
(`Ω` trivialised by `dt`), as a quadratic `ω`-orthogonal bundle in the sense of BD 4.2.16.
See more: beilinson-drinfeld-hitchin, 4.2.16, unnumbered (p.148). -/
def quadraticOmegaOrthogonalA1 : Scheme.QuadraticOmegaOrthogonalBundle proj where
  bundle := unitM
  quasicoherent := (SheafOfModules.isQuasicoherent _).prop_of_iso unitIsoFree.symm
    (inferInstance : (SheafOfModules.free (ULift.{0} (Fin 1))).IsQuasicoherent)
  finite U _ := Module.Finite.self _
  projective U _ := (inferInstance : Module.Projective (RU (op U)) (RU (op U)))
  pairing := pairingO
  quad := quadO
  polar_eq U := fun (x y : RU (op U)) => by
    refine Eq.trans ?_ (sectionPairing_pairingO U x y).symm
    show iota (op U) ((x + y) * (x + y)) - iota (op U) (x * x) - iota (op U) (y * y) =
      iota (op U) (2 * (x * y))
    rw [← map_sub, ← map_sub]
    congr 1
    ring
  natural {U V} i := fun (x : RU (op U)) => by
    show iota (op V) ((X1.presheaf ⋙ forget₂ CommRingCat RingCat).map i.op x *
        (X1.presheaf ⋙ forget₂ CommRingCat RingCat).map i.op x) =
      (Scheme.relativeDifferentials proj).toCommPresheaf.map i.op (iota (op U) (x * x))
    rw [← map_mul, iota_natural]
  perfect U _ := by
    refine ⟨fun (x y : RU (op U)) => ?_, fun (x y : RU (op U)) hxy => ?_, fun φ => ?_⟩
    · refine (sectionPairing_pairingO U x y).trans ?_
      refine Eq.trans ?_ (sectionPairing_pairingO U y x).symm
      rw [mul_comm x y]
    · have h := LinearMap.congr_fun hxy (1 : RU (op U))
      have h' := ((sectionPairing_pairingO U x 1).symm.trans h).trans
        (sectionPairing_pairingO U y 1)
      clear h
      rename_i h
      have h : iota (op U) (2 * (x * 1)) = iota (op U) (2 * (y * 1)) := h'
      rw [mul_one, mul_one] at h
      exact (isUnit_two (op U)).mul_left_cancel ((iotaEquiv (op U)).injective h)
    · let c : RU (op U) := (iotaEquiv (op U)).symm (φ (1 : RU (op U)))
      refine ⟨(↑(isUnit_two (op U)).unit⁻¹ * c : RU (op U)),
        LinearMap.ext fun (b : RU (op U)) => ?_⟩
      refine (sectionPairing_pairingO U _ b).trans ?_
      have hb : φ b = b • φ (1 : RU (op U)) :=
        (congrArg φ (mul_one b).symm).trans (φ.map_smul b (1 : RU (op U)))
      have hc : φ (1 : RU (op U)) = iota (op U) c := (iotaEquiv (op U)).apply_symm_apply _ |>.symm
      rw [hb, hc, ← map_smul, smul_eq_mul]
      congr 1
      have h2 : (2 : RU (op U)) * ↑(isUnit_two (op U)).unit⁻¹ = 1 :=
        (isUnit_two (op U)).mul_val_inv
      linear_combination (b * c) * h2

/-- The instance is not degenerate: on `𝔸¹_ℚ` the quadratic form takes the non-zero value
`q(1) = dt` in `Ω(𝔸¹)`. -/
theorem quadraticOmegaOrthogonalA1_quad_one_ne_zero :
    quadraticOmegaOrthogonalA1.quad ⊤ (1 : RU (op ⊤)) ≠ 0 := by
  intro h
  have h' : iotaEquiv (op ⊤) (1 * 1) = iotaEquiv (op ⊤) 0 := by
    rw [map_zero]
    exact h
  rw [mul_one] at h'
  have : Nontrivial (RU (op ⊤)) :=
    (Scheme.ΓSpecIso (CommRingCat.of Pt)).commRingCatIsoToRingEquiv.symm.injective.nontrivial
  exact one_ne_zero ((iotaEquiv (op ⊤)).injective h')

end RT.Witnesses.AlgebraicGeometry.Curve.Pfaffian.LagrangianTriple
