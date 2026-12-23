import Canon.AlgebraicGeometry.Stack.BunG.Pfaffian
import Canon.AlgebraicGeometry.Stack.BunG.Pfaffian.Sanity
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.SingleObj
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

universe u

open CategoryTheory MonoidalCategory Polynomial

namespace RT.Witnesses.AlgebraicGeometry.Stack.BunG.Pfaffian

section Line

variable (k : Type) [CommRing k]

/-- The canonical module `ω_{𝔸¹} = Ω[k[X]⁄k]` of the affine line, in `ModuleCat k[X]`. -/
noncomputable abbrev omegaLine : ModuleCat.{0} k[X] := ModuleCat.of k[X] Ω[k[X]⁄k]

/-- `ω_{𝔸¹} ≅ O`, `P dX ↦ P`. -/
noncomputable def omegaLineIso : omegaLine k ≅ 𝟙_ (ModuleCat.{0} k[X]) :=
  (KaehlerDifferential.polynomialEquiv k).toModuleIso

/-- The square root `(O, O ⊗ O ≅ O ≅ ω)` of `ω_{𝔸¹}`. -/
noncomputable def thetaLine : SquareRoot (omegaLine k) :=
  ⟨𝟙_ _, λ_ _ ≪≫ (omegaLineIso k).symm⟩

/-- The sign `−1` of the square root `(O, ι)` of `ω_{𝔸¹_ℚ}`: `(−1) ⊗ (−1) = 1`, an element of
`μ₂ = Aut (O, ι)`. -/
noncomputable def squareRootHomNegOne : SquareRoot.Hom (thetaLine ℚ) (thetaLine ℚ) :=
  ⟨Sanity.smulIso _ (-1) (-1) (by norm_num), by
    rw [Sanity.smulIso_hom, Sanity.smul_id_tensor_smul_id, Linear.smul_comp, Category.id_comp]
    norm_num⟩

/-- The object `(O, 1, φ)` of `μ∞tors^θ` for `K = ω_{𝔸¹}`: `φ : O^{⊗ 2} ≅ O ≅ ω^{⊗ 1}`. -/
noncomputable def torsionRoot : TorsionSquareRoot (omegaLine k) :=
  ⟨𝟙_ _, 1, Nat.one_pos,
    whiskerRightIso (λ_ (𝟙_ (ModuleCat.{0} k[X]))) _ ≪≫ λ_ _ ≪≫ (omegaLineIso k).symm ≪≫
      (λ_ (omegaLine k)).symm⟩

/-- `(O, 1, φ)` over `ℚ`: an object of `μ∞tors^θ(𝔸¹_ℚ)` for `K = ω`. -/
noncomputable def torsionRootRat : TorsionSquareRoot (omegaLine ℚ) := torsionRoot ℚ

/-- Over `𝔽₅`, the constant unit `2` of order `4` is an automorphism of `(O, 1, φ)` in `μ∞tors^θ`,
compatible at every even level (`2⁴ = 1`). -/
noncomputable def torsionRootAutTwo :
    TorsionSquareRoot.Hom (torsionRoot (ZMod 5)) (torsionRoot (ZMod 5)) :=
  ⟨Sanity.smulIso _ (C 2) (C 3) (by rw [← C_mul, show (2 : ZMod 5) * 3 = 1 by decide, C_1]),
    ⟨2, by norm_num, fun N hx hy hN => by
    obtain ⟨j, rfl⟩ := hN
    have h4 : (C 2 : (ZMod 5)[X]) ^ (2 * (2 * j)) = 1 := by
      rw [← C_pow, ← mul_assoc, pow_mul, show (2 : ZMod 5) ^ (2 * 2) = 1 by decide, one_pow,
        C_1]
    rw [Sanity.smulIso_hom, Sanity.tensorPowMap_smul_id, h4, one_smul, Category.id_comp]⟩⟩

end Line

section Twist

/-- `H¹(E, μ₂) = (ℤ/2)²`: isomorphism classes of `μ₂`-torsors on a genus-one curve `E`, and
(labelled against `O_E`) its four theta characteristics. -/
abbrev TwoTorsion : Type := ZMod 2 × ZMod 2

/-- `Z = μ₂`, the centre of `SL₂`. -/
abbrev Mu2 : Type := Multiplicative (ZMod 2)

/-- `Z tors(E)`: classes `H¹(E, μ₂)`, each torsor with automorphism group `μ₂`. -/
abbrev ZTors : Type := Discrete TwoTorsion × SingleObj Mu2

/-- Translation `E ↦ E · a` on the classes. -/
def transl (a : TwoTorsion) : Discrete TwoTorsion ⥤ Discrete TwoTorsion :=
  Discrete.functor fun b => Discrete.mk (b + a)

/-- The twist `E ↦ E · α(L₂/L₁)`, with `α = id : μ₂ → Z` and `L₂/L₁ = L₂ − L₁`. -/
def twistFunctor (L₁ L₂ : TwoTorsion) : ZTors ⥤ ZTors :=
  (transl (L₂ - L₁)).prod (𝟭 _)

/-- The twist datum of `Z tors^θ(E)` for `G = SL₂` on a genus-one curve `E`. -/
def genusOneTwist : TorsorTwist ZTors TwoTorsion where
  tw := twistFunctor
  mul L₁ L₂ L₃ := NatIso.ofComponents
    (fun E => Iso.prod (eqToIso (by ext : 1; dsimp [twistFunctor, transl]; abel)) (Iso.refl E.2))
    (fun _ => Prod.ext (Subsingleton.elim _ _) (by simp [twistFunctor]))
  one L := NatIso.ofComponents
    (fun E => Iso.prod (eqToIso (by ext : 1; dsimp [twistFunctor, transl]; abel)) (Iso.refl E.2))
    (fun _ => Prod.ext (Subsingleton.elim _ _) (by simp [twistFunctor]))
  mul_assoc _ _ _ _ _ := Prod.ext (Subsingleton.elim _ _) rfl
  one_mul _ _ _ := Prod.ext (Subsingleton.elim _ _) rfl
  mul_one _ _ _ := Prod.ext (Subsingleton.elim _ _) rfl

/-- The object `E.L` of `Z tors^θ(E)`: `E` the `μ₂`-torsor of class `(1, 0)`, `L` the theta
characteristic of label `(0, 1)`. -/
def genusOneObj : genusOneTwist.Obj :=
  ⟨(Discrete.mk (1, 0), SingleObj.star _), (0, 1)⟩

end Twist

section Theta

open _root_.AlgebraicGeometry TopologicalSpace

/-- For a localization `k[X] → B`, the map `b ↦ b • dX` from `B` to `Ω[B⁄k]` is bijective. -/
theorem bijective_smul_d_of_isLocalization {k : Type u} [Field k] {B : CommRingCat.{u}}
    (φ : CommRingCat.of k ⟶ B) (ψ : CommRingCat.of k[X] ⟶ B)
    (fac : CommRingCat.ofHom (algebraMap k k[X]) ≫ ψ = φ) (g : k[X])
    (h : letI := ψ.hom.toAlgebra; IsLocalization.Away g B) :
    Function.Bijective (fun b : B => (b • CommRingCat.KaehlerDifferential.d (f := φ) (ψ X) :
      CommRingCat.KaehlerDifferential φ)) := by
  let := φ.hom.toAlgebra
  let := ψ.hom.toAlgebra
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom fac).symm
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) (Submonoid.powers g)
  let e₁ : B ≃ₗ[k[X]] TensorProduct k[X] B Ω[k[X]⁄k] :=
    (TensorProduct.rid k[X] B).symm ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl _ _) (KaehlerDifferential.polynomialEquiv k).symm
  let e₂ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] B
  have : (fun b : B => (b • CommRingCat.KaehlerDifferential.d (f := φ) (ψ X) :
      CommRingCat.KaehlerDifferential φ)) = e₂ ∘ e₁ := by
    ext b
    simp [e₁, e₂, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply]
    rfl
  rw [this]
  exact e₂.bijective.comp e₁.bijective

/-- A morphism of presheaves of abelian groups on `Spec R` that is bijective on every basic open
is locally injective. -/
theorem isLocallyInjective_of_bijective_basicOpen {R : CommRingCat.{u}}
    {F G : (Spec R).Opensᵒᵖ ⥤ AddCommGrpCat.{u}} (φ : F ⟶ G)
    (h : ∀ r : R, Function.Bijective (φ.app (Opposite.op (PrimeSpectrum.basicOpen r)))) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology (Spec R)) φ := by
  constructor
  intro U x y hxy pt hpt
  obtain ⟨_, ⟨r, rfl⟩, hr, hle⟩ :=
    Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hpt
  refine ⟨_, homOfLE hle, ?_, hr⟩
  apply (h r).1
  erw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxy]

/-- A morphism of presheaves of abelian groups on `Spec R` that is bijective on every basic open
is locally surjective. -/
theorem isLocallySurjective_of_bijective_basicOpen {R : CommRingCat.{u}}
    {F G : (Spec R).Opensᵒᵖ ⥤ AddCommGrpCat.{u}} (φ : F ⟶ G)
    (h : ∀ r : R, Function.Bijective (φ.app (Opposite.op (PrimeSpectrum.basicOpen r)))) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (Spec R)) φ := by
  constructor
  intro U s pt hpt
  obtain ⟨_, ⟨r, rfl⟩, hr, hle⟩ :=
    Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hpt
  exact ⟨_, homOfLE hle, (h r).2 _, hr⟩

/-- The restriction map `R ≅ O(Spec R) ⟶ O(U)`. -/
noncomputable abbrev toSec (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    R ⟶ (Spec R).presheaf.obj (Opposite.op U) :=
  (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE le_top).op

/-- `O(D(r))` is the localization of `R` away from `r`, for the algebra structure `toSec`. -/
theorem isLocalization_toSec (R : CommRingCat.{u}) (r : R) :
    letI := (toSec R (PrimeSpectrum.basicOpen r)).hom.toAlgebra
    IsLocalization.Away r ((Spec R).presheaf.obj (Opposite.op (PrimeSpectrum.basicOpen r))) := by
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen r
  have e : (inferInstance : Algebra R Γ(Spec R, D)) = (toSec R D).hom.toAlgebra :=
    Algebra.algebra_ext _ _ fun a => rfl
  exact e ▸ (inferInstance : IsLocalization.Away r Γ(Spec R, D))

variable (k : Type u) [Field k]

/-- The affine line `𝔸¹ = Spec k[X] ⟶ Spec k`. -/
noncomputable abbrev affineLine : Spec (CommRingCat.of k[X]) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k[X]))

/-- The ring of sections `O_{𝔸¹}(U)`. -/
noncomputable abbrev sec (U : (Spec (CommRingCat.of k[X])).Opens) : CommRingCat.{u} :=
  (Spec (CommRingCat.of k[X])).presheaf.obj (Opposite.op U)

/-- The coordinate `X` as a section of `O_{𝔸¹}` over `U`. -/
noncomputable def coord (U : (Spec (CommRingCat.of k[X])).Opens) :
    sec k U :=
  toSec (CommRingCat.of k[X]) U X

/-- The coordinate sections are compatible with restriction. -/
theorem presheaf_map_coord {U V : (Spec (CommRingCat.of k[X])).Opens} (i : U ⟶ V) :
    (Spec (CommRingCat.of k[X])).presheaf.map i.op (coord k V) = coord k U := by
  simp only [coord]
  rw [← ConcreteCategory.comp_apply]
  simp only [toSec, Category.assoc, ← Functor.map_comp]
  rfl

/-- The presheaf `U ↦ Ω[O(U)⁄k]` on `𝔸¹`. -/
noncomputable abbrev differentialsPresheaf :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials'
    (Scheme.Hom.constToPresheaf (affineLine k))

/-- The section `dX` of `U ↦ Ω[O(U)⁄k]`. -/
noncomputable def dX : (differentialsPresheaf k).sections :=
  (differentialsPresheaf k).sectionsMk
    (fun U => (PresheafOfModules.DifferentialsConstruction.derivation'
      (Scheme.Hom.constToPresheaf (affineLine k))).d (coord k U.unop))
    (fun U V i => by
      rw [← PresheafOfModules.Derivation.d_map]
      exact congrArg _ (presheaf_map_coord k i.unop))

/-- The map `O_{𝔸¹} ⟶ Ω`, `1 ↦ dX`, of presheaves of modules. -/
noncomputable def unitToDifferentials :
    PresheafOfModules.unit _ ⟶ differentialsPresheaf k :=
  (differentialsPresheaf k).unitHomEquiv.symm (dX k)

/-- The basic open `D(g) ⊆ 𝔸¹`. -/
noncomputable abbrev basicOpen (g : k[X]) : (Spec (CommRingCat.of k[X])).Opens :=
  PrimeSpectrum.basicOpen (R := CommRingCat.of k[X]) g

/-- On a basic open, the map `O(D(g)) → Ω[O(D(g))⁄k]`, `b ↦ b • dX`, is bijective. -/
theorem bijective_unitToDifferentials_basicOpen (g : k[X]) :
    Function.Bijective (((PresheafOfModules.toPresheaf _).map (unitToDifferentials k)).app
      (Opposite.op (basicOpen k g))) := by
  have fac : CommRingCat.ofHom (algebraMap k k[X]) ≫ toSec (CommRingCat.of k[X]) (basicOpen k g) =
      (Scheme.Hom.constToPresheaf (affineLine k)).app (Opposite.op (basicOpen k g)) := by
    simp only [toSec, Scheme.Hom.constToPresheaf]
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  have hloc := isLocalization_toSec (CommRingCat.of k[X]) g
  have key := bijective_smul_d_of_isLocalization _ _ fac g hloc
  exact key

/-- `1 ↦ dX` becomes an isomorphism `O_{𝔸¹} ≅ Ω_{𝔸¹/k}` after sheafification. -/
theorem isIso_sheafification_map_unitToDifferentials :
    IsIso ((PresheafOfModules.sheafification
      (𝟙 (Spec (CommRingCat.of k[X])).ringCatSheaf.obj)).map (unitToDifferentials k)) := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf _)]
  let φ := (PresheafOfModules.toPresheaf _).map (unitToDifferentials k)
  have hb : ∀ g : CommRingCat.of k[X],
      Function.Bijective (φ.app (Opposite.op (PrimeSpectrum.basicOpen g))) :=
    bijective_unitToDifferentials_basicOpen k
  have := isLocallyInjective_of_bijective_basicOpen φ hb
  have := isLocallySurjective_of_bijective_basicOpen φ hb
  have hW := (Opens.grothendieckTopology (Spec (CommRingCat.of k[X]))).W_of_isLocallyBijective φ
  rw [GrothendieckTopology.W_iff] at hW
  exact hW

/-- The sheaf of relative differentials of `𝔸¹ ⟶ Spec k` is free on `dX`: `Ω_{𝔸¹/k} ≅ O_{𝔸¹}`. -/
noncomputable def relativeDifferentialsIsoUnit :
    Scheme.relativeDifferentials (affineLine k) ≅
      SheafOfModules.unit (Spec (CommRingCat.of k[X])).ringCatSheaf :=
  have := isIso_sheafification_map_unitToDifferentials k
  (asIso ((PresheafOfModules.sheafification
      (𝟙 (Spec (CommRingCat.of k[X])).ringCatSheaf.obj)).map (unitToDifferentials k))).symm ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction
      (𝟙 (Spec (CommRingCat.of k[X])).ringCatSheaf.obj)).counit).app
      (SheafOfModules.unit (Spec (CommRingCat.of k[X])).ringCatSheaf)

/-- The structure sheaf of the affine line `𝔸¹ = Spec k[X] ⟶ Spec k` is a theta characteristic:
`O_{𝔸¹} ⊗ O_{𝔸¹} ≅ O_{𝔸¹} ≅ Ω_{𝔸¹/k}`, the last isomorphism sending `1` to `dX`. -/
noncomputable def affineLineThetaCharacteristic : Scheme.ThetaCharacteristic (affineLine k) where
  root := SheafOfModules.unit (Spec (CommRingCat.of k[X])).ringCatSheaf
  iso := (PresheafOfModules.sheafification
      (𝟙 (Spec (CommRingCat.of k[X])).ringCatSheaf.obj)).mapIso
      (MonoidalCategory.leftUnitor (C := PresheafOfModules.{u}
        ((Spec (CommRingCat.of k[X])).presheaf ⋙ forget₂ _ _))
        (SheafOfModules.unit (Spec (CommRingCat.of k[X])).ringCatSheaf).val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction
      (𝟙 (Spec (CommRingCat.of k[X])).ringCatSheaf.obj)).counit).app
      (SheafOfModules.unit (Spec (CommRingCat.of k[X])).ringCatSheaf) ≪≫
    (relativeDifferentialsIsoUnit k).symm
  isInvertible := Scheme.Modules.isInvertible_unit _

/-- The theta characteristic `O_{𝔸¹}` of `𝔸¹_ℚ = Spec ℚ[X] ⟶ Spec ℚ`. -/
noncomputable def affineLineThetaRat : Scheme.ThetaCharacteristic (affineLine ℚ) :=
  affineLineThetaCharacteristic ℚ

/-- The sign `−𝟙` of a theta characteristic `(L, ι)`: `(−1) ⊗ (−1) = 1` after sheafifying. -/
noncomputable def negHom {X : Scheme.{u}} {R : CommRingCat.{u}} {p : X ⟶ Spec R}
    (θ : Scheme.ThetaCharacteristic p) : Scheme.ThetaCharacteristic.Hom θ θ :=
  ⟨Sanity.negIso θ.root, by
    have h : MonoidalCategory.tensorHom (C := PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _))
        (SheafOfModules.Hom.val (Sanity.negIso θ.root).hom)
        (SheafOfModules.Hom.val (Sanity.negIso θ.root).hom) = 𝟙 _ := by
      ext1 U
      have hv : (-𝟙 θ.root).val = -𝟙 θ.root.val := rfl
      erw [PresheafOfModules.tensorHom_app, hv, PresheafOfModules.neg_app,
        PresheafOfModules.id_app]
      exact Sanity.neg_id_tensor_neg_id _ _
    rw [h]
    erw [CategoryTheory.Functor.map_id]
    exact Category.id_comp _⟩

/-- The automorphism `−𝟙` of the theta characteristic `O_{𝔸¹}` of `𝔸¹_ℚ`, the non-trivial
element of `Aut = μ₂` in `ω^{1/2}(𝔸¹_ℚ)`. -/
noncomputable def thetaCharacteristicHomNegOne :
    Scheme.ThetaCharacteristic.Hom affineLineThetaRat affineLineThetaRat :=
  negHom affineLineThetaRat

end Theta

end RT.Witnesses.AlgebraicGeometry.Stack.BunG.Pfaffian

