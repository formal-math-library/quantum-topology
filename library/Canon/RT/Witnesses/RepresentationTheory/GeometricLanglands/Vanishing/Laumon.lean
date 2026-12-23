import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Laumon
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Laumon.Sanity
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Polynomial.Div

noncomputable section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Laumon Polynomial

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Vanishing.Laumon

/-- The base ring `ℚ`. -/
abbrev RA : CommRingCat.{0} := .of ℚ

/-- The coordinate ring `ℚ[t]` of `𝔸¹_ℚ`. -/
abbrev RB : CommRingCat.{0} := .of ℚ[X]

/-- The structure map `𝔸¹_ℚ → Spec ℚ`. -/
def pr : Spec RB ⟶ Spec RA := Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))

/-- Evaluation at `t = 0`. -/
def ev0 : RB ⟶ RA := CommRingCat.ofHom Polynomial.constantCoeff

/-- The zero section `Spec ℚ → 𝔸¹_ℚ`. -/
def zeroSec : Spec RA ⟶ Spec RB := Spec.map ev0

theorem zeroSec_pr : zeroSec ≫ pr = 𝟙 _ := by
  rw [zeroSec, pr, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  simp [ev0]

/-- The test scheme `T = S`. -/
abbrev T0 : Over (Spec RA) := Over.mk (𝟙 _)

/-- `X_T → X`, an isomorphism since `T = S`. -/
abbrev φ : family pr T0 ⟶ Spec RB := pullback.fst pr T0.hom

instance : IsIso T0.hom := inferInstanceAs (IsIso (𝟙 (Spec RA)))

instance : IsIso φ := inferInstance

/-- The graph `T → X_T` of the `T`-point `t = 0`. -/
def graph0 : Spec RA ⟶ family pr T0 :=
  pullback.lift zeroSec (𝟙 _) (by simpa using zeroSec_pr)

theorem graph_fst : graph0 ≫ φ = zeroSec :=
  pullback.lift_fst _ _ _

theorem graph_snd : graph0 ≫ pullback.snd pr T0.hom = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- A morphism of modules injective on all sections is a monomorphism. -/
theorem mono_of_app_injective {Y : Scheme.{0}} {M N : Y.Modules} (f : M ⟶ N)
    (h : ∀ U, Function.Injective (f.app U)) : Mono f := by
  have : ∀ U, Mono (((Scheme.Modules.toPresheaf Y).map f).app U) := fun U ↦
    (AddCommGrpCat.mono_iff_injective _).2 (h U.unop)
  have : Mono ((Scheme.Modules.toPresheaf Y).map f) := NatTrans.mono_of_mono_app _
  exact (Scheme.Modules.toPresheaf Y).mono_of_mono_map this

/-- `ULift (Fin 1)`-indexed free module is the unit. -/
def unitIsoFree {Y : Scheme.{0}} : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ≅
    (SheafOfModules.free (ULift.{0} (Fin 1)) : Y.Modules) :=
  (coproductUniqueIso (fun _ : ULift.{0} (Fin 1) ↦ SheafOfModules.unit Y.ringCatSheaf)).symm

theorem isLocallyFreeWithRank_unit {Y : Scheme.{0}} :
    IsLocallyFreeWithRank (fun _ ↦ 1) (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) :=
  fun y ↦ ⟨Y, 𝟙 Y, inferInstance, ⟨y, rfl⟩,
    ⟨(Scheme.Modules.restrictFunctorId.app _) ≪≫ unitIsoFree⟩⟩

/-- Multiplication by `t` on `ℚ[t]`. -/
def tm : ModuleCat.of RB RB ⟶ ModuleCat.of RB RB :=
  ModuleCat.ofHom (LinearMap.mulLeft RB (X : ℚ[X]))

/-- `ℚ` as a `ℚ[t]`-module via `t ↦ 0`. -/
abbrev Mj : ModuleCat.{0} RB := (ModuleCat.restrictScalars ev0.hom).obj (ModuleCat.of RA RA)

/-- `b ↦ b(0)`, as a `ℚ[t]`-linear map. -/
def evl : RB →ₗ[RB] Mj := LinearMap.toSpanSingleton RB Mj (1 : ℚ)

theorem evl_eq_zero_iff (b : ℚ[X]) : evl b = 0 ↔ b.coeff 0 = 0 := by
  change ev0 b * (1 : ℚ) = (0 : ℚ) ↔ _
  simp [ev0]

theorem evl_surjective : Function.Surjective evl := fun a ↦
  ⟨C a, show ev0 (C a) * (1 : ℚ) = a from (mul_one _).trans coeff_C_zero⟩

theorem range_tm : LinearMap.range tm.hom = LinearMap.ker evl := by
  ext b
  simp only [LinearMap.mem_range, LinearMap.mem_ker, tm, ModuleCat.hom_ofHom,
    LinearMap.mulLeft_apply]
  rw [evl_eq_zero_iff, ← X_dvd_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- `coker(t) ≅ ℚ[t]/t ≅ ℚ`. -/
def cokTmIso : cokernel tm ≅ Mj :=
  ModuleCat.cokernelIsoRangeQuotient tm ≪≫ LinearEquiv.toModuleIso
    ((Submodule.quotEquivOfEq _ _ range_tm).trans
      (LinearMap.quotKerEquivOfSurjective evl evl_surjective))

theorem comapFun_id_injective {R : CommRingCat.{0}} {M N : ModuleCat R} (f : M ⟶ N)
    (hf : Function.Injective f) (y : PrimeSpectrum.Top R)
    (z w : StructureSheaf.Localizations M (y.comap (RingHom.id R)))
    (h : StructureSheaf.Localizations.comapFun f.hom y z =
      StructureSheaf.Localizations.comapFun f.hom y w) : z = w := by
  induction z using LocalizedModule.induction_on with
  | h a s =>
  induction w using LocalizedModule.induction_on with
  | h b t =>
  rw [StructureSheaf.Localizations.comapFun_mk, StructureSheaf.Localizations.comapFun_mk,
    LocalizedModule.mk_eq] at h
  rw [LocalizedModule.mk_eq]
  obtain ⟨u, hu⟩ := h
  refine ⟨⟨u.1, u.2⟩, hf ?_⟩
  change f.hom ((u : R) • (t : R) • a) = f.hom ((u : R) • (s : R) • b)
  simpa only [map_smul, Submonoid.smul_def, RingHom.id_apply] using hu

/-- `tilde` of an injective map is injective on sections. -/
theorem tilde_map_app_injective {R : CommRingCat.{0}} {M N : ModuleCat R} (f : M ⟶ N)
    (hf : Function.Injective f) (U) : Function.Injective ((tilde.map f).app U) := by
  intro a b h
  apply Subtype.ext
  funext y
  exact comapFun_id_injective f hf y.1 _ _ (congrFun (congrArg Subtype.val h) y)

/-- `Γ((Spec φ)_* S^~) ≅ S`, as an `R`-module. -/
def gammaPush {R S : CommRingCat.{0}} (φ : R ⟶ S) :
    moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward (Spec.map φ)).obj
      (tilde (ModuleCat.of S S))) ≅ (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of S S) :=
  ((TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (.op ⊤)).mapIso
    ((pushforwardCompModulesSpecToSheafIso φ).app (tilde (ModuleCat.of S S)))) ≪≫
  (ModuleCat.restrictScalars φ.hom).mapIso
    ((tilde.toTildeΓNatIso (R := S)).app (ModuleCat.of S S)).symm

/-- If `coker(f) ≅ S` as `R`-modules, then `coker(f^~) ≅ (Spec φ)_* O_{Spec S}`. -/
def cokTildeIso {R S : CommRingCat.{0}} (φ : R ⟶ S) {M N : ModuleCat R} (f : M ⟶ N)
    (e : cokernel f ≅ (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of S S)) :
    cokernel (tilde.map f) ≅
      (Scheme.Modules.pushforward (Spec.map φ)).obj (tilde (ModuleCat.of S S)) :=
  (PreservesCokernel.iso (tilde.functor R) f).symm ≪≫ (tilde.functor R).mapIso e ≪≫
    (tilde.functor R).mapIso (gammaPush φ).symm ≪≫
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ _)
      (isIso_fromTildeΓ_pushforward φ (tilde (ModuleCat.of S S)))

/-- `t : O → O` on `𝔸¹_ℚ`, as `tilde` of `tm`. -/
abbrev tg : tilde (ModuleCat.of RB RB) ⟶ tilde (ModuleCat.of RB RB) := tilde.map tm

theorem tm_injective : Function.Injective tm := fun _ _ h ↦
  mul_right_injective₀ (X_ne_zero (R := ℚ)) h

/-- `L = O_T` on `T = Spec ℚ`. -/
abbrev LA : (Spec RA).Modules := tilde (ModuleCat.of RA RA)

/-- `coker(t : O → O) ≅ (t = 0)_* O_T` on `𝔸¹_ℚ`. -/
def cokTgIso : cokernel tg ≅ (Scheme.Modules.pushforward zeroSec).obj LA :=
  cokTildeIso ev0 tm cokTmIso

/-- `O_{X_T}`. -/
abbrev OF : (family pr T0).Modules := SheafOfModules.unit _

/-- `O_{X_T} ≅ φ^* O_X`. -/
def eF : OF ≅ (tilde (ModuleCat.of RB RB)).restrict φ :=
  (Scheme.Modules.restrictUnitIso φ).symm ≪≫
    (Scheme.Modules.restrictFunctor φ).mapIso (tildeSelf (R := RB)).symm

/-- Multiplication by `t` on `O_{X_T}`: `M = t·O ⊂ O = M'`. -/
def fl : OF ⟶ OF := eF.hom ≫ (Scheme.Modules.restrictFunctor φ).map tg ≫ eF.inv

instance : Mono fl := by
  have : Mono ((Scheme.Modules.restrictFunctor φ).map tg) :=
    mono_of_app_injective _ fun U ↦ tilde_map_app_injective tm tm_injective _
  dsimp only [fl]
  infer_instance

/-- `(t = 0)_* L ≅ φ_* (graph x_0)_* L`. -/
def pushIso : (Scheme.Modules.pushforward zeroSec).obj LA ≅
    (Scheme.Modules.pushforward φ).obj ((Scheme.Modules.pushforward graph0).obj LA) :=
  (Scheme.Modules.pushforwardCongr graph_fst.symm).app LA ≪≫
    (Scheme.Modules.pushforwardComp graph0 φ).app LA

theorem fl_comp_eF : fl ≫ eF.hom = eF.hom ≫ (Scheme.Modules.restrictFunctor φ).map tg := by
  simp only [fl, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `coker(t) ≅ (graph x_0)_* O_T` on `X_T`. -/
def cokFlIso : cokernel fl ≅ (Scheme.Modules.pushforward graph0).obj LA :=
  cokernel.mapIso fl ((Scheme.Modules.restrictFunctor φ).map tg) eF eF fl_comp_eF ≪≫
    (PreservesCokernel.iso (Scheme.Modules.restrictFunctor φ) tg).symm ≪≫
    (Scheme.Modules.restrictFunctor φ).mapIso (cokTgIso ≪≫ pushIso) ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso φ).app
      ((Scheme.Modules.pushforward graph0).obj LA)

theorem isClosedImmersion_graph : IsClosedImmersion graph0 := by
  have h : graph0 = zeroSec ≫ inv φ := by rw [← graph_fst]; simp
  have : IsClosedImmersion zeroSec := IsClosedImmersion.spec_of_surjective ev0
    fun a ↦ ⟨C a, by simp [ev0]⟩
  rw [h]
  infer_instance

/-- `fl` between free modules of rank `1`. -/
def flFree : (SheafOfModules.free (ULift.{0} (Fin 1)) : (family pr T0).Modules) ⟶
    (SheafOfModules.free (ULift.{0} (Fin 1)) : (family pr T0).Modules) :=
  unitIsoFree.inv ≫ fl ≫ unitIsoFree.hom

theorem flFree_comp : flFree ≫ unitIsoFree.inv = unitIsoFree.inv ≫ fl := by
  unfold flFree
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem isFinitePresentation_cok : SheafOfModules.IsFinitePresentation (cokernel fl) := by
  let P : (cokernel flFree).Presentation :=
    SheafOfModules.presentationOfIsCokernelFree flFree (cokernel.π _) (cokernel.condition _)
      (cokernelIsCokernel _)
  have h : SheafOfModules.IsFinitePresentation (cokernel flFree) := by
    constructor
    refine ⟨P.quasicoherentData, ?_⟩
    constructor
    intro i
    constructor
    · constructor
      exact inferInstanceAs (Finite (ULift.{0} (Fin 1)))
    · constructor
      exact inferInstanceAs (Finite (ULift.{0} (Fin 1)))
  exact (SheafOfModules.isFinitePresentation.{0, 0, 0} _).prop_of_iso
    (cokernel.mapIso flFree fl unitIsoFree.symm unitIsoFree.symm flFree_comp) h

/-- `pr_{T*}(coker t) ≅ O_T`. -/
def prCokIso : (SheafOfModules.unit (Spec RA).ringCatSheaf : (Spec RA).Modules) ≅
    (Scheme.Modules.pushforward (pullback.snd pr T0.hom)).obj (cokernel fl) :=
  (tildeSelf (R := RA)).symm ≪≫ ((Scheme.Modules.pushforwardId (Spec RA)).app LA).symm ≪≫
    ((Scheme.Modules.pushforwardCongr graph_snd).app LA).symm ≪≫
    (Scheme.Modules.pushforwardComp graph0 (pullback.snd pr T0.hom)).app LA ≪≫
    (Scheme.Modules.pushforward (pullback.snd pr T0.hom)).mapIso cokFlIso.symm

theorem isTorsionFamily_cok : IsTorsionFamily pr T0 (fun _ ↦ 1) (cokernel fl) := by
  refine ⟨isFinitePresentation_cok, ⟨Spec RA, graph0, LA, isClosedImmersion_graph, ?_,
    ⟨cokFlIso.symm⟩⟩,
    VanishingLaumonSanity.isLocallyFreeWithRank_of_iso prCokIso isLocallyFreeWithRank_unit⟩
  rw [graph_snd]
  exact (inferInstance : IsFinite (𝟙 (Spec RA)))

/-- The elementary lower modification `M = t·O ⊂ O = M'` on `X = 𝔸¹_ℚ` over `S = T = Spec ℚ`
(`n = d = 1`): `M` and `M'` are line bundles and `M'/M = O/t` is the skyscraper
`(graph x_0)_* O_T` at the `T`-point `x_0 : t = 0`, of length `1` over `T`.
See more: fgv-whittaker-patterns, Proof of Proposition 1.5.
Catalogue: rt-con-stack-lower-modifications-length-i. -/
def lowerMod : LowerModification pr T0 1 1 where
  sub := OF
  sub_mem := isLocallyFreeWithRank_unit
  sheaf := OF
  emb := fl
  emb_mono := inferInstance
  quot := isTorsionFamily_cok
  sheaf_rank := isLocallyFreeWithRank_unit

/-- Non-degeneracy: the embedding `t·O ↪ O` of `lowerMod` is not an isomorphism (its cokernel
has length `1` over the point `T = Spec ℚ`). -/
theorem not_isIso_lowerMod_emb : ¬ IsIso lowerMod.emb :=
  VanishingLaumonSanity.not_isIso_emb lowerMod (⊥ : PrimeSpectrum ℚ) one_ne_zero

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Vanishing.Laumon

