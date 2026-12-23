import Canon.AlgebraicTopology.TQFT.OpenClosed.BModel
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas

open CategoryTheory Limits AlgebraicGeometry

namespace QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.BModel

/-- The coordinate ring `ℂ[t]` of the affine line. -/
noncomputable abbrev affineLineRing : CommRingCat.{0} := CommRingCat.of (Polynomial ℂ)

/-- The structure sheaf `𝒪` of the affine line, as an `𝒪`-module. -/
noncomputable def affineLineStructureSheaf : (Spec affineLineRing).Modules :=
  SheafOfModules.unit _

/-- `Ω¹` of the affine line: the tilde of the Kähler differentials `Ω_{ℂ[t]/ℂ}`. -/
noncomputable def affineLineCotangent : (Spec affineLineRing).Modules :=
  tilde (ModuleCat.of affineLineRing (KaehlerDifferential ℂ (Polynomial ℂ)))

/-- The first-jet sequence `0 → Ω¹ → Ω¹ ⊕ 𝒪 → 𝒪 → 0` of the trivial line bundle `𝒪` on
`𝔸¹_ℂ = Spec ℂ[t]`: the twist is `Ω¹ = (Ω_{ℂ[t]/ℂ})~`, the jet sheaf `J¹𝒪 ≅ Ω¹ ⊕ 𝒪` (left
structure), the 0-jet the projection. Moore–Segal, §6.3, p. 44 prose and footnote 16 (the jet
sequence of a holomorphic vector bundle, here `E = 𝒪`). -/
noncomputable def affineLineJetSequence :
    Scheme.JetSequence affineLineStructureSheaf where
  twist := affineLineCotangent
  jet := affineLineCotangent ⊞ affineLineStructureSheaf
  ι := biprod.inl
  π := biprod.snd
  zero := biprod.inl_snd
  shortExact := (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact

open Abelian

/-- The field `ℂ` as a commutative ring. -/
noncomputable abbrev ringC : CommRingCat.{0} := CommRingCat.of ℂ
/-- The point `Spec ℂ`. -/
noncomputable abbrev pointC : Scheme.{0} := Spec ringC

example (M : ModuleCat ringC) : Module.Free ringC M := inferInstance
example : Nonempty pointC := inferInstance
example : Subsingleton pointC := inferInstance

/-- A finite-type `𝒪`-module on the point has finitely many global generating sections: its local
generators live on an open containing the point, i.e. on `⊤`, and move to `X` along
`overEquiv ⊤` and the isomorphism `⊤ ≅ X`. -/
theorem exists_generatingSections (M : pointC.Modules) [SheafOfModules.IsFiniteType.{0} M] :
    ∃ σ : M.GeneratingSections, σ.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  have cov := σ.coversTop
  rw [Opens.coversTop_iff] at cov
  obtain ⟨x⟩ : Nonempty pointC := inferInstance
  have hx : x ∈ (⨆ i, σ.X i) := by rw [cov]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have htop : σ.X i = ⊤ := by
    rw [eq_top_iff]; intro y _
    rwa [Subsingleton.elim y x]
  have aux : ∀ (U : pointC.Opens) (_ : U = ⊤) (g : (M.over U).GeneratingSections)
      [g.IsFiniteType], ∃ σ : M.GeneratingSections, σ.IsFiniteType := by
    intro U hU g _
    subst hU
    let u := pointC.topIso.inv
    have : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.restrictFunctor u) := inferInstance
    let F := (Scheme.Modules.overEquiv (⊤ : pointC.Opens)).functor ⋙
      Scheme.Modules.restrictFunctor u
    let iso : SheafOfModules.overFunctor pointC.ringCatSheaf ⊤ ⋙ F ≅ 𝟭 _ :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Scheme.Modules.overFunctorEquiv _) _ ≪≫
        (Scheme.Modules.restrictFunctorComp _ _).symm ≪≫
        Scheme.Modules.restrictFunctorCongr pointC.toIso_inv_ι ≪≫
        Scheme.Modules.restrictFunctorId
    have : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.overEquiv (⊤ : pointC.Opens)).functor :=
      inferInstance
    have hF : PreservesColimitsOfSize.{0, 0, 0, 0, 1, 1} F := Limits.comp_preservesColimits _ _
    have hE : @Epi (SheafOfModules pointC.ringCatSheaf) _ _ _ (iso.app M).hom :=
      inferInstanceAs (Epi (iso.app M).hom)
    exact ⟨(@SheafOfModules.GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _ g F hF
      (Scheme.Modules.restrictUnitIso _).symm).ofEpi (iso.app M).hom,
      ⟨inferInstanceAs (Finite g.I)⟩⟩
  have := hσ.isFiniteType i
  exact aux _ htop (σ.generators i)

/-- Global sections `Γ(X, -)` of `𝒪`-modules on the point, as `ℂ`-modules. -/
noncomputable abbrev gammaC : pointC.Modules ⥤ ModuleCat ringC := moduleSpecΓFunctor (R := ringC)

/-- The quasi-coherent modules on the point. -/
abbrev qcoh : ObjectProperty pointC.Modules :=
  SheafOfModules.isQuasicoherent pointC.ringCatSheaf

/-- `Γ` sends epimorphisms of quasi-coherent modules to surjections (`tildeEquiv`). -/
theorem surjective_Γ_map_of_epi {M N : pointC.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (p : M ⟶ N) (hp : Epi p) : Function.Surjective (gammaC.map p) := by
  let p' : (⟨M, inferInstance⟩ : qcoh.FullSubcategory) ⟶ ⟨N, inferInstance⟩ :=
    ObjectProperty.homMk p
  have hp' : Epi p' := (qcoh.ι).epi_of_epi_map (by exact inferInstanceAs (Epi p))
  have : (tildeEquiv (R := ringC)).inverse.IsLeftAdjoint :=
    (tildeEquiv (R := ringC)).symm.toAdjunction.isLeftAdjoint
  exact (ModuleCat.epi_iff_surjective _).mp (@Functor.map_epi _ _ _ _ tildeEquiv.inverse
    (Functor.preservesEpimorphisms_of_isLeftAdjoint _) _ _ p' hp')

/-- A quasi-coherent module of finite type on the point has finite-dimensional sections. -/
theorem finite_Γ (M : pointC.Modules) [SheafOfModules.IsFiniteType.{0} M] [M.IsQuasicoherent] :
    Module.Finite ringC (gammaC.obj M) := by
  obtain ⟨σ, hσ⟩ := exists_generatingSections M
  have : Finite σ.I := hσ.finite
  let e : ModuleCat.of ringC (σ.I →₀ ringC) ≅ gammaC.obj (SheafOfModules.free σ.I) :=
    tilde.toTildeΓNatIso.app _ ≪≫ gammaC.mapIso (tildeFinsupp σ.I)
  have : Module.Finite ringC (gammaC.obj (SheafOfModules.free σ.I)) :=
    have : Module.Finite ringC (ModuleCat.of ringC (σ.I →₀ ringC)) :=
      inferInstanceAs (Module.Finite ringC (σ.I →₀ ringC))
    Module.Finite.equiv e.toLinearEquiv
  exact Module.Finite.of_surjective (gammaC.map σ.π).hom
    (surjective_Γ_map_of_epi σ.π σ.epi)

/-- The trace pairing on linear maps is non-degenerate: a nonzero `A : V → W`, `V`
finite-dimensional, has some `B : W → V` with `tr(B ∘ A) ≠ 0` (take `B` of rank one). -/
theorem exists_trace_comp_ne_zero {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [AddCommGroup W] [Module K W] (A : V →ₗ[K] W) (hA : A ≠ 0) :
    ∃ B : W →ₗ[K] V, LinearMap.trace K V (B ∘ₗ A) ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra hc; push Not at hc; exact hA (LinearMap.ext hc)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K W, φ (A v) ≠ 0 := by
    by_contra hc; push Not at hc
    exact hv ((Module.forall_dual_apply_eq_zero_iff K _).mp hc)
  refine ⟨φ.smulRight v, ?_⟩
  have : (φ.smulRight v) ∘ₗ A = (φ ∘ₗ A).smulRight v := by ext; rfl
  rwa [this, LinearMap.trace_smulRight]

/-- The Yoneda product in degree `0` is composition. -/
theorem addEquiv₀_comp {C : Type*} [Category C] [Abelian C] [HasExt C] {X Y Z : C}
    (a : Ext X Y 0) (b : Ext Y Z 0) (h : 0 + 0 = 0) :
    Ext.addEquiv₀ (a.comp b h) = Ext.addEquiv₀ a ≫ Ext.addEquiv₀ b := by
  conv_lhs => rw [← Ext.mk₀_addEquiv₀_apply a, ← Ext.mk₀_addEquiv₀_apply b, Ext.mk₀_comp_mk₀]
  rw [← Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]

/-- Global sections of a vector bundle on the point are finite-dimensional. -/
theorem finite_Γ_vectorBundle (E : pointC.VectorBundle) :
    Module.Finite ringC (gammaC.obj E.obj) := by
  have := E.property.1
  have := E.property.2
  have := SheafOfModules.instIsQuasicoherentOfIsLocallyFree E.obj
  exact finite_Γ E.obj

/-- Vector bundles are quasi-coherent. -/
instance (E : pointC.VectorBundle) : E.obj.IsQuasicoherent :=
  have := E.property.1
  SheafOfModules.instIsQuasicoherentOfIsLocallyFree E.obj

/-- Global sections are faithful on quasi-coherent modules. -/
theorem gammaC_map_injective {M N : pointC.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Function.Injective (gammaC.map : (M ⟶ N) → _) := fun f g h => by
  have := (tildeEquiv (R := ringC)).fullyFaithfulInverse.map_injective
    (X := (⟨M, inferInstance⟩ : qcoh.FullSubcategory)) (Y := ⟨N, inferInstance⟩)
    (f := ObjectProperty.homMk f) (g := ObjectProperty.homMk g) h
  exact congrArg (fun (p : (⟨M, inferInstance⟩ : qcoh.FullSubcategory) ⟶ ⟨N, inferInstance⟩) =>
    p.hom) this

/-- Global sections are full on quasi-coherent modules. -/
theorem gammaC_map_surjective {M N : pointC.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Function.Surjective (gammaC.map : (M ⟶ N) → _) := fun g =>
  ⟨((tildeEquiv (R := ringC)).fullyFaithfulInverse.preimage
    (X := ⟨M, inferInstance⟩) (Y := ⟨N, inferInstance⟩) g).hom,
    (tildeEquiv (R := ringC)).fullyFaithfulInverse.map_preimage
      (X := ⟨M, inferInstance⟩) (Y := ⟨N, inferInstance⟩) g⟩

/-- `Γ` is additive on morphisms. -/
theorem gammaC_map_add {M N : pointC.Modules} (f g : M ⟶ N) :
    gammaC.map (f + g) = gammaC.map f + gammaC.map g := by
  ext x; rfl

/-- `Γ` sends `0` to `0`. -/
theorem gammaC_map_zero {M N : pointC.Modules} : gammaC.map (0 : M ⟶ N) = 0 := by
  ext x; rfl

/-- The standard `Ext` groups of `𝒪`-modules on the point. -/
theorem pointHasExt : HasExt.{1} pointC.Modules := HasExt.standard _

attribute [local instance] pointHasExt

/-- `Ext⁰(E, E) = End(E) → End_ℂ(Γ(E))`, additively. -/
noncomputable def endToLinear (E : pointC.VectorBundle) :
    Ext.{1} E.obj E.obj 0 →+ (gammaC.obj E.obj →ₗ[ringC] gammaC.obj E.obj) where
  toFun a := (gammaC.map (Ext.addEquiv₀ a)).hom
  map_zero' := by rw [map_zero, gammaC_map_zero]; rfl
  map_add' a b := by rw [map_add, gammaC_map_add]; rfl

/-- The trace `θ_E : Ext⁰(E, E) → ℂ`: the trace of the endomorphism of `Γ(E)`. -/
noncomputable def pointTrace (E : pointC.VectorBundle) : Ext.{1} E.obj E.obj 0 →+ ℂ :=
  (LinearMap.trace ringC (gammaC.obj E.obj)).toAddMonoidHom.comp (endToLinear E)

/-- The trace of a Yoneda product in degree `0` is the trace of the composite on sections. -/
theorem pointTrace_comp {E F : pointC.VectorBundle} (a : Ext.{1} E.obj F.obj 0)
    (b : Ext.{1} F.obj E.obj 0) (h : 0 + 0 = 0) :
    pointTrace E (a.comp b h) = LinearMap.trace ringC (gammaC.obj E.obj)
      ((gammaC.map (Ext.addEquiv₀ b)).hom ∘ₗ (gammaC.map (Ext.addEquiv₀ a)).hom) := by
  simp only [pointTrace, endToLinear, AddMonoidHom.coe_comp, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Function.comp_apply, addEquiv₀_comp, Functor.map_comp]
  rfl

/-- The Frobenius structure of the Ext-category `V_X` of the point `X = Spec ℂ`, `d = 0`: the
trace `θ_E(Ψ) = tr(Ψ | Γ(E))` (`∫_X Tr(Ψ) ∧ Ω` with `Ω = 1`), symmetric and non-degenerate on the
category of finite-dimensional `ℂ`-vector spaces. Moore–Segal, D-branes and K-theory in 2D
topological field theory, §6.3, eqs. 6.12-6.13, for the Calabi–Yau variety of dimension `0`
(degenerate: `d = 0`, every `Ext` is `Hom`). -/
noncomputable def pointExtCategoryTrace : pointC.ExtCategoryTrace 0 where
  trace := pointTrace
  trace_comp_comm {E F i j} a b h := by
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    have := finite_Γ_vectorBundle E
    have := finite_Γ_vectorBundle F
    rw [pointTrace_comp, pointTrace_comp, mul_zero, pow_zero, one_mul]
    exact LinearMap.trace_comp_comm' _ _
  nondegenerate {E F i j} a h ha := by
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    have := finite_Γ_vectorBundle E
    by_contra hne
    have hA : (gammaC.map (Ext.addEquiv₀ a)).hom ≠ 0 := by
      intro h0
      apply hne
      have h1 : gammaC.map (Ext.addEquiv₀ a) = gammaC.map 0 := by
        rw [gammaC_map_zero]; ext1; exact h0
      rw [← Ext.mk₀_addEquiv₀_apply a, gammaC_map_injective h1, Ext.mk₀_zero]
    obtain ⟨B, hB⟩ := exists_trace_comp_ne_zero _ hA
    obtain ⟨g, hg⟩ := gammaC_map_surjective (M := F.obj) (N := E.obj)
      (ModuleCat.ofHom (X := gammaC.obj F.obj) (Y := gammaC.obj E.obj) B)
    have key := ha (Ext.mk₀ g)
    rw [pointTrace_comp, show Ext.addEquiv₀ (Ext.mk₀ g) = g from
      Ext.addEquiv₀.apply_symm_apply g, hg] at key
    exact hB key

/-- The B-model of the point `X = Spec ℂ` (`d = 0`, `X → Spec ℂ` the identity, smooth of
relative dimension `0` and proper), with the trace Frobenius structure `pointExtCategoryTrace`.
Moore–Segal, D-branes and K-theory in 2D topological field theory, §6.3, for the
Calabi–Yau variety of dimension `0` (degenerate: `d = 0`). -/
noncomputable def pointBModel : pointC.BModel 0 where
  toSpec := 𝟙 _
  nonempty := inferInstance
  smoothOfRelativeDimension := inferInstance
  isProper := inferInstance
  frobenius := pointExtCategoryTrace

/-- The trivial line bundle `𝒪 = free PUnit` on the point. -/
noncomputable abbrev lineC : pointC.Modules := SheafOfModules.free PUnit

/-- Restriction to `⊤` preserves colimits (it is restriction along `⊤.ι` followed by an
equivalence). -/
theorem overFunctor_top_preservesColimits :
    PreservesColimitsOfSize.{0, 0, 0, 0, 1, 1}
      (SheafOfModules.overFunctor pointC.ringCatSheaf ⊤) := by
  let e := Scheme.Modules.overEquiv (⊤ : pointC.Opens)
  let iso : SheafOfModules.overFunctor pointC.ringCatSheaf ⊤ ≅
      Scheme.Modules.restrictFunctor (⊤ : pointC.Opens).ι ⋙ e.inverse :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ e.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Scheme.Modules.overFunctorEquiv ⊤) e.inverse
  have h1 : PreservesColimitsOfSize.{0, 0} e.inverse := inferInstance
  have h2 : PreservesColimitsOfSize.{0, 0}
      (Scheme.Modules.restrictFunctor (⊤ : pointC.Opens).ι) := inferInstance
  have : PreservesColimitsOfSize.{0, 0, 0, 0, 1, 1}
      (Scheme.Modules.restrictFunctor (⊤ : pointC.Opens).ι ⋙ e.inverse) :=
    @Limits.comp_preservesColimits _ _ _ _ _ _ _ _ h2 h1
  exact @preservesColimits_of_natIso _ _ _ _ _ _ iso.symm this

/-- Generators of `𝒪` on the cover `{⊤}`. -/
noncomputable def lineLocalGenerators : SheafOfModules.LocalGeneratorsData.{0} lineC where
  I := PUnit
  X := fun _ => ⊤
  coversTop := by
    rw [Opens.coversTop_iff]
    simp [TopologicalSpace.IsOpenCover]
  generators := fun _ => @SheafOfModules.GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _
    (SheafOfModules.free.generatingSections PUnit) (SheafOfModules.overFunctor _ ⊤)
    overFunctor_top_preservesColimits (Iso.refl _)

/-- `𝒪` is of finite type. -/
instance : SheafOfModules.IsFiniteType.{0} lineC where
  exists_localGeneratorsData :=
    ⟨lineLocalGenerators, ⟨fun _ => ⟨inferInstanceAs (Finite PUnit)⟩⟩⟩

/-- `𝒪` is a vector bundle. -/
theorem isVectorBundle_lineC : pointC.IsVectorBundle lineC :=
  ⟨inferInstance, inferInstance⟩

/-- `𝒪` as an object of `V_X`. -/
noncomputable def lineBundleC : pointC.VectorBundle := ⟨lineC, isVectorBundle_lineC⟩

/-- `Γ(𝒪) = ℂ`. -/
theorem finrank_Γ_lineC : Module.finrank ringC (gammaC.obj lineC) = 1 := by
  let e : ModuleCat.of ringC (PUnit →₀ ringC) ≅ gammaC.obj (SheafOfModules.free PUnit) :=
    tilde.toTildeΓNatIso.app _ ≪≫ gammaC.mapIso (tildeFinsupp PUnit)
  rw [← e.toLinearEquiv.finrank_eq]
  exact (Module.finrank_finsupp_self (R := ringC) (ι := PUnit)).trans (by simp)

/-- The trace is not zero: `θ_𝒪(1) = 1`. -/
theorem pointTrace_id_lineC : pointTrace lineBundleC (Ext.mk₀ (𝟙 _)) = 1 := by
  have := finite_Γ_vectorBundle lineBundleC
  simp only [pointTrace, endToLinear, AddMonoidHom.coe_comp, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Function.comp_apply]
  rw [show Ext.addEquiv₀ (Ext.mk₀ (𝟙 lineBundleC.obj)) = 𝟙 _ from
    Ext.addEquiv₀.apply_symm_apply _, CategoryTheory.Functor.map_id, ModuleCat.hom_id]
  erw [LinearMap.trace_id]
  exact congrArg (Nat.cast) finrank_Γ_lineC |>.trans Nat.cast_one

end QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.BModel
