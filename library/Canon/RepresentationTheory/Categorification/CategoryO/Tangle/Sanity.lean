import Canon.RepresentationTheory.Categorification.CategoryO.Tangle
import Canon.Algebra.Category.ModuleCat.Stable
import Canon.CategoryTheory.Abelian.LocallyFinite.Socle
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder
import Mathlib.CategoryTheory.Preadditive.Schur

universe u v w

open CategoryTheory Limits TensorProduct

open scoped ModuleCat

namespace CategoryTheory.NatTrans

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [Preadditive D]
  [HasBinaryBiproducts D] {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

/-- The differential of `cone(ε)(X)` from degree `-1` to `0`, on the summand `F X⁰`, is
`ε_{X⁰}` into `G X⁰` minus `F(d⁰)` into `F X¹`.
Catalogue: qt-con-translation-functor-i-and-its-cone-i. -/
theorem mappingConeFunctor_inl_d (ε : F ⟶ G) (X : CochainComplex C ℤ) :
    (CochainComplex.mappingCone.inl ((NatTrans.mapHomologicalComplex ε _).app X)).v 0 (-1)
        (by norm_num) ≫ ((mappingConeFunctor ε).obj X).d (-1) 0 =
      ε.app (X.X 0) ≫
          (CochainComplex.mappingCone.inr ((NatTrans.mapHomologicalComplex ε _).app X)).f 0 -
        F.map (X.d 0 1) ≫
          (CochainComplex.mappingCone.inl ((NatTrans.mapHomologicalComplex ε _).app X)).v 1 0
            (by norm_num) :=
  CochainComplex.mappingCone.inl_v_d _ 0 (-1) 1 (by norm_num) (by norm_num)

/-- On the summand `G Xⁿ`, the cone functor acts on a chain map `f` by `G(fⁿ)`.
Catalogue: qt-con-translation-functor-i-and-its-cone-i. -/
theorem mappingConeFunctor_inr_map (ε : F ⟶ G) {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (n : ℤ) :
    (CochainComplex.mappingCone.inr ((NatTrans.mapHomologicalComplex ε _).app X)).f n ≫
        ((mappingConeFunctor ε).map f).f n =
      G.map (f.f n) ≫
        (CochainComplex.mappingCone.inr ((NatTrans.mapHomologicalComplex ε _).app Y)).f n := by
  simp only [mappingConeFunctor, CochainComplex.mappingCone.map,
    CochainComplex.mappingCone.inr_f_desc_f, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f]
  rfl

/-- Degenerate case (characterisation 2 on a single-degree complex): the cone of `ε` on a
complex concentrated in degree `0` vanishes outside degrees `-1` and `0`.
Catalogue: qt-con-translation-functor-i-and-its-cone-i. -/
theorem mappingConeFunctor_single_isZero_X [HasZeroObject C] (ε : F ⟶ G) (M : C) (n : ℤ)
    (h₁ : n ≠ -1) (h₀ : n ≠ 0) :
    IsZero (((mappingConeFunctor ε).obj
      ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M)).X n) := by
  rw [show (mappingConeFunctor ε).obj ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M)
      = CochainComplex.mappingCone ((NatTrans.mapHomologicalComplex ε _).app
        ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M)) from rfl,
    CochainComplex.mappingCone.isZero_X_iff]
  refine ⟨F.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ ?_),
    G.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ h₀)⟩
  omega

end CategoryTheory.NatTrans

namespace UniversalEnvelopingAlgebra

section Top

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]

/-- Every vector of the `⊤`-primary component is zero (`1 ∈ ⊤ ^ n`). -/
private theorem eq_zero_of_mem_primaryComponent_top (N : Type w) [AddCommGroup N]
    [Module (UniversalEnvelopingAlgebra K L) N] (n : N)
    (h : n ∈ primaryComponent
      (⊤ : Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K L))) N) :
    n = 0 := by
  obtain ⟨k, hk⟩ := h
  simpa only [OneMemClass.coe_one, one_smul] using
    hk 1 (by rw [Ideal.top_pow]; exact Submodule.mem_top)

/-- Degenerate block: the block of the unit ideal `θ = ⊤` contains only zero modules.
Catalogue: qt-con-translation-functor-across-a-wall. -/
theorem categoryOBlock_top_subsingleton (𝔥 𝔟 : LieSubalgebra K L)
    (M : ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) (h : categoryOBlock 𝔥 𝔟 ⊤ M) :
    Subsingleton M :=
  ⟨fun a b => (eq_zero_of_mem_primaryComponent_top M a (by rw [h.2]; exact Submodule.mem_top)).trans
    (eq_zero_of_mem_primaryComponent_top M b (by rw [h.2]; exact Submodule.mem_top)).symm⟩

/-- Translation to the unit ideal `θ' = ⊤` is zero: `pr_⊤ = 0`.
Catalogue: qt-con-translation-functor-across-a-wall. -/
theorem translationFunctor_top_subsingleton
    (θ : Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K L)))
    (V M : ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) :
    Subsingleton ((translationFunctor θ ⊤ V).obj M) :=
  ⟨fun a b => Subtype.ext ((eq_zero_of_mem_primaryComponent_top _ _ a.2).trans
    (eq_zero_of_mem_primaryComponent_top _ _ b.2).symm)⟩

end Top

section Trivial

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]

variable (K L) in
/-- The trivial representation of `U(𝔤)`: `K`, with `U(𝔤)` acting through the counit. -/
noncomputable def trivialRep : ModuleCat.{u} (UniversalEnvelopingAlgebra K L) :=
  @ModuleCat.of _ _ K _ (Module.compHom K (counitAlgHom K L).toRingHom)

variable (L) in
/-- An element of `K` as a vector of the trivial representation. -/
private def trivialMk (c : K) : trivialRep K L := c

/-- The scalar underlying a vector of the trivial representation. -/
private def trivialVal (x : trivialRep K L) : K := x

@[simp] private theorem trivialMk_val (x : trivialRep K L) : trivialMk L (trivialVal x) = x := rfl

@[simp] private theorem trivialVal_mk (c : K) : trivialVal (trivialMk L c) = c := rfl

private theorem smul_trivialMk (a : UniversalEnvelopingAlgebra K L) (c : K) :
    a • (trivialMk L c : trivialRep K L) = trivialMk L (counitAlgHom K L a * c) := rfl

private theorem smul_trivialMk_K (c d : K) :
    c • (trivialMk L d : trivialRep K L) = trivialMk L (c * d) := by
  change (algebraMap K (UniversalEnvelopingAlgebra K L) c) • (trivialMk L d : trivialRep K L) = _
  rw [smul_trivialMk, AlgHom.commutes]; rfl

private theorem counitAlgHom_apply (a : UniversalEnvelopingAlgebra K L) :
    counitAlgHom K L a = Coalgebra.counit (R := K) a := rfl

/-- The trivial representation as a `K`-vector space is `K`. -/
private noncomputable def trivialEquiv : trivialRep K L ≃ₗ[K] K where
  toFun := trivialVal
  invFun := trivialMk L
  map_add' _ _ := rfl
  map_smul' c x := by
    rw [← trivialMk_val x, smul_trivialMk_K]; rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] private theorem trivialEquiv_apply (x : trivialRep K L) :
    trivialEquiv x = trivialVal x := rfl

/-- The trivial representation is finite-dimensional. -/
instance : Module.Finite K (trivialRep K L) :=
  Module.Finite.equiv trivialEquiv.symm

/-- The trivial representation is simple: it is one-dimensional. -/
instance : IsSimpleModule (UniversalEnvelopingAlgebra K L) (trivialRep K L) := by
  have : Nontrivial (trivialRep K L) := trivialEquiv.symm.injective.nontrivial
  refine { toNontrivial := (Submodule.nontrivial_iff _).mpr inferInstance,
           eq_bot_or_eq_top := fun N => or_iff_not_imp_left.mpr fun hN => ?_ }
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  refine eq_top_iff.mpr fun y _ => ?_
  have hx0' : trivialVal x ≠ 0 := hx0
  have hy : y = (trivialVal y * (trivialVal x)⁻¹) • x := by
    change trivialMk L (trivialVal y) =
      (trivialVal y * (trivialVal x)⁻¹) • trivialMk L (trivialVal x)
    rw [smul_trivialMk_K, mul_assoc, inv_mul_cancel₀ hx0', mul_one]
  rw [hy]
  exact N.smul_of_tower_mem _ hx

section Tensor

variable (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L))

private theorem trivialMk_tmul (c : K) (m : M) :
    (trivialMk L c : trivialRep K L) ⊗ₜ[K] m = (trivialMk L 1 : trivialRep K L) ⊗ₜ[K] (c • m) := by
  rw [← smul_tmul, smul_trivialMk_K, mul_one]

/-- The `K`-linear identification `K ⊗ M → M`, `c ⊗ m ↦ c m`. -/
private noncomputable def tensorTrivialToSelf : trivialRep K L ⊗[K] M →ₗ[K] M :=
  (TensorProduct.lid K M).toLinearMap ∘ₗ (trivialEquiv (L := L)).toLinearMap.rTensor M

private theorem tensorTrivialToSelf_one_tmul (m : M) :
    tensorTrivialToSelf M ((trivialMk L 1 : trivialRep K L) ⊗ₜ[K] m) = m := by
  simp only [tensorTrivialToSelf, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.rTensor_tmul, trivialEquiv_apply, trivialVal_mk, lid_tmul, one_smul]

private theorem eq_one_tmul (t : trivialRep K L ⊗[K] M) :
    t = (trivialMk L 1 : trivialRep K L) ⊗ₜ[K] tensorTrivialToSelf M t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, tmul_zero]
  | tmul x m =>
    rw [← trivialMk_val x, trivialMk_tmul]
    simp only [tmul_smul, tensorTrivialToSelf, map_smul, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.rTensor_tmul, trivialEquiv_apply, trivialVal_mk, lid_tmul,
      one_smul]
  | add x y hx hy => rw [map_add, tmul_add, ← hx, ← hy]

private theorem tensorAction_one_tmul (a : UniversalEnvelopingAlgebra K L) (m : M) :
    Bialgebra.tensorAction K (trivialRep K L) M a ((trivialMk L 1 : trivialRep K L) ⊗ₜ[K] m) =
      (trivialMk L 1 : trivialRep K L) ⊗ₜ[K] (a • m) := by
  have h := Coalgebra.Repr.arbitrary K a
  conv_rhs => rw [← Coalgebra.sum_counit_smul h]
  simp only [Bialgebra.tensorAction, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← h.eq,
    map_sum, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
    LinearMap.sum_apply, AlgebraTensorModule.map_tmul, Algebra.lsmul_coe, smul_trivialMk,
    mul_one, Finset.sum_smul, tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trivialMk_tmul, counitAlgHom_apply, smul_assoc]

end Tensor

section Block

variable (θ : Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K L)))

private theorem primaryComponent_primaryProjection
    (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) :
    primaryComponent θ ((primaryProjection θ).obj M) = ⊤ :=
  eq_top_iff.mpr fun ⟨_, n, hn⟩ _ => ⟨n, fun z hz => Subtype.ext (hn z hz)⟩

private def primaryMk (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L))
    (hM : primaryComponent θ M = ⊤) (m : M) : (primaryProjection θ).obj M :=
  ⟨m, by rw [hM]; exact Submodule.mem_top⟩

/-- `M → P_θ(K ⊗ P_θ M)`, `m ↦ 1 ⊗ m`, for a module `M` equal to its `θ`-primary component. -/
private noncomputable def toTranslation (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L))
    (hM : primaryComponent θ M = ⊤) :
    M →ₗ[UniversalEnvelopingAlgebra K L] (translationFunctor θ θ (trivialRep K L)).obj M where
  toFun m := ⟨Bialgebra.TensorObj.equiv K _ _
      ((trivialMk L 1 : trivialRep K L) ⊗ₜ[K] primaryMk θ M hM m), by
    obtain ⟨n, hn⟩ : m ∈ primaryComponent θ M := by rw [hM]; exact Submodule.mem_top
    refine ⟨n, fun z hz => (tensorAction_one_tmul ((primaryProjection θ).obj M)
      (z : UniversalEnvelopingAlgebra K L) (primaryMk θ M hM m)).trans ?_⟩
    rw [show (z : UniversalEnvelopingAlgebra K L) • primaryMk θ M hM m = 0 from
      Subtype.ext (hn z hz), tmul_zero]
    rfl⟩
  map_add' x y := by
    apply Subtype.ext
    exact tmul_add (trivialMk L 1 : trivialRep K L) (primaryMk θ M hM x) (primaryMk θ M hM y)
  map_smul' a m := by
    apply Subtype.ext
    exact (tensorAction_one_tmul ((primaryProjection θ).obj M) a (primaryMk θ M hM m)).symm

private theorem toTranslation_bijective (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L))
    (hM : primaryComponent θ M = ⊤) : Function.Bijective (toTranslation θ M hM) := by
  refine ⟨fun m m' h => ?_, fun ⟨t, ht⟩ => ?_⟩
  · have := congrArg (fun x => (tensorTrivialToSelf _ x.1 : primaryComponent θ M).1) h
    change (tensorTrivialToSelf _ ((trivialMk L 1 : trivialRep K L) ⊗ₜ[K] primaryMk θ M hM m)).1 =
      (tensorTrivialToSelf _ ((trivialMk L 1 : trivialRep K L) ⊗ₜ[K] primaryMk θ M hM m')).1 at this
    rwa [tensorTrivialToSelf_one_tmul, tensorTrivialToSelf_one_tmul] at this
  · refine ⟨(tensorTrivialToSelf ((primaryProjection θ).obj M) t).1, Subtype.ext ?_⟩
    exact (eq_one_tmul _ t).symm

/-- `M ≅ P_θ(K ⊗ P_θ M)` for a module `M` equal to its `θ`-primary component. -/
private noncomputable def translationEquiv (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L))
    (hM : primaryComponent θ M = ⊤) :
    M ≃ₗ[UniversalEnvelopingAlgebra K L] (translationFunctor θ θ (trivialRep K L)).obj M :=
  LinearEquiv.ofBijective _ (toTranslation_bijective θ M hM)

/-- Category `O` is closed under `U(𝔤)`-linear isomorphisms. -/
private theorem categoryO_of_linearEquiv (𝔥 𝔟 : LieSubalgebra K L)
    {M N : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)}
    (e : M ≃ₗ[UniversalEnvelopingAlgebra K L] N) (hM : categoryO 𝔥 𝔟 M) : categoryO 𝔥 𝔟 N := by
  obtain ⟨hfin, hwt, hloc⟩ := hM
  let e' : M ≃ₗ[K] N := e.restrictScalars K
  refine ⟨Module.Finite.equiv e, ?_, fun n => ?_⟩
  · refine eq_top_iff.mpr fun n _ => ?_
    unfold IsWeightModule at hwt
    have hn := Submodule.mem_map_of_mem (f := e'.toLinearMap)
      (hwt.symm ▸ Submodule.mem_top (x := e.symm n))
    rw [Submodule.map_span] at hn
    rw [← e.apply_symm_apply n]
    refine Submodule.span_mono ?_ hn
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨μ, hμ⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨μ, fun h => by
      change _ • e x = _ • e x
      rw [← e.map_smul, hμ h, ← LinearEquiv.restrictScalars_apply (R := K), map_smul]; rfl⟩
  · obtain ⟨V, hV, hfd, hst⟩ := hloc (e.symm n)
    refine ⟨V.map e'.toLinearMap, ⟨e.symm n, hV, by
      simp only [LinearEquiv.restrictScalars_toLinearMap, LinearMap.coe_restrictScalars,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, e']⟩, inferInstance, ?_⟩
    rintro x hx _ ⟨v, hv, rfl⟩
    exact ⟨_, hst x hx v hv, by
      simp only [LinearEquiv.restrictScalars_toLinearMap, ι_apply, LinearMap.coe_restrictScalars,
        map_smul, LinearEquiv.coe_coe, e']⟩

/-- `T_θ^θ = P_θ(K ⊗ P_θ -)` maps the block `O_θ` to itself. -/
theorem translationFunctor_trivialRep_mem (𝔥 𝔟 : LieSubalgebra K L)
    (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) (hM : categoryOBlock 𝔥 𝔟 θ M) :
    categoryOBlock 𝔥 𝔟 θ ((translationFunctor θ θ (trivialRep K L)).obj M) :=
  ⟨categoryO_of_linearEquiv 𝔥 𝔟 (translationEquiv θ M hM.2) hM.1,
    primaryComponent_primaryProjection θ _⟩

/-- On the block `O_θ`, translation `T_θ^θ` by the trivial representation is the identity. -/
private noncomputable def blockTranslationIso (𝔥 𝔟 : LieSubalgebra K L) :
    𝟭 _ ≅ blockTranslationFunctor 𝔥 𝔟 θ θ (trivialRep K L)
      (translationFunctor_trivialRep_mem θ 𝔥 𝔟) :=
  NatIso.ofComponents
    (fun M => ObjectProperty.isoMk _ (translationEquiv θ M.obj M.property.2).toModuleIso)
    fun _ => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

end Block

variable (K L) in
/-- The ideal `θ₀ = Z ∩ ker ε` of the centre: the kernel of the central character of the trivial
representation, which cuts out the principal block `O_0`. -/
noncomputable def principalIdeal : Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :=
  RingHom.ker ((counitAlgHom K L).comp (Subalgebra.center K _).val)

/-- Nondegenerate translation: the principal block `O_0` contains the trivial representation `K`
(so it is not the zero category), and on `O_0` the translation functor `T_0^0 = P_0(K ⊗ P_0 -)`
by `K` is isomorphic to the identity.
Catalogue: qt-con-translation-functor-across-a-wall. -/
theorem blockTranslationFunctor_trivialRep_principal (𝔥 𝔟 : LieSubalgebra K L) :
    categoryOBlock 𝔥 𝔟 (principalIdeal K L) (trivialRep K L) ∧
      Nonempty (blockTranslationFunctor 𝔥 𝔟 (principalIdeal K L) (principalIdeal K L)
        (trivialRep K L) (translationFunctor_trivialRep_mem _ 𝔥 𝔟) ≅ 𝟭 _) := by
  refine ⟨⟨⟨Module.Finite.of_restrictScalars_finite K _ _, ?_, fun _ =>
    ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ _ _ => Submodule.mem_top⟩⟩, ?_⟩,
    ⟨(blockTranslationIso _ 𝔥 𝔟).symm⟩⟩
  · refine eq_top_iff.mpr fun x _ => Submodule.subset_span (Set.mem_iUnion.mpr ⟨0, fun h => ?_⟩)
    rw [← trivialMk_val x, smul_trivialMk, LinearMap.zero_apply, zero_smul]
    simp only [counitAlgHom, ι_apply, lift_ι_apply', LieHom.coe_zero, Pi.zero_apply, zero_mul]
    rfl
  · refine eq_top_iff.mpr fun x _ => ⟨1, fun z hz => ?_⟩
    rw [pow_one] at hz
    rw [← trivialMk_val x, smul_trivialMk]
    rw [show counitAlgHom K L (z : UniversalEnvelopingAlgebra K L) = 0 from RingHom.mem_ker.mp hz,
      zero_mul]
    rfl

section Bot

/-- Over `𝔥 = 𝔟 = 0` and `θ = 0`, every finitely generated module lies in the block `O_0`. -/
private theorem categoryOBlock_bot_of_finite (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L))
    [Module.Finite (UniversalEnvelopingAlgebra K L) M] :
    categoryOBlock (⊥ : LieSubalgebra K L) ⊥ ⊥ M := by
  refine ⟨⟨inferInstance, ?_, fun m => ⟨K ∙ m, Submodule.mem_span_singleton_self m, inferInstance,
    fun y hy v hv => ?_⟩⟩, eq_top_iff.mpr fun m _ => ⟨1, fun z hz => ?_⟩⟩
  · refine eq_top_iff.mpr fun m _ => Submodule.subset_span (Set.mem_iUnion.mpr ⟨0, fun h => ?_⟩)
    rw [(LieSubalgebra.mem_bot (h : L)).mp h.2, map_zero, zero_smul, LinearMap.zero_apply,
      zero_smul]
  · rw [(LieSubalgebra.mem_bot y).mp hy, map_zero, zero_smul]
    exact zero_mem _
  · rw [pow_one, Ideal.mem_bot] at hz
    rw [hz, ZeroMemClass.coe_zero, zero_smul]

end Bot

end Trivial

section Zero

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]

/-- The block `O_θ` contains the zero module, so complexes concentrated in one degree exist in it.
Catalogue: qt-con-translation-functor-i-and-its-cone-i. -/
instance (𝔥 𝔟 : LieSubalgebra K L)
    (θ : Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K L))) :
    (categoryOBlock.{u, v, w} 𝔥 𝔟 θ).ContainsZero where
  exists_zero := ⟨ModuleCat.of _ PUnit, ModuleCat.isZero_of_subsingleton _,
    ⟨⟨inferInstance, Subsingleton.elim _ _, fun _ =>
      ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ _ _ => Submodule.mem_top⟩⟩,
      Subsingleton.elim _ _⟩⟩

end Zero

namespace WallCrossing

section General

variable {K : Type u} [Field K] {L : Type u} [LieRing L] [LieAlgebra K L]
  {𝔥 𝔟 : LieSubalgebra K L}
  {θ θw : Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K L))}
  (X : WallCrossing.{u} 𝔥 𝔟 θ θw)

/-- The Verma pin makes `θw` the central character of `μ`: the Verma module `M(μ)` of the wall
weight is `θw`-primary (it is `T_on M(λ)`, a `θw`-primary component).
Catalogue: qt-con-translation-functor-across-a-wall. -/
theorem wallVerma_primary :
    primaryComponent θw (vermaModuleOfWeight 𝔥 𝔟 X.le_borel X.wallWeight) = ⊤ := by
  obtain ⟨e⟩ := X.translation_verma
  refine eq_top_iff.mpr fun m _ => ?_
  obtain ⟨n, hn⟩ : e.inv m ∈ primaryComponent θw ((translationFunctor θ θw X.toWallModule).obj
      (ModuleCat.of _ (vermaModuleOfWeight 𝔥 𝔟 X.le_borel X.weight))) := by
    exact eq_top_iff.mp (primaryComponent_primaryProjection θw ((primaryProjection θ ⋙
      Bialgebra.tensoringFunctor K X.toWallModule).obj _)) Submodule.mem_top
  refine ⟨n, fun z hz => ?_⟩
  rw [← e.inv_hom_id_apply m, ← map_smul, hn z hz, map_zero]

end General

section Killing

open LieAlgebra.IsKilling

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L] {b : (rootSystem H).Base}
  {θ θw : Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K L))}
  (X : WallCrossing.{u} H (standardParabolic H b ∅) θ θw) {i : b.support} (hX : X.IsWall b i)

include hX in
/-- At a wall, `O_θ` is the block of the single central character of `λ`: a central element outside
`θ` acts injectively on every module of `O_θ`, in particular on `M(λ)` (so the annihilator of
`M(λ)` in the centre lies in `θ`, and with `verma_mem`, `θ = ker χ_λ`). This fails at `θ = ⊥`,
where `O_⊥` is all of `O` and a nonzero central element (the Casimir minus its value on `M(λ)`)
kills `M(λ)`.
Catalogue: qt-con-translation-functor-across-a-wall. -/
theorem smul_injective_of_notMem (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L))
    (hM : categoryOBlock H (standardParabolic H b ∅) θ M)
    {z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)} (hz : z ∉ θ) :
    Function.Injective fun m : M => (z : UniversalEnvelopingAlgebra K L) • m := by
  intro m m' h
  have h0 : (z : UniversalEnvelopingAlgebra K L) • (m - m') = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact h
  obtain ⟨n, hn⟩ : m - m' ∈ primaryComponent θ M := by rw [hM.2]; exact Submodule.mem_top
  obtain ⟨y, t, ht, hyt⟩ := hX.1.exists_inv hz
  obtain ⟨s, hs, c, hc, hsc⟩ := Ideal.isCoprime_iff_exists.mp
    (((Ideal.isCoprime_iff_exists (I := θ) (J := Ideal.span {z})).mpr
      ⟨t, ht, y * z, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self z),
        by rw [add_comm]; exact hyt⟩).pow_left (m := n))
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hc
  rw [← sub_eq_zero, ← one_smul (UniversalEnvelopingAlgebra K L) (m - m'),
    show (1 : UniversalEnvelopingAlgebra K L) = ((s + d * z : Subalgebra.center K _) : _) by
      rw [hsc]; rfl]
  rw [Subalgebra.coe_add, Subalgebra.coe_mul, add_smul, mul_smul, h0, smul_zero, add_zero,
    hn s hs]

include hX in
/-- Exclusion: across a wall, `μ ≠ λ` (the identity crossing `θw = θ`, `μ = λ`, `V = W = K` is
not a wall crossing): `s_i` fixes `μ` but not the regular weight `λ`.
Catalogue: qt-con-translation-functor-across-a-wall. -/
theorem weight_ne_wallWeight : X.weight ≠ X.wallWeight := by
  intro h
  have hs := hX.2.2.1 _ (h ▸ (hX.2.2.2.2 _).mpr (Or.inr rfl))
  have hα := congrArg (· • (rootSystem H).root i) hs
  rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    RootPairing.reflection_apply_self, one_smul] at hα
  refine (rootSystem H).ne_zero i ?_
  have h2 : (2 : K) • (rootSystem H).root i = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← hα]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

include hX in
/-- At a wall, `λ` is regular dominant for the dot action: `⟨λ + ρ, α_j^∨⟩` is a positive integer
for every simple root `α_j` (a pairing `0` would make `s_j` fix `λ` under the dot action). This
fails without the dominance conjunct of `IsWall`: for `𝔰𝔩_3` the regular weight `s_1 s_2 · 0` has
a negative pairing.
Catalogue: qt-con-translation-functor-across-a-wall. -/
theorem weight_add_rho_pairing_pos (j : b.support) :
    ∃ n : ℕ, (rootSystem H).toLinearMap (X.weight + b.rho) ((rootSystem H).coroot j) = n + 1 := by
  obtain ⟨n, hn⟩ := hX.2.2.2.1 j j.2
  rcases n with _ | n
  · exfalso
    have hfix : b.dotAction (RootPairing.weylGroup.ofIdx (rootSystem H) j) X.weight = X.weight := by
      change RootPairing.weylGroup.ofIdx (rootSystem H) j • (X.weight + b.rho) - b.rho = _
      rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
        RootPairing.reflection_apply, show (rootSystem H).coroot' j (X.weight + b.rho) = 0 from hn.trans Nat.cast_zero,
        zero_smul, sub_zero, add_sub_cancel_right]
    have hα := congrArg (· • (rootSystem H).root j) (hX.2.2.1 _ hfix)
    rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      RootPairing.reflection_apply_self, one_smul] at hα
    refine (rootSystem H).ne_zero j ?_
    have h2 : (2 : K) • (rootSystem H).root j = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hα]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · exact ⟨n, hn.trans (Nat.cast_succ n)⟩

/-- Characterisation 2 for `σ'_i`: on the complex `M[0]` concentrated in degree `0`, the
differential of `σ'_i(M[0])` from degree `-1` to `0`, through `inl` and `inr`, is the counit
`Θ_i M → M` of `T_off ⊣ T_on` (transported along `M[0]⁰ ≅ M`), so `σ'_i(M[0])` is the two-term
complex `Θ_i M → M`.
Catalogue: qt-con-translation-functor-i-and-its-cone-i. -/
theorem cone_single_d (M : (categoryOBlock H (standardParabolic H b ∅) θ).FullSubcategory) :
    (CochainComplex.mappingCone.inl ((NatTrans.mapHomologicalComplex (X.counit hX) _).app
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M))).v 0 (-1) (by norm_num) ≫
        ((X.cone hX).obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)).d (-1) 0 =
      (X.functor hX).map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom ≫
        X.adjunction.counit.app M ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv ≫
            (CochainComplex.mappingCone.inr ((NatTrans.mapHomologicalComplex (X.counit hX) _).app
              ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M))).f 0 := by
  refine (CochainComplex.mappingCone.inl_v_d _ 0 (-1) 1 (by norm_num) (by norm_num)).trans ?_
  simp only [Functor.mapHomologicalComplex_obj_d, HomologicalComplex.single_obj_d,
    Functor.map_zero]
  refine (congrArg (_ - ·) (zero_comp : (0 : _ ⟶ _) ≫ _ = 0)).trans ?_
  rw [sub_zero]
  have key : (X.counit hX).app (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M).X 0) =
      (X.functor hX).map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom ≫
        X.adjunction.counit.app M ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv :=
    ((Iso.eq_comp_inv _).mpr (X.adjunction.counit.naturality _).symm).trans
      (Category.assoc _ _ _)
  exact (congrArg (· ≫ _) key).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

/-- `Θ_i = T_off ∘ T_on` is self-adjoint, since `T_on` and `T_off` are biadjoint.
Catalogue: qt-con-translation-functor-i-and-its-cone-i. -/
theorem functor_selfAdjoint : Nonempty (X.functor hX ⊣ X.functor hX) :=
  ⟨X.adjunction'.comp X.adjunction⟩

/-- The differential of `σ'_i(C)` from degree `-1` to `0` on `Θ_i C⁰` is the counit of
`T_off ⊣ T_on` at `C⁰` (into `C⁰`) minus `Θ_i(d⁰)`.
Catalogue: qt-con-translation-functor-i-and-its-cone-i. -/
theorem cone_inl_d
    (C : CochainComplex (categoryOBlock H (standardParabolic H b ∅) θ).FullSubcategory ℤ) :
    (CochainComplex.mappingCone.inl
        ((NatTrans.mapHomologicalComplex (X.counit hX) _).app C)).v 0 (-1) (by norm_num) ≫
        ((X.cone hX).obj C).d (-1) 0 =
      (X.counit hX).app (C.X 0) ≫ (CochainComplex.mappingCone.inr
          ((NatTrans.mapHomologicalComplex (X.counit hX) _).app C)).f 0 -
        (X.functor hX).map (C.d 0 1) ≫ (CochainComplex.mappingCone.inl
          ((NatTrans.mapHomologicalComplex (X.counit hX) _).app C)).v 1 0 (by norm_num) :=
  CochainComplex.mappingCone.inl_v_d _ 0 (-1) 1 (by norm_num) (by norm_num)

end Killing

end WallCrossing

section Zuckerman

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]

/-- Degenerate parabolic `𝔭 = 0`: every vector is locally finite, so `Γ_0 → Id` is onto.
Catalogue: qt-con-zuckerman-functor-i-and-its-cone-i. -/
theorem zuckermanInclusion_bot_surjective (M : ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) :
    Function.Surjective ((zuckermanInclusion (⊥ : LieSubalgebra K L)).app M).hom := by
  intro m
  have hall : ∀ x : M, IsFiniteVector (⊥ : LieSubalgebra K L) x := fun x =>
    ⟨K ∙ x, Submodule.mem_span_singleton_self x, inferInstance, fun y hy v _ => by
      rw [(LieSubalgebra.mem_bot y).mp hy, map_zero, zero_smul]
      exact zero_mem _⟩
  have hm : m ∈ finitePart M (⊥ : LieSubalgebra K L) := by
    refine le_sSup (a := ⊤) (s := {N : Submodule (UniversalEnvelopingAlgebra K L) M |
      ∀ m ∈ N, IsFiniteVector (⊥ : LieSubalgebra K L) m}) ?_ (Submodule.mem_top (x := m))
    rw [Set.mem_ofPred_eq]
    exact fun x _ => hall x
  exact ⟨⟨m, hm⟩, rfl⟩

/-- `Γ_𝔭 → Id` is injective: it is the inclusion of a submodule.
Catalogue: qt-con-zuckerman-functor-i-and-its-cone-i. -/
theorem zuckermanInclusion_injective (𝔭 : LieSubalgebra K L)
    (M : ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) :
    Function.Injective ((zuckermanInclusion 𝔭).app M).hom :=
  Subtype.val_injective

end Zuckerman

section Degenerate

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Degenerate wall crossing: the abelian Lie algebra `ℚ` with `𝔥 = 𝔟 = 0`, `θ = θw = 0` (so the
block `O_0` is all of `O`), weights `λ = μ = 0`, and `V = W = ℚ` the trivial representation:
`T_on = T_off = P_0(ℚ ⊗ P_0 -)` is the identity, self-biadjoint, and sends `M(0)` to itself. It
shows the fields are jointly satisfiable; it is not the source's crossing from a regular block
onto a wall (Bernstein–Gelfand).
Catalogue: qt-con-translation-functor-across-a-wall. -/
noncomputable def wallCrossing_bot_degenerate :
    WallCrossing.{0} (⊥ : LieSubalgebra ℚ ℚ) ⊥ ⊥ ⊥ where
  le_borel := le_rfl
  weight := 0
  wallWeight := 0
  toWallModule := trivialRep ℚ ℚ
  ofWallModule := trivialRep ℚ ℚ
  finiteDimensional_toWallModule := inferInstance
  finiteDimensional_ofWallModule := inferInstance
  isSimpleModule_toWallModule := inferInstance
  isSimpleModule_ofWallModule := inferInstance
  verma_mem := categoryOBlock_bot_of_finite _
  toWall_mem := translationFunctor_trivialRep_mem ⊥ ⊥ ⊥
  ofWall_mem := translationFunctor_trivialRep_mem ⊥ ⊥ ⊥
  translation_verma := ⟨(translationEquiv ⊥ _ (categoryOBlock_bot_of_finite _).2).toModuleIso.symm⟩
  adjunction := ((Adjunction.id).ofNatIsoLeft (blockTranslationIso ⊥ ⊥ ⊥)).ofNatIsoRight
    (blockTranslationIso ⊥ ⊥ ⊥)
  adjunction' := ((Adjunction.id).ofNatIsoLeft (blockTranslationIso ⊥ ⊥ ⊥)).ofNatIsoRight
    (blockTranslationIso ⊥ ⊥ ⊥)

/-- On the degenerate crossing, `Θ → Id` (the counit of `T_off ⊣ T_on`, which is what
`WallCrossing.counit` is at a wall) is an isomorphism at every object, since `T_on ≅ Id`: its cone
is objectwise contractible, and the counit is not the zero transformation.
Catalogue: qt-con-translation-functor-i-and-its-cone-i. -/
theorem wallCrossing_bot_degenerate_counit_isIso
    (M : (categoryOBlock (⊥ : LieSubalgebra ℚ ℚ) ⊥ ⊥).FullSubcategory) :
    IsIso (wallCrossing_bot_degenerate.adjunction.counit.app M) := by
  have := @Adjunction.counit_isIso_of_R_fully_faithful _ _ _ _ _ _
    wallCrossing_bot_degenerate.adjunction (Functor.Full.of_iso (blockTranslationIso ⊥ ⊥ ⊥))
    (Functor.Faithful.of_iso (blockTranslationIso ⊥ ⊥ ⊥))
  infer_instance

end Degenerate

end UniversalEnvelopingAlgebra

namespace CategoryTheory.TangleAliasSanity

/-- Stable homotopy is a congruence on `Mod-R`: an equivalence relation on each hom-set,
compatible with composition on both sides. -/
theorem stableHomRel_isCongruence (R : Type u) [Ring R] :
    Congruence (ModuleCat.stableHomRel.{v} R) where
  equivalence :=
    { refl := fun _ =>
        ⟨ModuleCat.of Rᵐᵒᵖ PUnit.{v + 1}, inferInstanceAs (Module.Projective Rᵐᵒᵖ PUnit), 0, 0,
          by simp⟩
      symm := fun ⟨P, hP, a, b, h⟩ => ⟨P, hP, a, -b, by
        rw [Preadditive.comp_neg, ← h, neg_sub]⟩
      trans := fun {f g k} ⟨P, hP, a, b, h⟩ ⟨Q, hQ, c, d, h'⟩ =>
        ⟨ModuleCat.of Rᵐᵒᵖ (P × Q), inferInstanceAs (Module.Projective Rᵐᵒᵖ (P × Q)),
          ModuleCat.ofHom (a.hom.prod c.hom), ModuleCat.ofHom (b.hom.coprod d.hom), by
            rw [← sub_add_sub_cancel f g k, h, h']
            ext x
            simp⟩ }
  comp_left f := fun ⟨P, hP, a, b, h⟩ => ⟨P, hP, f ≫ a, b, by
    rw [← Preadditive.comp_sub, h, Category.assoc]⟩
  comp_right g := fun ⟨P, hP, a, b, h⟩ => ⟨P, hP, a, b ≫ g, by
    rw [← Preadditive.sub_comp, h, Category.assoc]⟩

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The quotient `B / A` is `B` when `A = ⊥`. -/
noncomputable def cokernelOfLEIso {X : C} (A B : Subobject X) (h : A ≤ B) (hA : A = ⊥) :
    cokernel (Subobject.ofLE A B h) ≅ (B : C) := by
  subst hA
  exact cokernelIsoOfEq (((isZero_zero C).of_iso Subobject.botCoeIsoZero).eq_of_src _ _) ≪≫
    cokernelZeroIsoTarget

/-- The subobject `⊤` of `X` is `X`. -/
noncomputable def topIso {X : C} (B : Subobject X) (hB : B = ⊤) : (B : C) ≅ X := by
  subst hB
  exact asIso (⊤ : Subobject X).arrow

/-- A step with simple quotient is strict. -/
theorem ne_of_simple {X : C} {A B : Subobject X} (h : A ≤ B)
    (hs : Simple (cokernel (Subobject.ofLE A B h))) : A ≠ B := by
  rintro rfl
  have : Epi (Subobject.ofLE A A h) := by rw [Subobject.ofLE_refl]; infer_instance
  exact @Simple.not_isZero _ _ _ _ hs (isZero_cokernel_of_epi _)

/-- A factor whose lower end is `⊥` and upper end `⊤` is `X`. -/
noncomputable def factorIso {X : C} (s : JordanHolderSeries X) (i : Fin s.length)
    (h0 : s.toFun i.castSucc = ⊥) (h1 : s.toFun i.succ = ⊤) : s.factor i ≅ X :=
  cokernelOfLEIso _ _ _ h0 ≪≫ topIso _ h1

/-- The series `0 ⊂ X` of a simple object. -/
noncomputable def singleSeries (X : C) [Simple X] : JordanHolderSeries X where
  length := 1
  toFun := ![⊥, ⊤]
  step i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change ∃ h : (⊥ : Subobject X) ≤ ⊤, Simple (cokernel (Subobject.ofLE ⊥ ⊤ h))
    exact ⟨bot_le, Simple.of_iso (cokernelOfLEIso ⊥ ⊤ bot_le rfl ≪≫ topIso ⊤ rfl)⟩
  head_eq_bot := rfl
  last_eq_top := rfl

/-- Every Jordan–Hölder series of a simple object is `0 ⊂ X`, of length `1`. -/
theorem length_eq_one_of_simple {X : C} [Simple X] (s : JordanHolderSeries X) :
    s.length = 1 := by
  rcases s with ⟨⟨n, f, step⟩, hh, hl⟩
  change f 0 = ⊥ at hh
  change f (Fin.last n) = ⊤ at hl
  have hlt : ∀ i : Fin n, f i.castSucc < f i.succ := fun i => by
    obtain ⟨h, hs⟩ := step i
    exact lt_of_le_of_ne h (ne_of_simple h hs)
  change n = 1
  match n, f, hlt, hh, hl with
  | 0, f, _, hh, hl => exact absurd (hh.symm.trans hl) bot_ne_top
  | 1, _, _, _, _ => rfl
  | m + 2, f, hlt, hh, _ =>
    have h01 : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ := hlt ⟨0, by omega⟩
    have h12 : f ⟨1, by omega⟩ < f ⟨2, by omega⟩ := hlt ⟨1, by omega⟩
    have h1 : f ⟨1, by omega⟩ = ⊤ :=
      (eq_bot_or_eq_top _).resolve_left (ne_of_gt (lt_of_eq_of_lt hh.symm h01))
    exact absurd (h1 ▸ h12) not_top_lt

/-- Every factor of a series of a simple object `X` is `X`. -/
theorem factor_iso_of_simple {X : C} [Simple X] (s : JordanHolderSeries X) (i : Fin s.length) :
    Nonempty (s.factor i ≅ X) := by
  have hl := length_eq_one_of_simple s
  have hc : i.castSucc = 0 := Fin.ext (by simp; omega)
  have hs : i.succ = Fin.last s.length := Fin.ext (by simp; omega)
  exact ⟨factorIso s i (hc ▸ s.head_eq_bot) (hs ▸ s.last_eq_top)⟩

/-- The representative of a simple isomorphism class is simple. -/
theorem simple_out {c : _root_.Quotient (isIsomorphicSetoid C)} (hc : c ∈ simpleIsoClasses C) :
    Simple c.out := by
  obtain ⟨X, hX, rfl⟩ := hc
  exact Simple.of_iso (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) X).some

end Abelian

/-- Agreement with `ModuleCat.stableHomRel`, `StableModuleCat` and `StableModuleCat.quotient`:
stable homotopy is a congruence, and two maps `f g : M ⟶ N` of modules become equal in the
stable module category exactly when `f - g` factors through a projective module. This is the
source's stable category: the quotient of the module category by the maps that factor through
a projective module.
Catalogue: qt-con-stable-module-category. -/
theorem stableHomRel_agreement (R : Type u) [Ring R] :
    Congruence (ModuleCat.stableHomRel.{v} R) ∧
      ∀ {M N : ModuleCat.{v} Rᵐᵒᵖ} (f g : M ⟶ N),
        ((StableModuleCat.quotient.{v} R).map f = (StableModuleCat.quotient.{v} R).map g ↔
          ∃ (P : ModuleCat.{v} Rᵐᵒᵖ) (_ : Module.Projective Rᵐᵒᵖ P) (a : M ⟶ P) (b : P ⟶ N),
            f - g = a ≫ b) := by
  have := stableHomRel_isCongruence.{u, v} R
  exact ⟨this, fun f g => CategoryTheory.Quotient.functor_map_eq_iff _ f g⟩

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Agreement with `SimpleGrothendieckGroup`, `JordanHolderSeries.grothendieckClass` and
`SimpleGrothendieckGroup.of`: the class of a simple object `S` in the Grothendieck group is the
generator `[S]` of the free abelian group on the isomorphism classes of simple objects, which is
the Grothendieck group of a category of finite-length objects (such as `Hkn-mod`).
Catalogue: qt-def-grothendieck-group-3. -/
theorem simpleGrothendieckGroup_of_simple (S : C) [Simple S] :
    SimpleGrothendieckGroup.of S =
      (Finsupp.single ⟨_root_.Quotient.mk _ S, S, ‹_›, rfl⟩ 1 : SimpleGrothendieckGroup C) := by
  have hn : Nonempty (JordanHolderSeries S) := ⟨singleSeries S⟩
  rw [SimpleGrothendieckGroup.of, dif_pos hn, JordanHolderSeries.grothendieckClass]
  have h : ∀ i : Fin hn.some.length,
      (Finsupp.single ⟨_root_.Quotient.mk _ (hn.some.factor i), hn.some.factor i,
        Exists.snd (hn.some.step i), rfl⟩ 1 : SimpleGrothendieckGroup C) =
      Finsupp.single ⟨_root_.Quotient.mk _ S, S, ‹_›, rfl⟩ 1 := fun i => by
    congr 2
    exact _root_.Quotient.sound (factor_iso_of_simple hn.some i)
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    length_eq_one_of_simple, one_smul]

end Abelian

end CategoryTheory.TangleAliasSanity
