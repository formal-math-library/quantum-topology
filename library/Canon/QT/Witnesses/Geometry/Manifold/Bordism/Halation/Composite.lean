import Canon.Geometry.Manifold.Bordism.Halation.Composite
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

open Set Manifold CategoryTheory Module SmoothManifoldCat TopologicalSpace
open scoped ContDiff

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.Bordism.Halation.Composite

variable {E E' F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The restriction of a map with derivative `g'` to an open subset has derivative `g'`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem hasMFDerivAt_opens_comp {U : Opens E} {g : E → E'} {g' : E →L[ℝ] E'} (x : U)
    (hg : HasFDerivAt g g' (x : E)) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') (fun p : U => g p) x g' := by
  refine ⟨hg.continuousAt.comp continuous_subtype_val.continuousAt, ?_⟩
  have hx : (x : E) ∈ ((chartAt E (x : E)).subtypeRestr ⟨x⟩).target := by
    simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] using
      (chartAt E (x : E)).map_subtype_source (hs := ⟨x⟩) (mem_chart_source E (x : E))
  have h₁ : (extChartAt 𝓘(ℝ, E) x) x = (x : E) := by
    simp only [extChartAt, OpenPartialHomeomorph.extend, Opens.chartAt_eq, chartAt_self_eq,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialHomeomorph, OpenPartialHomeomorph.subtypeRestr_coe,
      OpenPartialHomeomorph.refl_apply, domRestrict_apply, id_eq]
  rw [h₁, modelWithCornersSelf_coe, range_id]
  refine HasFDerivAt.hasFDerivWithinAt ?_
  refine hg.congr_of_eventuallyEq ?_
  have ho : IsOpen ((chartAt E (x : E)).subtypeRestr ⟨x⟩).target :=
    ((chartAt E (x : E)).subtypeRestr ⟨x⟩).open_target
  filter_upwards [ho.mem_nhds hx] with y hy
  have := (chartAt E (x : E)).subtypeRestr_symm_apply ⟨x⟩ hy
  simp only [writtenInExtChartAt, extChartAt, Opens.chartAt_eq, chartAt_self_eq] at this ⊢
  simp only [Function.comp_apply, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, id_eq] at this
  exact congrArg g this

/-- A translation of a vector space is a chart of its maximal atlas.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem translate_mem_maximalAtlas (c : E') :
    (Homeomorph.addRight c).toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℝ, E') ∞ E' := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · have : ContDiff ℝ ∞ (fun y : E' => y + c) := by fun_prop
    simpa only [Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_addRight,
      Homeomorph.toOpenPartialHomeomorph_source, contMDiffOn_iff_contDiffOn,
      contDiffOn_univ] using this
  · have : ContDiff ℝ ∞ (fun y : E' => y + -c) := by fun_prop
    simpa only [Homeomorph.addRight, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      Homeomorph.homeomorph_mk_coe_symm, Equiv.addRight_symm, Equiv.coe_addRight,
      Homeomorph.toOpenPartialHomeomorph_target, contMDiffOn_iff_contDiffOn, contDiffOn_univ]
      using this

/-- An affine map `x ↦ e (x, 0) + c` on an open subset is a smooth embedding.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem isSmoothEmbedding_opens_affine (U : Opens E) (e : (E × F) ≃L[ℝ] E') (c : E') :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (fun p : U => e ((p : E), (0 : F)) + c) := by
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩, ?_⟩
  · apply IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop) e (chartAt E x)
      (Homeomorph.addRight (-c)).toOpenPartialHomeomorph (mem_chart_source E x)
      (by simp only [Homeomorph.toOpenPartialHomeomorph_source, mem_univ])
      (IsManifold.chart_mem_maximalAtlas x) (translate_mem_maximalAtlas (-c))
    intro y hy
    have hy' : y ∈ ((chartAt E (x : E)).subtypeRestr ⟨x⟩).target := by
      simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
        preimage_id_eq, modelWithCornersSelf_coe, range_id, inter_univ, id_eq] at hy
      rwa [Opens.chartAt_eq] at hy
    have := (chartAt E (x : E)).subtypeRestr_symm_apply ⟨x⟩ hy'
    simp only [Function.comp_apply, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, chartAt_self_eq] at this
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
      PartialEquiv.coe_trans]
    change e ((((chartAt E x).symm y : U) : E), 0) + c + -c = e (y, 0)
    rw [Opens.chartAt_eq, chartAt_self_eq, this, add_neg_cancel_right]
  · exact (Homeomorph.addRight c).isEmbedding.comp (e.toHomeomorph.isEmbedding.comp
      ((isEmbedding_prodMkLeft (0 : F)).comp Topology.IsEmbedding.subtypeVal))

/-- An affine map `x ↦ e (x, 0) + c` is a smooth embedding.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem isSmoothEmbedding_affine (e : (E × F) ≃L[ℝ] E') (c : E') :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (fun p : E => e (p, (0 : F)) + c) := by
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩, ?_⟩
  · apply IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop) e (chartAt E x)
      (Homeomorph.addRight (-c)).toOpenPartialHomeomorph (mem_chart_source E x)
      (by simp only [Homeomorph.toOpenPartialHomeomorph_source, mem_univ])
      (IsManifold.chart_mem_maximalAtlas x) (translate_mem_maximalAtlas (-c))
    intro y _
    simp only [OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_apply,
      Homeomorph.coe_addRight, chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, CompTriple.comp_eq, Function.comp_apply,
      add_neg_cancel_right]
  · exact (Homeomorph.addRight c).isEmbedding.comp (e.toHomeomorph.isEmbedding.comp
      (isEmbedding_prodMkLeft (0 : F)))

/-- The `mfderiv` of an affine map `x ↦ e (x, 0) + c` on an open subset.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem mfderiv_opens_affine (U : Opens E) (e : (E × F) ≃L[ℝ] E') (c : E') (x : U) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun p : U => e ((p : E), (0 : F)) + c) x v = e (v, 0) := by
  have hg : HasFDerivAt (fun y : E => e (y, (0 : F)) + c)
      ((e : E × F →L[ℝ] E').comp (ContinuousLinearMap.inl ℝ E F)) (x : E) :=
    ((e : E × F →L[ℝ] E').hasFDerivAt.comp _
      (hasFDerivAt_prodMk_left (x : E) (0 : F))).add_const c
  rw [(hasMFDerivAt_opens_comp x hg).mfderiv]
  rfl

/-- The velocity at `0` of the line `t ↦ t • u + c` is `u`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem mfderiv_line (u c : E') :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (fun t : ℝ => t • u + c) 0 (1 : ℝ) = u := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (fun t : ℝ => t • u + c) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight u) :=
    (((hasFDerivAt_id (0 : ℝ)).smul_const u).add_const c).hasMFDerivAt
  rw [h.mfderiv]
  exact one_smul ℝ u

/-- A real vector space as a smooth manifold.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
abbrev vecCat (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    SmoothManifoldCat where
  E := E
  H := E
  I := 𝓘(ℝ, E)
  M := E

/-- A constant vector along a continuous map into a vector space is a continuous section.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem continuous_constVector {X : Type} [TopologicalSpace X] {f : X → E'} (hf : Continuous f)
    (v : E') : Continuous (fun x => (⟨f x, v⟩ : TangentBundle 𝓘(ℝ, E') E')) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E')).symm.continuous.comp
    (hf.prodMk continuous_const)

variable {X : SmoothManifoldCat} [FiniteDimensional ℝ E']

/-- The constant frame `w` is a basis of every normal space of `e`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def IsNormalFrame {Y : SmoothManifoldCat} (e : InteriorEmbedding X Y) {k : ℕ} (w : Fin k → Y.E) :
    Prop :=
  ∀ x, LinearIndependent ℝ (fun i => (Submodule.Quotient.mk (w i) : e.normalSpace x)) ∧
    ⊤ ≤ Submodule.span ℝ (range fun i => (Submodule.Quotient.mk (w i) : e.normalSpace x))

/-- The constant frame `w` read in the normal spaces of `e`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def frameBasis {Y : SmoothManifoldCat} (e : InteriorEmbedding X Y) {k : ℕ} (hk : e.codim = k)
    (w : Fin k → Y.E) (hw : IsNormalFrame e w) (x : X.M) :
    Module.Basis (Fin e.codim) ℝ (e.normalSpace x) :=
  (Module.Basis.mk (hw x).1 (hw x).2).reindex (finCongr hk.symm)

/-- The vectors of `frameBasis` are the classes of the frame.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem frameBasis_apply {Y : SmoothManifoldCat} (e : InteriorEmbedding X Y) {k : ℕ}
    (hk : e.codim = k) (w : Fin k → Y.E) (hw : IsNormalFrame e w) (x : X.M) (i : Fin e.codim) :
    frameBasis e hk w hw x i = Submodule.Quotient.mk (w (finCongr hk i)) := by
  simp only [frameBasis, Basis.coe_reindex, Basis.coe_mk, finCongr_symm, Function.comp_apply,
    finCongr_apply]
  rfl

/-- The coorientation of `e` given by a constant frame `w`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def frameCoorientation (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : Fin k → E') (hw : IsNormalFrame e w) : e.Coorientation where
  orientation x := (frameBasis e hk w hw x).orientation
  exists_frame _ := ⟨univ, Filter.univ_mem, fun i x => ⟨e.toFun x, w (finCongr hk i)⟩,
    fun _ => continuous_constVector e.isSmoothEmbedding.contMDiff.continuous _,
    fun _ _ => rfl, fun x _ => ⟨_, frameBasis_apply e hk w hw x, rfl⟩⟩

/-- A frame complementary to the image of `de` is a normal frame.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem isNormalFrame_of {Y : SmoothManifoldCat} (e : InteriorEmbedding X Y) {k : ℕ}
    (w : Fin k → Y.E)
    (hli : ∀ x (c : Fin k → ℝ) (u : TangentSpace X.I x),
      @id Y.E (mfderiv X.I Y.I e.toFun x u) = ∑ i, c i • w i → c = 0)
    (hsp : ∀ x (v : Y.E), ∃ (c : Fin k → ℝ) (u : TangentSpace X.I x),
      v = @id Y.E (mfderiv X.I Y.I e.toFun x u) + ∑ i, c i • w i) :
    IsNormalFrame e w := by
  intro x
  let w' : Fin k → TangentSpace Y.I (e.toFun x) := w
  let p := LinearMap.range (mfderiv X.I Y.I e.toFun x).toLinearMap
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : p.mkQ (∑ i, g i • w' i) = 0 := by
      rw [map_sum]
      simpa only [map_smul, Submodule.mkQ_apply] using hg
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨u, hu⟩ := h0
    exact congrFun (hli x g u hu)
  · rintro q -
    induction q using Submodule.Quotient.induction_on with | _ v => ?_
    obtain ⟨c, u, hv⟩ := hsp x v
    have hq : (Submodule.Quotient.mk v : e.normalSpace x) = p.mkQ (∑ i, c i • w' i) := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine ⟨u, ?_⟩
      rw [hv]
      exact (add_sub_cancel_right (G := Y.E) _ _).symm
    rw [hq, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul, Submodule.mkQ_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [FiniteDimensional ℝ E'] in
/-- Every differential out of a zero-dimensional manifold vanishes.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem mfderiv_apply_of_subsingleton (Z : SmoothManifoldCat) [Subsingleton Z.E] (f : Z.M → E')
    (x : Z.M) (u : TangentSpace Z.I x) : @id E' (mfderiv Z.I 𝓘(ℝ, E') f x u) = 0 := by
  have : Subsingleton (TangentSpace Z.I x) := ‹Subsingleton Z.E›
  rw [Subsingleton.elim u 0, map_zero]
  rfl

local notation "E₀" => EuclideanSpace ℝ (Fin 0)

/-- `[0, 1]` as a manifold with boundary.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
abbrev intervalCat : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 1)
  H := EuclideanHalfSpace 1
  I := 𝓡∂ 1
  M := Icc (0 : ℝ) 1

/-- The whole of an interior embedding's boundaryless target, as a neighbourhood.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def topNbhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (i : InteriorEmbedding X (vecCat E)) : i.NbhdIndex :=
  ⟨⊤, subset_univ _,
    by simp only [Opens.coe_top, ModelWithCorners.interior_eq_univ, Std.le_refl]⟩

/-- The affine germ `x ↦ e (x, 0) + c` on the whole of `E`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def affineGerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : (E × F) ≃L[ℝ] E') (c : E') :
    InteriorEmbedding ((vecCat E).ofOpens ⊤) (vecCat E') :=
  ⟨fun p => e ((p : E), (0 : F)) + c, isSmoothEmbedding_opens_affine ⊤ e c,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The point `0 ∈ ℝ`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def pointLowEmb : InteriorEmbedding (vecCat E₀) (vecCat ℝ) :=
  ⟨fun p => ContinuousLinearEquiv.uniqueProd ℝ ℝ E₀ (p, (0 : ℝ)) + 0,
    isSmoothEmbedding_affine _ _, by simp only [ContinuousLinearEquiv.uniqueProd_apply,
      add_zero, range_const, ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- `[0, 1] ⊆ ℝ`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def intervalLowEmb : InteriorEmbedding intervalCat (vecCat ℝ) :=
  ⟨fun z => (z : ℝ), isSmoothEmbedding_subtypeVal_Icc, by simp only [Subtype.range_coe_subtype,
    mem_Icc, ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The point has codimension `1` in `ℝ`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem pointLowEmb_codim : pointLowEmb.codim = 1 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_self, finrank_euclideanSpace,
    Fintype.card_eq_zero, tsub_zero]

/-- `e₁` is a normal frame of the point in `ℝ`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem pointLow_frame : IsNormalFrame pointLowEmb ![(1 : ℝ)] := by
  refine isNormalFrame_of _ _ (fun x c u hu => ?_) (fun x v => ⟨![v], 0, ?_⟩)
  · rw [mfderiv_apply_of_subsingleton (vecCat E₀)] at hu
    ext i
    fin_cases i
    simpa only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Pi.zero_apply,
      Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one, smul_eq_mul, mul_one,
      Finset.sum_singleton] using hu.symm
  · rw [mfderiv_apply_of_subsingleton (vecCat E₀)]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Matrix.cons_val_fin_one, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_singleton, one_smul, zero_add]

/-- The point `0 ∈ ℝ`, cooriented by `e₁`, as a haloed `0`-manifold for codimension-one bordisms.
See more: Schommer-Pries, thesis (2D extended TQFT), p. 197, prose.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def point : CodimOneHaloedManifold 0 where
  X := vecCat E₀
  finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_eq_zero]
  boundaryless := inferInstance
  halo := ⟨vecCat ℝ, pointLowEmb, by simp only [InteriorEmbedding.dim, finrank_self, zero_add],
    frameCoorientation pointLowEmb pointLowEmb_codim _ pointLow_frame⟩

/-- The germ of `Ŷ = ℝ` onto the end `c` of `[0, 1] ⊆ ℝ`: translation by `c`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def endGerm (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    point.halo.Germ (vecCat ℝ) (intervalLowEmb.toFun ∘ fun _ => (⟨c, hc⟩ : Icc (0 : ℝ) 1)) :=
  ⟨topNbhd pointLowEmb, affineGerm (ContinuousLinearEquiv.prodUnique ℝ ℝ E₀) c,
    fun _ => by simp only [point, intervalLowEmb, affineGerm, pointLowEmb,
      ContinuousLinearEquiv.uniqueProd_apply, ContinuousLinearEquiv.prodUnique_apply, add_zero,
      zero_add]; rfl⟩

/-- `endGerm c` carries `e₁` into `[0, 1]` at sign `s` whenever `s t + c ∈ [0, 1]` for small
`t > 0`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem endGerm_isNormalTo (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) :
    (endGerm c hc).IsNormalTo (range intervalLowEmb.toFun) s := by
  obtain ⟨ε, hε, hs⟩ := hs
  intro x
  refine ⟨frameBasis pointLowEmb pointLowEmb_codim _ pointLow_frame x, rfl, fun i => ?_⟩
  refine ⟨(1 : ℝ), (frameBasis_apply pointLowEmb pointLowEmb_codim _ pointLow_frame x i).trans
    (congrArg _ (Matrix.cons_val_fin_one _ _ _)), fun t => t • (1 : ℝ) + c,
    by simp only [zero_smul, zero_add]; rfl, ?_, ?_, ε, hε,
    fun t ht => ⟨⟨_, hs t ht⟩, by simp only [smul_eq_mul, mul_one]; rfl⟩⟩
  · exact contMDiff_iff_contDiff.mpr (by fun_prop)
  · exact (mfderiv_line (1 : ℝ) c).trans (mfderiv_opens_affine ⊤
      (ContinuousLinearEquiv.prodUnique ℝ ℝ E₀) c ⟨pointLowEmb.toFun x, trivial⟩ (1 : ℝ)).symm

/-- The interval `[0, 1] ⊆ ℝ` as a codimension-one haloed bordism from the point to itself:
in-end `0`, out-end `1`, the germs the translations by `0` and `1`; the coorientation `e₁` points
into `[0, 1]` at `0` and out of it at `1`.
See more: Schommer-Pries, thesis (2D extended TQFT), p. 197, prose.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def interval : CodimOneHaloedBordism point point where
  W := intervalCat
  finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_unique, zero_add]
  compactSpace := inferInstance
  hatW := vecCat ℝ
  halo := intervalLowEmb
  halo_dim := by simp only [InteriorEmbedding.dim, finrank_self, zero_add]
  inclIn _ := ⟨0, by simp only [mem_Icc, Std.le_refl, zero_le_one, and_self]⟩
  inclOut _ := ⟨1, by simp only [mem_Icc, zero_le_one, Std.le_refl, and_self]⟩
  disjoint_range := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩
    exact zero_ne_one (congrArg Subtype.val h).symm
  range_union := by
    have : Nonempty point.X.M := ⟨(0 : E₀)⟩
    rw [range_const, range_const, boundary_Icc, insert_eq]
    rfl
  germIn := endGerm 0 (by simp only [mem_Icc, Std.le_refl, zero_le_one, and_self])
  germIn_normal := endGerm_isNormalTo 0 _ 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  germOut := endGerm 1 (by simp only [mem_Icc, zero_le_one, Std.le_refl, and_self])
  germOut_normal := endGerm_isNormalTo 1 _ (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

local notation "E₁" => EuclideanSpace ℝ (Fin 1)

/-- The circle `S¹ ⊆ ℂ` as a smooth manifold.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
abbrev circleCat : SmoothManifoldCat where
  E := E₁
  H := E₁
  I := 𝓡 1
  M := Circle

/-- The cylinder `S¹ × ℝ`, the total space of the trivial line bundle over `S¹`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
abbrev cylCat : SmoothManifoldCat where
  E := E₁ × ℝ
  H := ModelProd E₁ ℝ
  I := (𝓡 1).prod 𝓘(ℝ, ℝ)
  M := Circle × ℝ

/-- The compact cylinder `S¹ × [0, 1]`, a manifold with boundary.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
abbrev annulusCat : SmoothManifoldCat where
  E := E₁ × E₁
  H := ModelProd E₁ (EuclideanHalfSpace 1)
  I := (𝓡 1).prod (𝓡∂ 1)
  M := Circle × Icc (0 : ℝ) 1

/-- The section `z ↦ (z, c)` of `S¹ × ℝ` is a smooth embedding.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem isSmoothEmbedding_prodMk_const (c : ℝ) :
    IsSmoothEmbedding (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (fun z : Circle => (z, c)) := by
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun x => ?_⟩, isEmbedding_prodMkLeft c⟩
  apply IsImmersionAtOfComplement.mk_of_continuousAt (f := fun z : Circle => (z, c))
    (J := (𝓡 1).prod 𝓘(ℝ, ℝ)) (by fun_prop) (ContinuousLinearEquiv.refl ℝ (E₁ × ℝ)) (chartAt E₁ x)
    ((chartAt E₁ x).prod (Homeomorph.addRight (-c)).toOpenPartialHomeomorph)
    (mem_chart_source E₁ x) ⟨mem_chart_source E₁ x, mem_univ _⟩
    (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.mem_maximalAtlas_prod (IsManifold.chart_mem_maximalAtlas x)
      (translate_mem_maximalAtlas (-c)))
  intro y hy
  rw [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm, preimage_id_eq,
    modelWithCornersSelf_coe, range_id, inter_univ] at hy
  rw [OpenPartialHomeomorph.extend_prod]
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe_symm, PartialEquiv.prod_coe]
  simp only [OpenPartialHomeomorph.extend_coe, Function.comp_apply, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, id_eq, (chartAt E₁ x).right_inv hy,
    Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_addRight, add_neg_cancel,
    ContinuousLinearEquiv.refl_apply]

/-- The shift `(z, t) ↦ (z, t + c)` of `S¹ × ℝ`, on an open subset, is a smooth embedding.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem isSmoothEmbedding_opens_shift (U : Opens (Circle × ℝ)) (c : ℝ) :
    IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : U => ((p : Circle × ℝ).1, (p : Circle × ℝ).2 + c)) := by
  refine ⟨⟨PUnit, inferInstance, inferInstance, fun x => ?_⟩, ?_⟩
  · apply IsImmersionAtOfComplement.mk_of_continuousAt
      (f := fun p : U => ((p : Circle × ℝ).1, (p : Circle × ℝ).2 + c))
      (J := (𝓡 1).prod 𝓘(ℝ, ℝ)) (by fun_prop) (ContinuousLinearEquiv.prodUnique ℝ (E₁ × ℝ) PUnit)
      (chartAt (ModelProd E₁ ℝ) x)
      ((chartAt E₁ (x : Circle × ℝ).1).prod (Homeomorph.addRight (-c)).toOpenPartialHomeomorph)
      (mem_chart_source _ x) ⟨mem_chart_source E₁ _, mem_univ _⟩
      (IsManifold.chart_mem_maximalAtlas x)
      (IsManifold.mem_maximalAtlas_prod (IsManifold.chart_mem_maximalAtlas _)
        (translate_mem_maximalAtlas (-c)))
    intro y hy
    rw [← modelWithCornersSelf_prod, OpenPartialHomeomorph.extend_target,
      modelWithCornersSelf_coe_symm, preimage_id_eq, modelWithCornersSelf_coe, range_id, inter_univ,
      id_eq, Opens.chartAt_eq] at hy
    have h₁ := (chartAt (ModelProd E₁ ℝ) (x : Circle × ℝ)).subtypeRestr_symm_apply ⟨x⟩ hy
    have h₂ := (chartAt (ModelProd E₁ ℝ) (x : Circle × ℝ)).subtypeRestr_target_subset ⟨x⟩ hy
    simp only [prodChartedSpace_chartAt, chartAt_self_eq, OpenPartialHomeomorph.prod_target,
      OpenPartialHomeomorph.refl_target] at h₂
    simp only [Function.comp_apply] at h₁
    rw [← modelWithCornersSelf_prod]
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq, Opens.chartAt_eq]
    rw [h₁, prodChartedSpace_chartAt, chartAt_self_eq, ContinuousLinearEquiv.prodUnique_apply]
    change ((chartAt E₁ (x : Circle × ℝ).1) ((chartAt E₁ (x : Circle × ℝ).1).symm y.1),
      y.2 + c + -c) = y
    rw [(chartAt E₁ (x : Circle × ℝ).1).right_inv h₂.1, add_neg_cancel_right]
  · exact (Homeomorph.prodCongr (Homeomorph.refl Circle) (Homeomorph.addRight c)).isEmbedding.comp
      Topology.IsEmbedding.subtypeVal

/-- The zero section `S¹ ⊆ S¹ × ℝ`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def zeroSectionEmb : InteriorEmbedding circleCat cylCat :=
  ⟨fun z => (z, 0), isSmoothEmbedding_prodMk_const 0,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The zero section has codimension `1`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem zeroSectionEmb_codim : zeroSectionEmb.codim = 1 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_prod, finrank_self,
    finrank_euclideanSpace, Fintype.card_unique]

/-- The differential of the zero section is `u ↦ (u, 0)`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem mfderiv_zeroSectionEmb (x : Circle) (u : TangentSpace circleCat.I x) :
    @id (E₁ × ℝ) (mfderiv circleCat.I cylCat.I zeroSectionEmb.toFun x u) = (u, 0) := by
  have h : HasMFDerivAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun z : Circle => (id z, (0 : ℝ))) x
      ((ContinuousLinearMap.id ℝ E₁).prod 0) :=
    (hasMFDerivAt_id x).prodMk (hasMFDerivAt_const 0 x)
  rw [show zeroSectionEmb.toFun = fun z : Circle => (id z, (0 : ℝ)) from rfl, h.mfderiv]
  rfl

/-- `∂_t = (0, 1)` is a normal frame of the zero section.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem zeroSection_frame : IsNormalFrame zeroSectionEmb fun _ : Fin 1 => ((0 : E₁), (1 : ℝ)) := by
  refine isNormalFrame_of _ _ (fun x c u hu => ?_) (fun x v => ⟨fun _ => v.2, v.1, ?_⟩)
  · rw [mfderiv_zeroSectionEmb] at hu
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Prod.smul_mk, smul_zero, smul_eq_mul, mul_one] at hu
    ext i
    fin_cases i
    exact (Prod.ext_iff.mp hu).2.symm
  · erw [mfderiv_zeroSectionEmb]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    change v = (v.1 + 0, 0 + v.2)
    rw [add_zero, zero_add]

/-- The vector field `∂_t` on `S¹ × ℝ`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def dt (p : Circle × ℝ) : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) :=
  (equivTangentBundleProd (𝓡 1) Circle 𝓘(ℝ, ℝ) ℝ).symm (⟨p.1, 0⟩, ⟨p.2, (1 : ℝ)⟩)

/-- `∂_t` is continuous.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem continuous_dt : Continuous dt := by
  refine (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
    (Continuous.prodMk ?_ (continuous_constVector continuous_snd (1 : ℝ)))
  exact (Bundle.Trivialization.continuous_zeroSection ℝ (F := E₁)
    (E := TangentSpace (𝓡 1) (M := Circle))).comp continuous_fst

/-- The coorientation of the zero section by `∂_t`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def zeroSectionCoorientation : zeroSectionEmb.Coorientation where
  orientation x :=
    (frameBasis zeroSectionEmb zeroSectionEmb_codim _ zeroSection_frame x).orientation
  exists_frame _ := ⟨univ, Filter.univ_mem, fun _ x => dt (zeroSectionEmb.toFun x),
    fun _ => continuous_dt.comp zeroSectionEmb.isSmoothEmbedding.contMDiff.continuous,
    fun _ _ => rfl, fun x _ => ⟨_, frameBasis_apply zeroSectionEmb zeroSectionEmb_codim _
      zeroSection_frame x, rfl⟩⟩

/-- The circle `S¹`, with the halation `S¹ ⊆ S¹ × ℝ` (the zero section) cooriented by `∂_t`, as a
haloed `1`-manifold for codimension-one bordisms.
See more: Schommer-Pries, thesis (2D extended TQFT), p. 197, prose.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def circle : CodimOneHaloedManifold 1 where
  X := circleCat
  finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_unique]
  boundaryless := inferInstance
  halo := ⟨cylCat, zeroSectionEmb, by
    simp only [InteriorEmbedding.dim, finrank_prod, finrank_self, finrank_euclideanSpace,
      Fintype.card_unique], zeroSectionCoorientation⟩

/-- The inclusion of an open subset has the identity as differential (as in the witness module of
`Canon.Geometry.Manifold.Bordism.PlanarDiagram.Bicategory`).
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem hasMFDerivAt_opens_val (Y : SmoothManifoldCat) (U : Opens Y.M) (y : U) :
    HasMFDerivAt Y.I Y.I (Subtype.val : U → Y.M) y (ContinuousLinearMap.id ℝ Y.E) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := Y.I) y] with z hz
    rw [extChartAt_target] at hz
    obtain ⟨hz₁, hz₂⟩ := hz
    have h₁ : Y.I.symm z ∈ ((chartAt Y.H (y : Y.M)).subtypeRestr ⟨y⟩).target := by
      simpa only [Opens.chartAt_eq, mem_preimage] using hz₁
    have := (chartAt Y.H (y : Y.M)).subtypeRestr_symm_apply ⟨y⟩ h₁
    simp only [Function.comp_apply] at this
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, Opens.chartAt_eq, id_eq]
    rw [this, (chartAt Y.H (y : Y.M)).right_inv
      ((chartAt Y.H (y : Y.M)).subtypeRestr_target_subset ⟨y⟩ h₁), Y.I.right_inv hz₂]
  · have h₀ := (chartAt Y.H (y : Y.M)).map_subtype_source (hs := ⟨y⟩)
      (mem_chart_source Y.H (y : Y.M))
    have := (chartAt Y.H (y : Y.M)).subtypeRestr_symm_apply ⟨y⟩ h₀
    simp only [Function.comp_apply] at this
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, Opens.chartAt_eq, id_eq,
      Y.I.left_inv]
    rw [OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply, this,
      (chartAt Y.H (y : Y.M)).left_inv (mem_chart_source Y.H _)]

/-- `S¹ × [0, 1] ⊆ S¹ × ℝ`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def cylinderEmb : InteriorEmbedding annulusCat cylCat :=
  ⟨Prod.map id Subtype.val, IsSmoothEmbedding.id.prodMap isSmoothEmbedding_subtypeVal_Icc,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The shift `(z, t) ↦ (z, t + c)` on a neighbourhood `U` of the zero section.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def shiftEmb (U : Opens (Circle × ℝ)) (c : ℝ) : InteriorEmbedding (cylCat.ofOpens U) cylCat :=
  ⟨fun p => ((p : Circle × ℝ).1, (p : Circle × ℝ).2 + c), isSmoothEmbedding_opens_shift U c,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The differential of `shiftEmb U c` is the identity.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem mfderiv_shiftEmb (U : Opens (Circle × ℝ)) (c : ℝ) (y : U) (v : E₁ × ℝ) :
    mfderiv cylCat.I cylCat.I (shiftEmb U c).toFun y v = v := by
  have h₁ := hasMFDerivAt_opens_val cylCat U y
  have hD : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + c) (y : Circle × ℝ).2
      (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id ((y : Circle × ℝ).2)).add_const c).hasMFDerivAt
  have h₂ : HasMFDerivAt cylCat.I cylCat.I (Prod.map id fun t : ℝ => t + c) (y : Circle × ℝ)
      _ := (hasMFDerivAt_id (I := 𝓡 1) (y : Circle × ℝ).1).prodMap hD
  rw [show (shiftEmb U c).toFun = Prod.map id (fun t : ℝ => t + c) ∘ Subtype.val from rfl,
    (h₂.comp y h₁).mfderiv]
  change ((mfderiv (𝓡 1) (𝓡 1) id (y : Circle × ℝ).1 v.1 : E₁),
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + c) (y : Circle × ℝ).2 v.2) = v
  rw [mfderiv_id, hD.mfderiv]
  rfl

/-- The germ of `Ŷ = S¹ × ℝ` onto the end `S¹ × {c}` of `S¹ × [0, 1] ⊆ S¹ × ℝ`: translation by `c`
in the `ℝ` factor.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def cylEndGerm (c : ℝ) : circle.halo.Germ cylCat (fun z : Circle => (z, c)) :=
  ⟨(CoorientedHalation.Germ.refl circle.halo).nbhd,
    shiftEmb (CoorientedHalation.Germ.refl circle.halo).nbhd.1 c, fun x => by
      change (x, (0 : ℝ) + c) = (x, c)
      rw [zero_add]⟩

/-- `cylEndGerm c` carries `∂_t` into `S¹ × [0, 1]` at sign `s` whenever `s t + c ∈ [0, 1]` for
small `t > 0`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem cylEndGerm_isNormalTo (c s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) :
    (cylEndGerm c).IsNormalTo (range cylinderEmb.toFun) s := by
  obtain ⟨ε, hε, hs⟩ := hs
  intro x
  refine ⟨frameBasis zeroSectionEmb zeroSectionEmb_codim _ zeroSection_frame x, rfl, fun i => ?_⟩
  refine ⟨((0 : E₁), (1 : ℝ)), frameBasis_apply zeroSectionEmb zeroSectionEmb_codim _
    zeroSection_frame x i, fun t => (x, t + c), by simp only [zero_add], ?_, ?_, ε, hε,
    fun t ht => ⟨(x, ⟨_, hs t ht⟩), rfl⟩⟩
  · exact contMDiff_const.prodMk (contMDiff_iff_contDiff.mpr (by fun_prop))
  · have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) cylCat.I (fun t : ℝ => ((show Circle from x), t + c)) 0
        ((0 : ℝ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const (show Circle from x) 0).prodMk
        ((hasFDerivAt_id (0 : ℝ)).add_const c).hasMFDerivAt
    erw [hγ.mfderiv, mfderiv_shiftEmb]
    rfl

/-- The cylinder `S¹ × [0, 1] ⊆ S¹ × ℝ` as a codimension-one haloed bordism from the circle to
itself: in-end `t = 0`, out-end `t = 1`, the germs the translations by `0` and `1` in the `ℝ`
factor; the coorientation `∂_t` points into `S¹ × [0, 1]` at `t = 0` and out of it at `t = 1`.
See more: Schommer-Pries, thesis (2D extended TQFT), p. 197, prose.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def cylinder : CodimOneHaloedBordism circle circle where
  W := annulusCat
  finrank_eq := by simp only [finrank_prod, finrank_euclideanSpace, Fintype.card_unique]
  compactSpace := inferInstance
  hatW := cylCat
  halo := cylinderEmb
  halo_dim := by
    simp only [InteriorEmbedding.dim, finrank_prod, finrank_self, finrank_euclideanSpace,
      Fintype.card_unique]
  inclIn z := (z, ⟨0, by simp only [mem_Icc, Std.le_refl, zero_le_one, and_self]⟩)
  inclOut z := (z, ⟨1, by simp only [mem_Icc, zero_le_one, Std.le_refl, and_self]⟩)
  disjoint_range := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩
    exact zero_ne_one (congrArg Subtype.val (congrArg Prod.snd h)).symm
  range_union := by
    rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    ext ⟨z, t⟩
    change _ ↔ z ∈ univ ∧ t ∈ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1))
    simp only [mem_union, mem_range, mem_univ, true_and, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact Or.inl (congrArg Prod.snd h).symm
      · exact Or.inr (congrArg Prod.snd h).symm
    · rintro (rfl | rfl)
      exacts [Or.inl ⟨z, rfl⟩, Or.inr ⟨z, rfl⟩]
  germIn := cylEndGerm 0
  germIn_normal := cylEndGerm_isNormalTo 0 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  germOut := cylEndGerm 1
  germOut_normal := cylEndGerm_isNormalTo 1 (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

/-- There is a codimension-one haloed `1`-manifold with nonempty underlying manifold and a haloed
bordism from it to itself: the circle and the cylinder.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem exists_model_one :
    ∃ Y : CodimOneHaloedManifold 1, Nonempty Y.X.M ∧ Nonempty (CodimOneHaloedBordism Y Y) :=
  ⟨circle, ⟨(1 : Circle)⟩, ⟨cylinder⟩⟩

end QT.Witnesses.Geometry.Manifold.Bordism.Halation.Composite

end
