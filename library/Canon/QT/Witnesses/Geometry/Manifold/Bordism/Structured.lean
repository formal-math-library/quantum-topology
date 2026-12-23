import Canon.Geometry.Manifold.Bordism.Structured
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

open Set Topology Manifold CategoryTheory Module Opposite SmoothManifoldCat TopologicalSpace
open scoped ContDiff

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.Bordism.Structured

variable {E E' F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A translation of a vector space is a chart of its maximal atlas. -/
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

/-- An affine map `x ↦ e (x, 0) + c` on an open subset is a smooth embedding. -/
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

/-- An affine map `x ↦ e (x, 0) + c` is a smooth embedding. -/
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

/-- A real vector space as a smooth manifold. -/
abbrev vecCat (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    SmoothManifoldCat where
  E := E
  H := E
  I := 𝓘(ℝ, E)
  M := E

/-- A constant vector along a continuous map into a vector space is a continuous section. -/
theorem continuous_constVector {X : Type} [TopologicalSpace X] {f : X → E'} (hf : Continuous f)
    (v : E') : Continuous (fun x => (⟨f x, v⟩ : TangentBundle 𝓘(ℝ, E') E')) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E')).symm.continuous.comp
    (hf.prodMk continuous_const)

variable {X : SmoothManifoldCat} [FiniteDimensional ℝ E']

/-- The constant frame `w` is a basis of every normal space of `e`. -/
def IsNormalFrame (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (w : Fin k → E') : Prop :=
  ∀ x, LinearIndependent ℝ (fun i => (Submodule.Quotient.mk (w i) : e.normalSpace x)) ∧
    ⊤ ≤ Submodule.span ℝ (range fun i => (Submodule.Quotient.mk (w i) : e.normalSpace x))

/-- The constant frame `w` read in the normal spaces of `e`. -/
def frameBasis (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : Fin k → E') (hw : IsNormalFrame e w) (x : X.M) :
    Module.Basis (Fin e.codim) ℝ (e.normalSpace x) :=
  (Module.Basis.mk (hw x).1 (hw x).2).reindex (finCongr hk.symm)

/-- The vectors of `frameBasis` are the classes of the frame. -/
theorem frameBasis_apply (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : Fin k → E') (hw : IsNormalFrame e w) (x : X.M) (i : Fin e.codim) :
    frameBasis e hk w hw x i = Submodule.Quotient.mk (w (finCongr hk i)) := by
  simp only [frameBasis, Basis.coe_reindex, Basis.coe_mk, finCongr_symm, Function.comp_apply,
    finCongr_apply]
  rfl

/-- The coorientation of `e` given by a constant frame `w`. -/
def frameCoorientation (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : Fin k → E') (hw : IsNormalFrame e w) : e.Coorientation where
  orientation x := (frameBasis e hk w hw x).orientation
  exists_frame _ := ⟨univ, Filter.univ_mem, fun i x => ⟨e.toFun x, w (finCongr hk i)⟩,
    fun _ => continuous_constVector e.isSmoothEmbedding.contMDiff.continuous _,
    fun _ _ => rfl, fun x _ => ⟨_, frameBasis_apply e hk w hw x, rfl⟩⟩

/-- A frame complementary to the image of `de` is a normal frame. -/
theorem isNormalFrame_of (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (w : Fin k → E')
    (hli : ∀ x (c : Fin k → ℝ) (u : TangentSpace X.I x),
      @id E' (mfderiv X.I 𝓘(ℝ, E') e.toFun x u) = ∑ i, c i • w i → c = 0)
    (hsp : ∀ x (v : E'), ∃ (c : Fin k → ℝ) (u : TangentSpace X.I x),
      v = @id E' (mfderiv X.I 𝓘(ℝ, E') e.toFun x u) + ∑ i, c i • w i) :
    IsNormalFrame e w := by
  intro x
  let w' : Fin k → TangentSpace 𝓘(ℝ, E') (e.toFun x) := w
  let p := LinearMap.range (mfderiv X.I 𝓘(ℝ, E') e.toFun x).toLinearMap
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
      exact (add_sub_cancel_right (G := E') _ _).symm
    rw [hq, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul, Submodule.mkQ_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [FiniteDimensional ℝ E'] in
/-- Every differential out of a zero-dimensional manifold vanishes. -/
theorem mfderiv_apply_of_subsingleton (Z : SmoothManifoldCat) [Subsingleton Z.E] (f : Z.M → E')
    (x : Z.M) (u : TangentSpace Z.I x) : @id E' (mfderiv Z.I 𝓘(ℝ, E') f x u) = 0 := by
  have : Subsingleton (TangentSpace Z.I x) := ‹Subsingleton Z.E›
  rw [Subsingleton.elim u 0, map_zero]
  rfl

local notation "E₀" => EuclideanSpace ℝ (Fin 0)

/-- The whole of an interior embedding's boundaryless target, as a neighbourhood. -/
def topNbhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (i : InteriorEmbedding X (vecCat E)) : i.NbhdIndex :=
  ⟨⊤, subset_univ _,
    by simp only [Opens.coe_top, ModelWithCorners.interior_eq_univ, Std.le_refl]⟩

/-- The affine germ `x ↦ e (x, 0) + c` on the whole of `E`. -/
def affineGerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : (E × F) ≃L[ℝ] E') (c : E') :
    InteriorEmbedding ((vecCat E).ofOpens ⊤) (vecCat E') :=
  ⟨fun p => e ((p : E), (0 : F)) + c, isSmoothEmbedding_opens_affine ⊤ e c,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The point `pt = ℝ⁰` in itself. -/
def pointIdEmb : InteriorEmbedding (vecCat E₀) (vecCat E₀) :=
  ⟨fun p => ContinuousLinearEquiv.uniqueProd ℝ E₀ E₀ (p, (0 : E₀)) + 0,
    isSmoothEmbedding_affine _ _, by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The point `0 ∈ ℝ`. -/
def pointLowEmb : InteriorEmbedding (vecCat E₀) (vecCat ℝ) :=
  ⟨fun p => ContinuousLinearEquiv.uniqueProd ℝ ℝ E₀ (p, (0 : ℝ)) + 0,
    isSmoothEmbedding_affine _ _, by simp only [ContinuousLinearEquiv.uniqueProd_apply,
      add_zero, range_const, ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The point `0 ∈ ℝ²`. -/
def pointTopEmb : InteriorEmbedding (vecCat E₀) (vecCat (ℝ × ℝ)) :=
  ⟨fun p => ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) E₀ (p, (0 : ℝ × ℝ)) + 0,
    isSmoothEmbedding_affine _ _, by simp only [ContinuousLinearEquiv.uniqueProd_apply,
      add_zero, range_const, ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The point has codimension `0` in itself. -/
theorem pointIdEmb_codim : pointIdEmb.codim = 0 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, tsub_self]

/-- The point has codimension `1` in `ℝ`. -/
theorem pointLowEmb_codim : pointLowEmb.codim = 1 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_self, finrank_euclideanSpace,
    Fintype.card_eq_zero, tsub_zero]

/-- The point has codimension `2` in `ℝ²`. -/
theorem pointTopEmb_codim : pointTopEmb.codim = 2 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_prod, finrank_self,
    Nat.reduceAdd, finrank_euclideanSpace, Fintype.card_eq_zero, tsub_zero]

/-- The empty frame is a normal frame of the point in itself. -/
theorem pointId_frame : IsNormalFrame pointIdEmb (Fin.elim0 : Fin 0 → E₀) :=
  isNormalFrame_of _ _ (fun _ _ _ _ => Subsingleton.elim _ _)
    (fun _ _ => ⟨Fin.elim0, 0, Subsingleton.elim _ _⟩)

/-- `e₁` is a normal frame of the point in `ℝ`. -/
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

/-- `(e₁, e₂)` is a normal frame of the point in `ℝ²`. -/
theorem pointTop_frame : IsNormalFrame pointTopEmb ![((1 : ℝ), (0 : ℝ)), (0, 1)] := by
  refine isNormalFrame_of _ _ (fun x c u hu => ?_) (fun x v => ⟨![v.1, v.2], 0, ?_⟩)
  · rw [mfderiv_apply_of_subsingleton (vecCat E₀)] at hu
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_mk,
      smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add] at hu
    ext i
    fin_cases i
    · exact (congrArg Prod.fst hu).symm
    · exact (congrArg Prod.snd hu).symm
  · rw [mfderiv_apply_of_subsingleton (vecCat E₀)]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]

/-- `pt ⊆ pt`, the codimension-0 halation of the point (cooriented by the empty frame). -/
def pointHalation₀ : (vecCat E₀).CoorientedHalation 0 :=
  ⟨vecCat E₀, pointIdEmb, by simp only [InteriorEmbedding.dim, finrank_euclideanSpace,
      Fintype.card_eq_zero],
    frameCoorientation pointIdEmb pointIdEmb_codim _ pointId_frame⟩

/-- `0 ∈ ℝ`, cooriented by `e₁`. -/
def pointHalation₁ : (vecCat E₀).CoorientedHalation 1 :=
  ⟨vecCat ℝ, pointLowEmb, by simp only [InteriorEmbedding.dim, finrank_self],
    frameCoorientation pointLowEmb pointLowEmb_codim _ pointLow_frame⟩

/-- `0 ∈ ℝ²`, cooriented by `(e₁, e₂)`. -/
def pointHalation₂ : (vecCat E₀).CoorientedHalation 2 :=
  ⟨vecCat (ℝ × ℝ), pointTopEmb, by simp only [InteriorEmbedding.dim, finrank_prod, finrank_self,
      Nat.reduceAdd],
    frameCoorientation pointTopEmb pointTopEmb_codim _ pointTop_frame⟩

/-- A cooriented halation read at an equal dimension. -/
def castHalation {m k : ℕ} (h : X.CoorientedHalation m) (hmk : m = k) :
    X.CoorientedHalation k :=
  ⟨h.Y, h.emb, h.dim_eq.trans hmk, h.coorientation⟩

/-- The halations of the point's tower, indexed by codimension. -/
def pointTowerHalo : (i : Fin 3) → (vecCat E₀).CoorientedHalation (finrank ℝ E₀ + i)
  | ⟨0, _⟩ => castHalation pointHalation₀ (by simp only [finrank_euclideanSpace,
      Fintype.card_eq_zero, add_zero])
  | ⟨1, _⟩ => castHalation pointHalation₁ (by simp only [finrank_euclideanSpace,
      Fintype.card_eq_zero, zero_add])
  | ⟨2, _⟩ => castHalation pointHalation₂ (by simp only [finrank_euclideanSpace,
      Fintype.card_eq_zero, zero_add])

/-- The germ of `pt ⊆ pt` into `ℝ`: `pt ↦ 0`. -/
def pointGerm₀₁ : pointHalation₀.Germ pointHalation₁.Y pointHalation₁.emb.toFun :=
  ⟨topNbhd pointIdEmb, affineGerm (ContinuousLinearEquiv.uniqueProd ℝ ℝ E₀) 0,
    fun _ => by simp only [pointHalation₁, pointLowEmb, affineGerm,
      ContinuousLinearEquiv.uniqueProd_apply, add_zero]⟩

/-- The germ of `0 ∈ ℝ` into `ℝ²`: `t ↦ (t, 0)`. -/
def pointGerm₁₂ : pointHalation₁.Germ pointHalation₂.Y pointHalation₂.emb.toFun :=
  ⟨topNbhd pointLowEmb, affineGerm (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) 0,
    fun _ => by simp only [pointHalation₁, pointHalation₂, pointTopEmb,
      ContinuousLinearEquiv.uniqueProd_apply, pointLowEmb, affineGerm,
      ContinuousLinearEquiv.refl_apply, add_zero, Prod.mk_eq_zero, and_self]⟩

/-- The haloed point of codimension 2, `pt ⊆ pt̂₀ ⊆ pt̂₁ ⊆ pt̂₂` with `pt̂ᵢ = ℝⁱ`: the tower of
halations of the point of `Bord₂` (Schommer-Pries, thesis, p. 199). -/
def pointTower : (vecCat E₀).HaloTower 2 where
  halo := pointTowerHalo
  incl
    | ⟨0, _⟩ => ⟨pointGerm₀₁.nbhd, pointGerm₀₁.toEmb, pointGerm₀₁.apply_emb⟩
    | ⟨1, _⟩ => ⟨pointGerm₁₂.nbhd, pointGerm₁₂.toEmb, pointGerm₁₂.apply_emb⟩

/-- The trivial structure `F = *` on `d`-manifolds: `F(M)` the one-object discrete category for
every `M` (so `Bord^*_d = Bord_d`, unstructured bordism). -/
def trivialStack (d : ℕ) :
    Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{0, 0} :=
  ((Functor.const _).obj (Cat.of (Discrete PUnit.{1}))).toPseudofunctor'

/-- The plane `ℝ²` as an object of the site `Man₂`. -/
abbrev planeManifold : ManifoldWithInclusions.{0} 2 :=
  ⟨EuclideanSpace ℝ (Fin 2)⟩

/-- The identification `ℝ × ℝ ≅ ℝ²` (extended by the zero space). -/
def planeEquiv : ((ℝ × ℝ) × E₀) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀).trans
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm)

/-- The `*`-structure on the top halation `0 ∈ ℝ²` of the point: the `*`-manifold `ℝ²` with its
unique structure, and the germ of the halation into it by the identification `ℝ × ℝ ≅ ℝ²`. -/
def pointFStr : pointHalation₂.FStructure (trivialStack 2) where
  M := planeManifold
  s := ⟨PUnit.unit⟩
  toFun p := planeEquiv (pointTopEmb.toFun p, 0) + 0
  germ := ⟨topNbhd pointTopEmb, affineGerm planeEquiv 0, fun _ => rfl⟩

/-- The halo `0 ∈ ℝ ⊆ ℝ²` of the point, cooriented by `e₁` and `(e₁, e₂)`. -/
def pointHalo : (vecCat E₀).HaloPair 0 := ⟨pointHalation₁, pointHalation₂, pointGerm₁₂⟩

/-- The point `pt = ℝ⁰` with halo `0 ∈ ℝ ⊆ ℝ²`, as a haloed `0`-manifold. -/
def point : HaloedObject 0 where
  X := vecCat E₀
  finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_eq_zero]
  compactSpace := inferInstance
  boundaryless := inferInstance
  halo := pointHalo

/-- The `*`-haloed point: the point of `Bord₂` with the trivial structure on its halation `ℝ²`
(the generating object `pt` of `Bord^*_2 = Bord₂`). -/
def fPoint : FHaloedObject (n := 0) (trivialStack 2) where
  toHaloedObject := point
  fStructure := pointFStr

omit [FiniteDimensional ℝ E'] in
/-- The restriction of a map with derivative `g'` to an open subset has derivative `g'`. -/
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

/-- `z ↦ (z, 0)` embeds `[0, 1]` in `ℝ²`. -/
theorem isSmoothEmbedding_Icc_prod :
    IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : Icc (0 : ℝ) 1 => ((z : ℝ), (0 : ℝ))) := by
  refine ⟨⟨Unit × ℝ, inferInstance, inferInstance, fun z => ?_⟩, ?_⟩
  · have h := (isImmersionOfComplement_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)) z
    let e : (EuclideanSpace ℝ (Fin 1) × (Unit × ℝ)) ≃L[ℝ] ℝ × ℝ :=
      ((ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm.trans
        (h.equiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)))
    refine IsImmersionAtOfComplement.mk_of_charts e h.domChart
      (h.codChart.prod (OpenPartialHomeomorph.refl ℝ)) h.mem_domChart_source
      ⟨h.mem_codChart_source, trivial⟩ h.domChart_mem_maximalAtlas ?_ ?_ ?_
    · have hψ := h.codChart_mem_maximalAtlas
      have h₁ := contMDiffOn_of_mem_maximalAtlas hψ
      have h₂ := contMDiffOn_symm_of_mem_maximalAtlas hψ
      rw [contMDiffOn_iff_contDiffOn] at h₁ h₂
      apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · rw [contMDiffOn_iff_contDiffOn]
        exact h₁.prodMap contDiffOn_id
      · rw [contMDiffOn_iff_contDiffOn]
        exact h₂.prodMap contDiffOn_id
    · intro w hw
      exact ⟨h.source_subset_preimage_source hw, trivial⟩
    · intro y hy
      have := h.writtenInCharts hy
      simp only [Function.comp_apply] at this
      simp only [Function.comp_apply, e, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply]
      have h' : h.codChart (((h.domChart.extend (𝓡∂ 1)).symm y : Icc (0 : ℝ) 1) : ℝ) =
          h.equiv (y, 0) := by
        simpa only [OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
          PartialHomeomorph.coe_toPartialEquiv_symm,
          OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
          ModelWithCorners.toPartialEquiv_coe_symm, Function.comp_apply, PUnit.zero_eq,
          modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
          PartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.coe_toPartialHomeomorph]
          using this
      simp only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.id_comp,
        OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply, id_eq, h']
      rfl
  · exact (isEmbedding_prodMkLeft (0 : ℝ)).comp Topology.IsEmbedding.subtypeVal

omit [FiniteDimensional ℝ E'] in
/-- The `mfderiv` of an affine map `x ↦ e (x, 0) + c` on an open subset. -/
theorem mfderiv_opens_affine (U : Opens E) (e : (E × F) ≃L[ℝ] E') (c : E') (x : U) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun p : U => e ((p : E), (0 : F)) + c) x v = e (v, 0) := by
  have hg : HasFDerivAt (fun y : E => e (y, (0 : F)) + c)
      ((e : E × F →L[ℝ] E').comp (ContinuousLinearMap.inl ℝ E F)) (x : E) :=
    ((e : E × F →L[ℝ] E').hasFDerivAt.comp _
      (hasFDerivAt_prodMk_left (x : E) (0 : F))).add_const c
  rw [(hasMFDerivAt_opens_comp x hg).mfderiv]
  rfl

omit [FiniteDimensional ℝ E'] in
/-- The velocity at `0` of the line `t ↦ t • u + c` is `u`. -/
theorem mfderiv_line (u c : E') :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (fun t : ℝ => t • u + c) 0 (1 : ℝ) = u := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (fun t : ℝ => t • u + c) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight u) :=
    (((hasFDerivAt_id (0 : ℝ)).smul_const u).add_const c).hasMFDerivAt
  rw [h.mfderiv]
  exact one_smul ℝ u

/-- `[0, 1]` as a manifold with boundary. -/
abbrev intervalCat : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 1)
  H := EuclideanHalfSpace 1
  I := 𝓡∂ 1
  M := Icc (0 : ℝ) 1

/-- `[0, 1] ⊆ ℝ`. -/
def intervalLowEmb : InteriorEmbedding intervalCat (vecCat ℝ) :=
  ⟨fun z => (z : ℝ), isSmoothEmbedding_subtypeVal_Icc, by simp only [Subtype.range_coe_subtype,
    mem_Icc, ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- `[0, 1] ⊆ ℝ × {0} ⊆ ℝ²`. -/
def intervalTopEmb : InteriorEmbedding intervalCat (vecCat (ℝ × ℝ)) :=
  ⟨fun z => ((z : ℝ), (0 : ℝ)), isSmoothEmbedding_Icc_prod,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The interval has codimension `0` in `ℝ`. -/
theorem intervalLowEmb_codim : intervalLowEmb.codim = 0 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_self, finrank_euclideanSpace,
    Fintype.card_unique, tsub_self]

/-- The interval has codimension `1` in `ℝ²`. -/
theorem intervalTopEmb_codim : intervalTopEmb.codim = 1 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_prod, finrank_self,
    Nat.reduceAdd, finrank_euclideanSpace, Fintype.card_unique, Nat.add_one_sub_one]

/-- The differential of `[0, 1] ⊆ ℝ²`. -/
theorem hasMFDerivAt_intervalTopEmb (z : Icc (0 : ℝ) 1) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ) intervalTopEmb.toFun z
      ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z)) :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).hasMFDerivAt.comp z
    ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt
      (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])).hasMFDerivAt

/-- The inclusion `[0, 1] ⊆ ℝ` sends `a • 1` to `a`. -/
theorem mfderiv_subtypeVal_Icc_smul_one (z : Icc (0 : ℝ) 1) (a : ℝ) :
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z (a • (1 : TangentSpace (𝓡∂ 1) z)) : ℝ) =
      a := by
  rw [map_smul, mfderiv_subtypeVal_Icc_one]
  exact mul_one a

/-- The empty frame is a normal frame of `[0, 1]` in `ℝ`. -/
theorem intervalLow_frame : IsNormalFrame intervalLowEmb (Fin.elim0 : Fin 0 → ℝ) := by
  refine isNormalFrame_of _ _ (fun x c u hu => Subsingleton.elim _ _)
    (fun z v => ⟨Fin.elim0, v • (1 : TangentSpace (𝓡∂ 1) z), ?_⟩)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact (mfderiv_subtypeVal_Icc_smul_one z v).symm

/-- `e₂` is a normal frame of `[0, 1]` in `ℝ²`. -/
theorem intervalTop_frame : IsNormalFrame intervalTopEmb ![((0 : ℝ), (1 : ℝ))] := by
  refine isNormalFrame_of _ _ (fun z c u hu => ?_)
    (fun z v => ⟨![v.2], v.1 • (1 : TangentSpace (𝓡∂ 1) z), ?_⟩)
  · rw [(hasMFDerivAt_intervalTopEmb z).mfderiv] at hu
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Prod.smul_mk, smul_eq_mul, mul_zero,
      mul_one] at hu
    ext i
    fin_cases i
    exact (congrArg Prod.snd hu).symm
  · rw [(hasMFDerivAt_intervalTopEmb z).mfderiv]
    have h := mfderiv_subtypeVal_Icc_smul_one z v.1
    rw [Fin.sum_univ_one]
    ext
    · change v.1 = @id ℝ (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z (v.1 • 1)) + v.2 * 0
      have h' : @id ℝ (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z (v.1 • 1)) = v.1 := h
      rw [h', mul_zero, add_zero]
    · change v.2 = 0 + v.2 * 1
      ring

/-- The halo `[0, 1] ⊆ ℝ ⊆ ℝ²` of the interval, cooriented by `e₂` in `ℝ²`. -/
def intervalHalo : intervalCat.HaloPair 0 where
  low := ⟨vecCat ℝ, intervalLowEmb, by simp only [InteriorEmbedding.dim, finrank_self, zero_add],
    frameCoorientation intervalLowEmb intervalLowEmb_codim _ intervalLow_frame⟩
  top := ⟨vecCat (ℝ × ℝ), intervalTopEmb, by simp only [InteriorEmbedding.dim, finrank_prod,
      finrank_self, Nat.reduceAdd, zero_add],
    frameCoorientation intervalTopEmb intervalTopEmb_codim _ intervalTop_frame⟩
  incl := ⟨topNbhd intervalLowEmb, affineGerm (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) 0,
    fun _ => by simp only [Nat.reduceAdd, intervalTopEmb, intervalLowEmb, affineGerm,
      ContinuousLinearEquiv.refl_apply, add_zero]⟩

/-- The halations of the interval's tower, indexed by codimension: `[0, 1] ⊆ ℝ` and `ℝ²`. -/
def intervalTowerHalo : (i : Fin 2) → intervalCat.CoorientedHalation (finrank ℝ intervalCat.E + i)
  | ⟨0, _⟩ => castHalation intervalHalo.low (by simp only [finrank_euclideanSpace,
      Fintype.card_unique, add_zero])
  | ⟨1, _⟩ => castHalation intervalHalo.top (by simp only [finrank_euclideanSpace,
      Fintype.card_unique, Nat.reduceAdd])

/-- The haloed interval of codimension 1, `[0, 1] ⊆ [0, 1]̂₀ ⊆ [0, 1]̂₁` with `[0, 1]̂₀ = ℝ` and
`[0, 1]̂₁ = ℝ²`: the tower of halations of the haloed 1-bordism `[0, 1]` of `Bord₂` (a manifold
with corners, Schommer-Pries, thesis, p. 199). -/
def intervalTower : intervalCat.HaloTower 1 where
  halo := intervalTowerHalo
  incl
    | ⟨0, _⟩ => ⟨intervalHalo.incl.nbhd, intervalHalo.incl.toEmb, intervalHalo.incl.apply_emb⟩

/-- The map of halos of the point onto the end `c` of the interval: translation by `c`. -/
def endHom (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    pointHalo.Hom intervalHalo (fun _ => (⟨c, hc⟩ : Icc (0 : ℝ) 1)) where
  low := ⟨topNbhd pointLowEmb, affineGerm (ContinuousLinearEquiv.prodUnique ℝ ℝ E₀) c,
    fun _ => by simp only [Nat.reduceAdd, intervalHalo, intervalLowEmb, affineGerm,
      ContinuousLinearEquiv.refl_apply, pointHalo, pointHalation₁, pointLowEmb,
      ContinuousLinearEquiv.uniqueProd_apply,
      ContinuousLinearEquiv.prodUnique_apply, add_zero, zero_add, Function.comp_apply]⟩
  top := ⟨topNbhd pointTopEmb,
    affineGerm (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) (c, 0),
    fun _ => by simp only [Nat.reduceAdd, intervalHalo, intervalTopEmb, affineGerm,
      ContinuousLinearEquiv.refl_apply, pointHalo, pointHalation₂, pointTopEmb,
      ContinuousLinearEquiv.uniqueProd_apply, Nat.succ_eq_add_one,
      ContinuousLinearEquiv.prodUnique_apply, add_zero, zero_add, Function.comp_apply]⟩
  incl_comm _ _ _ _ _ := by
    simp only [Nat.reduceAdd, intervalHalo, affineGerm, ContinuousLinearEquiv.refl_apply,
      pointHalo, pointGerm₁₂, pointHalation₁, pointHalation₂, Nat.succ_eq_add_one,
      ContinuousLinearEquiv.prodUnique_apply, add_zero]
    exact Prod.ext rfl (add_zero _)

/-- `endHom c` carries `e₁` into the interval at sign `s` whenever `s t + c ∈ [0, 1]` for small
`t > 0`. -/
theorem endHom_low_isNormalTo (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) :
    (endHom c hc).low.IsNormalTo (range intervalHalo.low.emb.toFun) s := by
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

/-- `endHom c` carries `e₁` along `ℝ × {0}` into the interval at sign `s` and `e₂` to the
coorientation `e₂` of the interval in `ℝ²`. -/
theorem endHom_isTopNormalTo (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) :
    (endHom c hc).IsTopNormalTo s := by
  obtain ⟨ε, hε, hs⟩ := hs
  intro x
  refine ⟨frameBasis pointTopEmb pointTopEmb_codim _ pointTop_frame x, rfl, fun i => ?_⟩
  have hv := frameBasis_apply pointTopEmb pointTopEmb_codim _ pointTop_frame x i
  generalize hj : finCongr pointTopEmb_codim i = j at hv
  have hij : i.val = j.val := by rw [← hj]; rfl
  refine ⟨_, hv, fun hi => ?_, fun hi => ?_⟩
  · obtain rfl : j = 0 := Fin.ext (hij ▸ hi)
    refine ⟨fun t => t • ((1 : ℝ), (0 : ℝ)) + (c, 0), by simp only [Nat.reduceAdd,
        intervalHalo, intervalTopEmb, zero_smul, zero_add],
      contMDiff_iff_contDiff.mpr (by fun_prop), ?_, ε, hε,
      fun t _ => ⟨⟨t + c, trivial⟩, by simp only [Nat.reduceAdd, intervalHalo, affineGerm,
        ContinuousLinearEquiv.refl_apply, add_zero, Prod.smul_mk, smul_eq_mul, mul_one,
        mul_zero, Prod.mk_add_mk]⟩,
      fun t ht => ⟨⟨_, hs t ht⟩, by simp only [Nat.reduceAdd, intervalHalo, intervalTopEmb,
        Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero]⟩⟩
    exact (mfderiv_line _ _).trans (mfderiv_opens_affine ⊤
      (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) (c, 0) ⟨pointTopEmb.toFun x, trivial⟩
      ((1 : ℝ), (0 : ℝ))).symm
  · obtain rfl : j = 1 := Fin.ext (hij ▸ hi)
    refine ⟨frameBasis intervalTopEmb intervalTopEmb_codim _ intervalTop_frame _, rfl,
      fun j' => ?_⟩
    refine (frameBasis_apply intervalTopEmb intervalTopEmb_codim _ intervalTop_frame _ j').trans
      (congrArg _ (Eq.trans ?_ (mfderiv_opens_affine ⊤
        (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) (c, 0) ⟨pointTopEmb.toFun x, trivial⟩
        ((0 : ℝ), (1 : ℝ))).symm))
    simp only [Matrix.cons_val_fin_one, ContinuousLinearEquiv.prodUnique_apply]

/-- The interval `[0, 1] ⊆ ℝ ⊆ ℝ²` as a haloed 1-bordism from the point to itself: in-end `0`,
out-end `1`, `f_in` and `f_out` the translations by `0` and `e₁`. -/
def interval : HaloedBordism point point where
  W := intervalCat
  finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_unique, zero_add]
  compactSpace := inferInstance
  halo := intervalHalo
  inclIn _ := ⟨0, by simp only [mem_Icc, Std.le_refl, zero_le_one, and_self]⟩
  inclOut _ := ⟨1, by simp only [mem_Icc, zero_le_one, Std.le_refl, and_self]⟩
  injective := ⟨fun _ _ _ => Subsingleton.elim (α := E₀) _ _,
    fun _ _ _ => Subsingleton.elim (α := E₀) _ _⟩
  disjoint_range := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩
    exact zero_ne_one (congrArg Subtype.val h).symm
  range_union := by
    have : Nonempty point.X.M := ⟨(0 : E₀)⟩
    rw [range_const, range_const, boundary_Icc, insert_eq]
    rfl
  idIn := endHom 0 (by simp only [mem_Icc, Std.le_refl, zero_le_one, and_self])
  idIn_normal := endHom_low_isNormalTo 0 _ 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  idIn_top_normal := endHom_isTopNormalTo 0 _ 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  idOut := endHom 1 (by simp only [mem_Icc, zero_le_one, Std.le_refl, and_self])
  idOut_normal := endHom_low_isNormalTo 1 _ (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  idOut_top_normal := endHom_isTopNormalTo 1 _ (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

/-- The `*`-structure on the top halation `[0, 1] ⊆ ℝ²` of the interval: the `*`-manifold `ℝ²`,
the germ the identification `ℝ × ℝ ≅ ℝ²`. -/
def intervalFStructure : intervalHalo.top.FStructure (trivialStack 2) where
  M := planeManifold
  s := ⟨PUnit.unit⟩
  toFun z := planeEquiv (intervalTopEmb.toFun z, 0) + 0
  germ := ⟨topNbhd intervalTopEmb, affineGerm planeEquiv 0, fun _ => rfl⟩

/-- The translation of `ℝ²` by `v`, a diffeomorphism. -/
def planeTranslateDiffeo (v : EuclideanSpace ℝ (Fin 2)) :
    Diffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞ where
  toEquiv := Equiv.addRight v
  contMDiff_toFun := contMDiff_iff_contDiff.2 (by
    change ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x + v); fun_prop)
  contMDiff_invFun := contMDiff_iff_contDiff.2 (by
    change ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x - v); fun_prop)

/-- The translation of `ℝ²` by `v`, an inclusion of the site `Man₂`. -/
def planeTranslate (v : EuclideanSpace ℝ (Fin 2)) : planeManifold ⟶ planeManifold :=
  (⟨planeTranslateDiffeo v, (planeTranslateDiffeo v).toHomeomorph.isOpenEmbedding,
    (planeTranslateDiffeo v).isLocalDiffeomorph⟩ : ManifoldWithInclusions.Hom _ _)

/-- The restriction data along `endHom c`: over `ℝ²`, the identity and the translation by `(c, 0)`. -/
def restrictionEndHom (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    pointFStr.Restriction intervalFStructure (endHom c hc).top := by
  refine ⟨planeManifold, 𝟙 _, planeTranslate (planeEquiv (((c, 0) : ℝ × ℝ), 0)),
    fun x hx => ⟨x, rfl⟩, fun u y _ _ _ hu => ?_, Iso.refl _⟩
  change u = planeEquiv ((y : ℝ × ℝ), 0) + 0 at hu
  change u + planeEquiv (((c, 0) : ℝ × ℝ), 0) = planeEquiv
    (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀ ((y : ℝ × ℝ), 0) + (c, 0), 0) + 0
  rw [hu, ContinuousLinearEquiv.prodUnique_apply, add_zero, add_zero, ← map_add]
  exact congrArg planeEquiv (Prod.ext rfl (Subsingleton.elim _ _))

/-- The `*`-structure of the interval restricts along `endHom c` to that of the point: over `ℝ²`,
by the identity and the translation by `(c, 0)`. -/
theorem restricts_endHom (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    pointFStr.Restricts intervalFStructure (endHom c hc).top :=
  ⟨restrictionEndHom c hc⟩

/-- The `*`-interval `[0, 1] ⊆ ℝ ⊆ ℝ²`, an `F`-1-bordism from the `*`-point to itself for the
trivial structure: the elementary 1-morphism of `Bord^*_2 = Bord₂` (Schommer-Pries, p. 203). -/
def fArc : FHaloedBordism fPoint fPoint where
  toHaloedBordism := interval
  fStructure := intervalFStructure
  restrictsIn := restrictionEndHom 0 _
  restrictsOut := restrictionEndHom 1 _

/-- `M ↦ C(M, Bool)`: the locally constant `Bool`-valued functions on a `d`-manifold, pulled back
along inclusions. -/
def boolPresheaf (d : ℕ) : (ManifoldWithInclusions.{0} d)ᵒᵖ ⥤ Type where
  obj M := C(M.unop, Bool)
  map f := TypeCat.ofHom fun s =>
    s.comp ⟨ManifoldWithInclusions.Hom.toFun f.unop, f.unop.isOpenEmbedding.continuous⟩

/-- The structure of a locally constant `Bool`-valued function on `d`-manifolds (a non-trivial
structure: `F(M)` is the discrete category on `C(M, Bool)`, with two objects over `ℝ²`). -/
def boolStack (d : ℕ) :
    Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{0, 0} :=
  (boolPresheaf d ⋙ typeToCat).toPseudofunctor'

/-- The constant function `b` on `ℝ²`, an object of `F(ℝ²)` for the `Bool` structure. -/
def planeBool (b : Bool) : (boolStack 2).obj ⟨op planeManifold⟩ :=
  ⟨ContinuousMap.const _ b⟩

/-- The `Bool`-structure `b` on the top halation `0 ∈ ℝ²` of the point. -/
def pointBoolFStr (b : Bool) : pointHalation₂.FStructure (boolStack 2) where
  M := planeManifold
  s := planeBool b
  toFun p := planeEquiv (pointTopEmb.toFun p, 0) + 0
  germ := ⟨topNbhd pointTopEmb, affineGerm planeEquiv 0, fun _ => rfl⟩

/-- The point of `Bord₂` carrying the constant `Bool`-structure `b` on its halation `ℝ²`. -/
def boolPoint (b : Bool) : FHaloedObject (n := 0) (boolStack 2) where
  toHaloedObject := point
  fStructure := pointBoolFStr b

/-- The `Bool`-structure `b` on the top halation `[0, 1] ⊆ ℝ²` of the interval. -/
def intervalBoolFStructure (b : Bool) : intervalHalo.top.FStructure (boolStack 2) where
  M := planeManifold
  s := planeBool b
  toFun z := planeEquiv (intervalTopEmb.toFun z, 0) + 0
  germ := ⟨topNbhd intervalTopEmb, affineGerm planeEquiv 0, fun _ => rfl⟩

/-- The restriction data of the `Bool`-structure `b` along `endHom c`: over `ℝ²`, the identity and
the translation by `(c, 0)`. -/
def restrictionEndHomBool (b : Bool) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    (pointBoolFStr b).Restriction (intervalBoolFStructure b) (endHom c hc).top := by
  refine ⟨planeManifold, 𝟙 _, planeTranslate (planeEquiv (((c, 0) : ℝ × ℝ), 0)),
    fun x hx => ⟨x, rfl⟩, fun u y _ _ _ hu => ?_, Iso.refl _⟩
  change u = planeEquiv ((y : ℝ × ℝ), 0) + 0 at hu
  change u + planeEquiv (((c, 0) : ℝ × ℝ), 0) = planeEquiv
    (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀ ((y : ℝ × ℝ), 0) + (c, 0), 0) + 0
  rw [hu, ContinuousLinearEquiv.prodUnique_apply, add_zero, add_zero, ← map_add]
  exact congrArg planeEquiv (Prod.ext rfl (Subsingleton.elim _ _))

/-- The `Bool`-structure `b` of the interval restricts along `endHom c` to the structure `b` of
the point: over `ℝ²`, by the identity and the translation by `(c, 0)`, both pulling back the
constant `b` to the constant `b`. -/
theorem restricts_endHom_bool (b : Bool) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    (pointBoolFStr b).Restricts (intervalBoolFStructure b) (endHom c hc).top :=
  ⟨restrictionEndHomBool b c hc⟩

/-- The interval `[0, 1] ⊆ ℝ ⊆ ℝ²` carrying the constant `Bool`-structure `b`, an `F`-1-bordism
from the `b`-point to itself; its end restrictions compare `b` with the ends' structures, so the
interval from the `true`-point to the `false`-point is not of this form. -/
def boolArc (b : Bool) : FHaloedBordism (boolPoint b) (boolPoint b) where
  toHaloedBordism := interval
  fStructure := intervalBoolFStructure b
  restrictsIn := restrictionEndHomBool b 0 _
  restrictsOut := restrictionEndHomBool b 1 _

end QT.Witnesses.Geometry.Manifold.Bordism.Structured
