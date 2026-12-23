import Canon.Geometry.Manifold.EmbeddedSubmanifold.DiffeoType
import Canon.Geometry.Manifold.EmbeddedSubmanifold.DiffeoType.Sanity

open Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.EmbeddedSubmanifold.DiffeoType

/-- The `x`-axis inclusion `x ↦ (x, 0)`. -/
def axisIncl (x : ℝ) : ℝ × ℝ := (x, 0)

/-- In the identity charts of `ℝ` and `ℝ²`, the axis inclusion is `x ↦ (x, 0)`: an immersion
with complement `ℝ`. -/
theorem isImmersionOfComplement_axisIncl :
    IsImmersionOfComplement ℝ 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ axisIncl := fun x =>
  IsImmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))
    (chartAt ℝ x) (chartAt (ℝ × ℝ) (axisIncl x)) (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas _)
    (fun _ _ => trivial) (fun _ _ => rfl)

/-- The axis inclusion is a topological embedding: the first projection retracts it. -/
theorem isEmbedding_axisIncl : IsEmbedding axisIncl :=
  Function.LeftInverse.isEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst
    (continuous_id.prodMk continuous_const)

/-- The axis inclusion is a `C^∞` embedding `ℝ → ℝ²`. -/
theorem isSmoothEmbedding_axisIncl : IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ axisIncl :=
  ⟨isImmersionOfComplement_axisIncl.isImmersion, isEmbedding_axisIncl⟩

/-- The `x`-axis inclusion `ℝ → ℝ²`, `x ↦ (x, 0)`, as a point of `Emb(ℝ, ℝ²)`: a smooth
embedding of the line into the plane; the plane has no boundary, so its image misses `∂ℝ² = ∅`
(Definition B.2 with `M = ℝ`, `N = ℝ²`). -/
def axisEmbedding : InteriorEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ℝ (ℝ × ℝ) where
  toFun := axisIncl
  isSmoothEmbedding := isSmoothEmbedding_axisIncl
  disjoint_boundary := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact Set.disjoint_empty _

theorem axisEmbedding_toFun (x : ℝ) : axisEmbedding.toFun x = (x, 0) := rfl

/-- The axis inclusion is not onto the plane — `(0, 1)` is not on the `x`-axis. -/
theorem not_mem_range_axisEmbedding : ((0 : ℝ), (1 : ℝ)) ∉ range axisEmbedding.toFun := by
  rintro ⟨x, hx⟩
  exact zero_ne_one (congrArg Prod.snd hx : (0 : ℝ) = 1)

/-- The vertical translation `(x, s) ↦ (x, s + c)` of `ℝ²`, as a chart with source and target
the whole plane. -/
def transChart (c : ℝ) : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toFun q := (q.1, q.2 + c)
  invFun q := (q.1, q.2 - c)
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' q _ := Prod.ext rfl (add_sub_cancel_right q.2 c)
  right_inv' q _ := Prod.ext rfl (sub_add_cancel q.2 c)
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
  continuousOn_invFun := (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn

theorem transChart_apply (c : ℝ) (q : ℝ × ℝ) : transChart c q = (q.1, q.2 + c) := rfl

theorem transChart_source (c : ℝ) : (transChart c).source = univ := rfl

/-- The translation chart is `C^∞` with `C^∞` inverse, so it belongs to the maximal `C^∞` atlas
of the plane. -/
theorem transChart_mem_maximalAtlas (c : ℝ) :
    transChart c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ) := by
  refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid (G := contDiffGroupoid ∞ 𝓘(ℝ, ℝ × ℝ))
    (mem_groupoid_of_pregroupoid.2 ⟨?_, ?_⟩)
  · exact ((contDiff_fst.prodMk (contDiff_snd.add (contDiff_const (c := c)))).contDiffOn).congr
      fun q _ => rfl
  · exact ((contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const (c := c)))).contDiffOn).congr
      fun q _ => rfl

/-- The axis translated to height `t`: `x ↦ (x, t)`. -/
def shiftedAxisIncl (t : ℝ) (x : ℝ) : ℝ × ℝ := (x, t)

/-- In the identity chart of `ℝ` and the translation chart `(x, s) ↦ (x, s - t)` of `ℝ²`, the
translated axis inclusion is `x ↦ (x, 0)`: an immersion with complement `ℝ`. -/
theorem isImmersionOfComplement_shiftedAxisIncl (t : ℝ) :
    IsImmersionOfComplement ℝ 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (shiftedAxisIncl t) := fun x =>
  IsImmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))
    (chartAt ℝ x) (transChart (-t)) (mem_chart_source _ _) (mem_univ _)
    (IsManifold.chart_mem_maximalAtlas x) (transChart_mem_maximalAtlas (-t))
    (fun _ _ => mem_univ _) fun y _ => by
      show (y, t + -t) = (y, (0 : ℝ))
      exact Prod.ext rfl (add_neg_cancel t)

theorem isEmbedding_shiftedAxisIncl (t : ℝ) : IsEmbedding (shiftedAxisIncl t) :=
  Function.LeftInverse.isEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst
    (continuous_id.prodMk continuous_const)

theorem isSmoothEmbedding_shiftedAxisIncl (t : ℝ) :
    IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (shiftedAxisIncl t) :=
  ⟨(isImmersionOfComplement_shiftedAxisIncl t).isImmersion, isEmbedding_shiftedAxisIncl t⟩

/-- The translated axis `x ↦ (x, t)` as a point of `Emb(ℝ, ℝ²)`. -/
def shiftedAxisEmbedding (t : ℝ) : InteriorEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ℝ (ℝ × ℝ) where
  toFun := shiftedAxisIncl t
  isSmoothEmbedding := isSmoothEmbedding_shiftedAxisIncl t
  disjoint_boundary := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact Set.disjoint_empty _

/-- The line `ℝ¹ = EuclideanSpace ℝ (Fin 1)`, the parameter manifold of the plot (named
carrier, modelled on `𝓡 1`). -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

/-- The family `t ↦ (x ↦ (x, t))`, `t ∈ ℝ¹`, as a map `ℝ¹ → Emb(ℝ, ℝ²)`. -/
def axisFamily (t : Line) : InteriorEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ℝ (ℝ × ℝ) :=
  shiftedAxisEmbedding (t 0)

theorem axisFamily_toFun (t : Line) (x : ℝ) : (axisFamily t).toFun x = (x, t 0) := rfl

/-- `((t, x), s) ↦ (t, (x, s + t₀))`: the linear isomorphism `(ℝ¹ × ℝ) × ℝ ≃ ℝ¹ × ℝ²` carrying
the slice `s = 0` onto the image of the adjoint map `(t, x) ↦ (t, (x, t₀))`. -/
def axisFamilyEquiv : ((Line × ℝ) × ℝ) ≃L[ℝ] Line × (ℝ × ℝ) :=
  (ContinuousLinearEquiv.prodAssoc ℝ Line ℝ ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ Line).skewProd (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))
      ((0 : Line →L[ℝ] ℝ).prod (PiLp.proj 2 (fun _ : Fin 1 => ℝ) (0 : Fin 1))))

theorem axisFamilyEquiv_apply (t : Line) (x s : ℝ) :
    axisFamilyEquiv ((t, x), s) = (t, (x + 0, s + t 0)) := rfl

/-- The adjoint map `(t, x) ↦ (t, (x, t₀))` of the family is an immersion `ℝ¹ × ℝ → ℝ¹ × ℝ²`
with complement `ℝ`, in the identity charts. -/
theorem isImmersionOfComplement_axisFamilyAdjoint :
    IsImmersionOfComplement ℝ ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) ∞
      (fun q : Line × ℝ => (q.1, (axisFamily q.1).toFun q.2)) := fun q =>
  IsImmersionAtOfComplement.mk_of_charts axisFamilyEquiv (chartAt _ q)
    (chartAt _ (q.1, (axisFamily q.1).toFun q.2)) (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas q) (IsManifold.chart_mem_maximalAtlas _)
    (fun _ _ => ⟨trivial, trivial⟩) fun y _ => by
      show (y.1, (y.2, y.1 0)) = (y.1, (y.2 + 0, 0 + y.1 0))
      exact Prod.ext rfl (Prod.ext (add_zero y.2).symm (zero_add _).symm)

/-- The adjoint map is a topological embedding: `(t, (x, s)) ↦ (t, x)` retracts it. -/
theorem isEmbedding_axisFamilyAdjoint :
    IsEmbedding (fun q : Line × ℝ => (q.1, (axisFamily q.1).toFun q.2)) :=
  Function.LeftInverse.isEmbedding (f := fun q : Line × (ℝ × ℝ) => (q.1, q.2.1)) (fun _ => rfl)
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    (by
      show Continuous fun q : Line × ℝ => (q.1, (q.2, q.1 0))
      fun_prop)

/-- Definition B.2 for the family: `(t, x) ↦ (t, (x, t₀))` is a smooth embedding
`ℝ¹ × ℝ → ℝ¹ × ℝ²` over `ℝ¹`. -/
theorem isEmbeddingPlot_axisFamily :
    IsEmbeddingPlot 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ℝ (ℝ × ℝ) (k := 1) axisFamily :=
  ⟨isImmersionOfComplement_axisFamilyAdjoint.isImmersion, isEmbedding_axisFamilyAdjoint⟩

/-- The one-parameter family of translated axis inclusions `t ↦ (x ↦ (x, t))`, `t ∈ ℝ¹`: a plot
of `Emb(ℝ, ℝ²)` with parameter manifold `U = ℝ¹` (`k = 1`), its adjoint `(t, x) ↦ (t, (x, t))`
a smooth embedding `ℝ¹ × ℝ → ℝ¹ × ℝ²` over `ℝ¹` (Definition B.2 with `M = ℝ`, `N = ℝ²`). -/
def axisFamilyPlot : EmbeddingPlot 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ℝ (ℝ × ℝ) where
  dim := 1
  Dom := Line
  toFun := axisFamily
  isPlot := isEmbeddingPlot_axisFamily

/-- The plot is not constant — parameters of different heights give different
embeddings. -/
theorem axisFamilyPlot_toFun_ne {t t' : Line} (h : t 0 ≠ t' 0) :
    axisFamilyPlot.toFun t ≠ axisFamilyPlot.toFun t' := fun he =>
  h (congrArg (fun e : InteriorEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ℝ (ℝ × ℝ) => (e.toFun 0).2) he)

/-- The embeddings at heights `0` and `1` differ. -/
theorem axisFamilyPlot_zero_ne_one :
    axisFamilyPlot.toFun (0 : Line) ≠
      axisFamilyPlot.toFun (WithLp.toLp 2 fun _ : Fin 1 => (1 : ℝ) : Line) :=
  axisFamilyPlot_toFun_ne (by simp)

/-- The constant plot at the axis inclusion, `t ↦ (x ↦ (x, 0))`: its adjoint is
`Prod.map id axisIncl` (a degenerate-ish sibling, kept for comparison). -/
theorem isEmbeddingPlot_const :
    IsEmbeddingPlot 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ℝ (ℝ × ℝ) (k := 1) (fun _ : Line => axisEmbedding) :=
  IsSmoothEmbedding.prodMap (I := 𝓡 1) (J := 𝓡 1) .id isSmoothEmbedding_axisIncl

end QT.Witnesses.Geometry.Manifold.EmbeddedSubmanifold.DiffeoType
