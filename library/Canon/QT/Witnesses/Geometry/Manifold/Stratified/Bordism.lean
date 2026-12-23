import Canon.Geometry.Manifold.Stratified.Bordism

open Set Topology Manifold TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

namespace QT.Witnesses.Geometry.Manifold.Stratified.Bordism

instance uniqueE0 : Unique (𝔼 0) where
  default := 0
  uniq _ := (Module.finrank_zero_iff.mp finrank_euclideanSpace_fin :
    Subsingleton (𝔼 0)).elim _ _

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- With one chart for all points, a constant vector is a continuous section of `TM`. -/
theorem continuous_constSection [IsManifold I 1 M] (hc : ∀ x y : M, chartAt H x = chartAt H y)
    (w : E) : Continuous (fun x : M => (⟨x, w⟩ : TangentBundle I M)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => (FiberBundle.continuousAt_totalSpace E _).2
    ⟨continuousAt_id, ?_⟩
  refine (continuousAt_const (y := w)).congr (Filter.Eventually.of_forall fun x => ?_)
  show w = fderivWithin ℝ ((chartAt H x₀).extend I ∘ ((chartAt H x).extend I).symm) (range I)
    ((chartAt H x).extend I x) w
  rw [hc x₀ x]
  exact (tangentCoordChange_self (I := I) (mem_extChartAt_source x)).symm

/-- With one chart for all points, a basis `B` of the model orients `M` (the constant frame). -/
def constOrientation [IsManifold I 1 M] (hc : ∀ x y : M, chartAt H x = chartAt H y) {m : ℕ}
    (B : Module.Basis (Fin m) ℝ E) : TangentOrientation I M m where
  toFun _ := B.orientation
  exists_frame _ := ⟨univ, Filter.univ_mem, fun i x => ⟨x, B i⟩,
    fun i => (continuous_constSection hc (B i)).continuousOn, true,
    fun _ _ => ⟨B, fun _ => ⟨rfl, rfl⟩, iff_of_true rfl rfl⟩⟩

end Helpers

/-- The single-chart manifold structure of an open embedding into the model. -/
theorem isManifold_singleton {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [Nonempty M]
    {f : M → H} (hf : IsOpenEmbedding f) :
    letI := hf.singletonChartedSpace; IsManifold I ∞ M :=
  letI := hf.singletonChartedSpace
  haveI := hf.singleton_hasGroupoid (contDiffGroupoid ∞ I)
  IsManifold.mk' I ∞ M

/-- The chart of a one-point space on `ℝ⁰`. -/
theorem isOpenEmbedding_unique (A : Type*) [TopologicalSpace A] [Unique A] :
    IsOpenEmbedding (fun _ : A => (0 : 𝔼 0)) :=
  (Homeomorph.homeomorphOfUnique A (𝔼 0)).isOpenEmbedding

/-- The identity of a filtration with oriented smooth strata. -/
def homId {H : ℕ → Type} [∀ j, TopologicalSpace (H j)] {I : ∀ j, ModelWithCorners ℝ (𝔼 j) (H j)}
    {X : Type*} [TopologicalSpace X] {m : ℕ} (S : OrientedStrata I X m) : S.Hom S where
  toFun := id
  continuous := continuous_id
  mapsTo _ := mapsTo_id _
  contMDiff _ := contMDiff_id
  isPreservedBy j x b b' h := by
    have hb : b' = b := Module.Basis.eq_of_apply_eq fun i => by
      rw [h i]
      show mfderiv (I j) (I j) id x (b i) = b i
      rw [mfderiv_id]
      rfl
    subst hb
    exact Iff.rfl

/-- The filtration sets `F_0 = {0} ⊆ F_1 = ℝ`. -/
def lineSet (j : ℤ) : Set ℝ := if j < 0 then ∅ else if j = 0 then {0} else univ

/-- The filtration `∅ ⊆ {0} ⊆ ℝ` of the real line. -/
def lineFiltration : Filtration ℝ 1 where
  set := lineSet
  monotone a b hab := by
    simp only [lineSet]
    split_ifs <;> first | exact empty_subset _ | exact subset_univ _ | exact subset_rfl |
      (exfalso; omega)
  set_neg_one := by simp [lineSet]
  set_top := by simp [lineSet]

theorem lineFiltration_stratum (j : ℤ) :
    lineFiltration.stratum j = if j = 0 then {0} else if j = 1 then {0}ᶜ else ∅ := by
  simp only [Filtration.stratum, lineFiltration, lineSet]
  split_ifs <;> first | omega | simp [compl_eq_univ_sdiff]

theorem lineFiltration_stratum_zero : lineFiltration.stratum ((0 : ℕ) : ℤ) = {0} := by
  rw [lineFiltration_stratum]; simp

theorem lineFiltration_stratum_one : lineFiltration.stratum ((1 : ℕ) : ℤ) = {0}ᶜ := by
  rw [lineFiltration_stratum]; simp

theorem lineFiltration_stratum_add_two (j : ℕ) :
    lineFiltration.stratum ((j + 2 : ℕ) : ℤ) = ∅ := by
  rw [lineFiltration_stratum]; simp only [if_neg (by omega : ((j + 2 : ℕ) : ℤ) ≠ 0),
    if_neg (by omega : ((j + 2 : ℕ) : ℤ) ≠ 1)]

instance : Unique (lineFiltration.stratum ((0 : ℕ) : ℤ)) where
  default := ⟨0, by rw [lineFiltration_stratum_zero]; rfl⟩
  uniq x := Subtype.ext ((Set.ext_iff.1 lineFiltration_stratum_zero x.1).1 x.2)

instance (j : ℕ) : IsEmpty (lineFiltration.stratum ((j + 2 : ℕ) : ℤ)) :=
  ⟨fun x => (Set.ext_iff.1 (lineFiltration_stratum_add_two j) x.1).1 x.2⟩

instance : Nonempty (lineFiltration.stratum ((1 : ℕ) : ℤ)) :=
  ⟨⟨1, by rw [lineFiltration_stratum_one]; exact one_ne_zero⟩⟩

/-- `ℝ ≃ₜ ℝ¹`. -/
def toE1 : ℝ ≃ₜ 𝔼 1 :=
  ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm).toHomeomorph

theorem isOpenEmbedding_lineOne :
    IsOpenEmbedding (fun x : lineFiltration.stratum ((1 : ℕ) : ℤ) => toE1 x.1) :=
  toE1.isOpenEmbedding.comp (IsOpen.isOpenEmbedding_subtypeVal (by
    rw [lineFiltration_stratum_one]; exact isOpen_compl_singleton))

/-- The charts of the strata: one global chart each. -/
@[instance_reducible]
def lineCharts : ∀ j : ℕ, ChartedSpace (𝔼 j) (lineFiltration.stratum j)
  | 0 => (isOpenEmbedding_unique _).singletonChartedSpace
  | 1 => isOpenEmbedding_lineOne.singletonChartedSpace
  | _ + 2 => ChartedSpace.empty _ _

theorem lineIsManifold : ∀ j : ℕ, letI := lineCharts j
    IsManifold (𝓡 j) ∞ (lineFiltration.stratum j)
  | 0 => isManifold_singleton (isOpenEmbedding_unique _)
  | 1 => isManifold_singleton isOpenEmbedding_lineOne
  | j + 2 => letI := lineCharts (j + 2); IsManifold.empty ∞

/-- The origin oriented `+`, the two half-lines oriented as `ℝ`. -/
def lineOrientation : ∀ j : ℕ, letI := lineCharts j; haveI := lineIsManifold j
    TangentOrientation (𝓡 j) (lineFiltration.stratum j) j
  | 0 => letI := lineCharts 0; haveI := lineIsManifold 0
    constOrientation (fun _ _ => rfl) (Module.Basis.empty _)
  | 1 => letI := lineCharts 1; haveI := lineIsManifold 1
    constOrientation (fun _ _ => rfl) (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  | j + 2 => letI := lineCharts (j + 2); haveI := lineIsManifold (j + 2)
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

theorem connectedComponentIn_compl_zero_of_pos {x : ℝ} (hx : 0 < x) :
    connectedComponentIn ({0}ᶜ : Set ℝ) x = Ioi 0 := by
  refine Subset.antisymm (fun y hy => ?_) (isPreconnected_Ioi.subset_connectedComponentIn hx
    fun z (hz : 0 < z) => hz.ne')
  by_contra hy0
  have hc := isPreconnected_iff_ordConnected.1 (isPreconnected_connectedComponentIn
    (F := ({0}ᶜ : Set ℝ)) (x := x))
  have h0 : (0 : ℝ) ∈ connectedComponentIn ({0}ᶜ : Set ℝ) x :=
    hc.out hy (mem_connectedComponentIn (by simpa using hx.ne')) ⟨not_lt.1 hy0, hx.le⟩
  exact connectedComponentIn_subset _ _ h0 rfl

theorem connectedComponentIn_compl_zero_of_neg {x : ℝ} (hx : x < 0) :
    connectedComponentIn ({0}ᶜ : Set ℝ) x = Iio 0 := by
  refine Subset.antisymm (fun y hy => ?_) (isPreconnected_Iio.subset_connectedComponentIn hx
    fun z (hz : z < 0) => hz.ne)
  by_contra hy0
  have hc := isPreconnected_iff_ordConnected.1 (isPreconnected_connectedComponentIn
    (F := ({0}ᶜ : Set ℝ)) (x := x))
  have h0 : (0 : ℝ) ∈ connectedComponentIn ({0}ᶜ : Set ℝ) x :=
    hc.out (mem_connectedComponentIn (by simpa using hx.ne)) hy ⟨hx.le, not_lt.1 hy0⟩
  exact connectedComponentIn_subset _ _ h0 rfl

theorem lineFiltration_strata_subset :
    lineFiltration.strata ⊆ {{0}, Ioi 0, Iio 0} := by
  rintro S ⟨j, x, hx, rfl⟩
  rw [lineFiltration_stratum] at hx ⊢
  split_ifs at hx ⊢ with h0 h1
  · rw [mem_singleton_iff.1 hx]
    refine Or.inl (Subset.antisymm (connectedComponentIn_subset _ _) ?_)
    exact singleton_subset_iff.2 (mem_connectedComponentIn rfl)
  · rcases lt_or_gt_of_ne (show x ≠ 0 from hx) with h | h
    · exact Or.inr (Or.inr (connectedComponentIn_compl_zero_of_neg h))
    · exact Or.inr (Or.inl (connectedComponentIn_compl_zero_of_pos h))
  · exact absurd hx (notMem_empty x)

theorem lineFiltration_isFrontierFinite : lineFiltration.IsFrontierFinite := by
  refine ⟨fun S hS T hT hne => ?_, ((Set.finite_singleton _).insert _ |>.insert _).subset
    lineFiltration_strata_subset⟩
  obtain ⟨y, hyS, hyT⟩ := hne
  have hS' := lineFiltration_strata_subset hS
  have hT' := lineFiltration_strata_subset hT
  simp only [mem_insert_iff, mem_singleton_iff] at hS' hT'
  rcases hS' with rfl | rfl | rfl <;> rcases hT' with rfl | rfl | rfl <;>
    simp only [closure_singleton, closure_Ioi, closure_Iio, mem_singleton_iff, mem_Ioi,
      mem_Iio, mem_Ici, mem_Iic] at hyS hyT ⊢ <;>
    first
    | exact subset_rfl
    | (intro z hz; simp only [mem_singleton_iff, mem_Ioi, mem_Iio, mem_Ici, mem_Iic] at hz ⊢;
        linarith)

/-- `ℝ` as a topological `1`-manifold (the chart `ℝ ≃ₜ ℝ¹`). -/
@[instance_reducible]
def lineChartedSpace : ChartedSpace (𝔼 1) ℝ := toE1.isOpenEmbedding.singletonChartedSpace

attribute [local instance] lineChartedSpace

/-- The real line with the origin as a `0`-dimensional defect: strata `{0}` (oriented `+`) and
`(-∞, 0)`, `(0, ∞)` (oriented as `ℝ`), the frontier and finiteness conditions holding.
Catalogue: qt-def-stratified-manifold-without-boundary. -/
def lineStratified : StratifiedManifold 1 ℝ where
  toFiltration := lineFiltration
  chartedSpace := lineCharts
  isManifold := lineIsManifold
  orientation := lineOrientation
  isFrontierFinite := lineFiltration_isFrontierFinite

/-- The filtration `∅ ⊆ {0} ⊆ ℝ` of the real line (the origin a point defect). -/
def lineFiltrationModel : Filtration ℝ 1 := lineFiltration

/-- The oriented strata of the line with the origin as a point defect. -/
def lineOrientedStrata : OrientedStrata (H := fun j => 𝔼 j) (fun j => 𝓡 j) ℝ 1 :=
  lineStratified.toOrientedStrata

/-- The identity of the line with the origin as a point defect. -/
def lineHomId : lineStratified.toOrientedStrata.Hom lineStratified.toOrientedStrata :=
  homId _

/-- The half-line charted on its own model `HalfSpaceModel 1`. -/
@[instance_reducible]
def halfLineChartedSpace : ChartedSpace (HalfSpaceModel 1) (EuclideanHalfSpace 1) :=
  chartedSpaceSelf (EuclideanHalfSpace 1)

attribute [local instance] halfLineChartedSpace

/-- The origin of the half-line. -/
def hlZero : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩

/-- The point `1` of the half-line. -/
def hlOne : EuclideanHalfSpace 1 := ⟨EuclideanSpace.single 0 1, by simp⟩

theorem hl_mem_interior (x : EuclideanHalfSpace 1) :
    x ∈ (halfSpaceModel 1).interior (EuclideanHalfSpace 1) ↔ 0 < x.val 0 := by
  show (𝓡∂ 1) x ∈ interior (range (𝓡∂ 1)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

theorem hl_mem_boundary (x : EuclideanHalfSpace 1) :
    x ∈ (halfSpaceModel 1).boundary (EuclideanHalfSpace 1) ↔ x = hlZero := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff, hl_mem_interior]
  refine ⟨fun h => Subtype.ext ?_, fun h => h ▸ lt_irrefl 0⟩
  have h0 : x.val 0 = 0 := le_antisymm (not_lt.1 h) x.2
  ext i
  fin_cases i
  exact h0

instance : Unique ((halfSpaceModel 1).boundary (EuclideanHalfSpace 1)) where
  default := ⟨hlZero, (hl_mem_boundary _).2 rfl⟩
  uniq x := Subtype.ext ((hl_mem_boundary _).1 x.2)

/-- The filtration sets `F_0 = ∅ ⊆ F_1 = [0, ∞)`. -/
def hlSet (j : ℤ) : Set (EuclideanHalfSpace 1) := if j < 1 then ∅ else univ

/-- The trivial filtration of the half-line: a single `1`-stratum. -/
def hlFiltration : Filtration (EuclideanHalfSpace 1) 1 where
  set := hlSet
  monotone a b hab := by
    simp only [hlSet]
    split_ifs <;> first | exact empty_subset _ | exact subset_univ _ | exact subset_rfl |
      (exfalso; omega)
  set_neg_one := by simp [hlSet]
  set_top := by simp [hlSet]

theorem hlFiltration_stratum (j : ℤ) : hlFiltration.stratum j = if j = 1 then univ else ∅ := by
  simp only [Filtration.stratum, hlFiltration, hlSet]
  split_ifs <;> first | omega | simp

theorem mem_hlFiltration_stratum_one (x : EuclideanHalfSpace 1) :
    x ∈ hlFiltration.stratum ((1 : ℕ) : ℤ) := by
  rw [hlFiltration_stratum]; simp

instance : IsEmpty (hlFiltration.stratum ((0 : ℕ) : ℤ)) :=
  ⟨fun x => by simpa using (Set.ext_iff.1 (hlFiltration_stratum _) x.1).1 x.2⟩

instance (j : ℕ) : IsEmpty (hlFiltration.stratum ((j + 2 : ℕ) : ℤ)) :=
  ⟨fun x => by
    have := (Set.ext_iff.1 (hlFiltration_stratum _) x.1).1 x.2
    rw [if_neg (by omega)] at this
    exact this⟩

instance : Nonempty (hlFiltration.stratum ((1 : ℕ) : ℤ)) :=
  ⟨⟨hlZero, mem_hlFiltration_stratum_one _⟩⟩

theorem isOpenEmbedding_hlOne :
    IsOpenEmbedding (fun x : hlFiltration.stratum ((1 : ℕ) : ℤ) => (x.1 : HalfSpaceModel 1)) :=
  IsOpen.isOpenEmbedding_subtypeVal (by rw [hlFiltration_stratum]; simp)

/-- The charts of the strata: the `1`-stratum charted by its inclusion. -/
@[instance_reducible]
def hlCharts : ∀ j : ℕ, ChartedSpace (HalfSpaceModel j) (hlFiltration.stratum j)
  | 0 => ChartedSpace.empty _ _
  | 1 => isOpenEmbedding_hlOne.singletonChartedSpace
  | _ + 2 => ChartedSpace.empty _ _

theorem hlIsManifold : ∀ j : ℕ, letI := hlCharts j
    IsManifold (halfSpaceModel j) ∞ (hlFiltration.stratum j)
  | 0 => letI := hlCharts 0; IsManifold.empty ∞
  | 1 => isManifold_singleton (I := halfSpaceModel 1) isOpenEmbedding_hlOne
  | j + 2 => letI := hlCharts (j + 2); IsManifold.empty ∞

/-- The half-line oriented as `ℝ`. -/
def hlOrientation : ∀ j : ℕ, letI := hlCharts j; haveI := hlIsManifold j
    TangentOrientation (halfSpaceModel j) (hlFiltration.stratum j) j
  | 0 => letI := hlCharts 0; haveI := hlIsManifold 0
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | 1 => letI := hlCharts 1; haveI := hlIsManifold 1
    constOrientation (fun _ _ => rfl) (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  | j + 2 => letI := hlCharts (j + 2); haveI := hlIsManifold (j + 2)
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- The boundary point's filtration: `∂M ∩ F_{j+1}`. -/
def bdFiltration : Filtration ((halfSpaceModel 1).boundary (EuclideanHalfSpace 1)) (1 - 1) where
  set j := Subtype.val ⁻¹' hlSet (j + 1)
  monotone a b hab := preimage_mono (hlFiltration.monotone (by omega : a + 1 ≤ b + 1))
  set_neg_one := by simp [hlSet]
  set_top := by simp [hlSet]

theorem bdFiltration_stratum (j : ℤ) : bdFiltration.stratum j = if j = 0 then univ else ∅ := by
  simp only [Filtration.stratum, bdFiltration, hlSet]
  split_ifs <;> first | omega | simp

instance : Unique (bdFiltration.stratum ((0 : ℕ) : ℤ)) where
  default := ⟨default, by rw [bdFiltration_stratum]; simp⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

instance (j : ℕ) : IsEmpty (bdFiltration.stratum ((j + 1 : ℕ) : ℤ)) :=
  ⟨fun x => by
    have := (Set.ext_iff.1 (bdFiltration_stratum _) x.1).1 x.2
    rw [if_neg (by omega)] at this
    exact this⟩

/-- The charts of the boundary's strata. -/
@[instance_reducible]
def bdCharts : ∀ j : ℕ, ChartedSpace (𝔼 j) (bdFiltration.stratum j)
  | 0 => (isOpenEmbedding_unique _).singletonChartedSpace
  | _ + 1 => ChartedSpace.empty _ _

theorem bdIsManifold : ∀ j : ℕ, letI := bdCharts j
    IsManifold (𝓡 j) ∞ (bdFiltration.stratum j)
  | 0 => isManifold_singleton (isOpenEmbedding_unique _)
  | j + 1 => letI := bdCharts (j + 1); IsManifold.empty ∞

/-- The boundary point oriented `-` (outward normal first: `∂[0, ∞) = -{0}`). -/
def bdOrientation : ∀ j : ℕ, letI := bdCharts j; haveI := bdIsManifold j
    TangentOrientation (𝓡 j) (bdFiltration.stratum j) j
  | 0 => letI := bdCharts 0; haveI := bdIsManifold 0
    (constOrientation (fun _ _ => rfl) (Module.Basis.empty _)).neg
  | j + 1 => letI := bdCharts (j + 1); haveI := bdIsManifold (j + 1)
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- The stratified boundary `∂[0, ∞) = -{0}`. -/
def bdStrata : OrientedStrata (H := fun j => 𝔼 j) (fun j => 𝓡 j)
    ((halfSpaceModel 1).boundary (EuclideanHalfSpace 1)) (1 - 1) where
  toFiltration := bdFiltration
  chartedSpace := bdCharts
  isManifold := bdIsManifold
  orientation := bdOrientation

theorem hl_meets_interior : ∀ S ∈ hlFiltration.strata,
    (S ∩ (halfSpaceModel 1).interior (EuclideanHalfSpace 1)).Nonempty := by
  rintro S ⟨j, x, hx, rfl⟩
  rw [hlFiltration_stratum] at hx ⊢
  split_ifs at hx ⊢
  · rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ, univ_inter]
    exact ⟨hlOne, (hl_mem_interior _).2 (by simp [hlOne])⟩
  · exact absurd hx (notMem_empty x)

theorem hl_interior_preconnected :
    PreconnectedSpace ((halfSpaceModel 1).interior (EuclideanHalfSpace 1)) := by
  rw [← isPreconnected_iff_preconnectedSpace]
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have : Subtype.val '' (halfSpaceModel 1).interior (EuclideanHalfSpace 1) =
      {y : 𝔼 1 | 0 < (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ) y} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hl_mem_interior x).1 hx
    · intro hy
      exact ⟨⟨y, le_of_lt hy⟩, (hl_mem_interior _).2 hy, rfl⟩
  have h := (convex_halfSpace_gt
    (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ).toLinearMap.isLinear 0).isPreconnected
  exact this ▸ h

theorem hl_interior_isFrontierFinite :
    (hlFiltration.restrict ((halfSpaceModel 1).interior (EuclideanHalfSpace 1))).IsFrontierFinite :=
  by
  have := hl_interior_preconnected
  have hsub : (hlFiltration.restrict
      ((halfSpaceModel 1).interior (EuclideanHalfSpace 1))).strata ⊆ {univ} := by
    rintro S ⟨j, x, hx, rfl⟩
    have hst : (hlFiltration.restrict
        ((halfSpaceModel 1).interior (EuclideanHalfSpace 1))).stratum j =
        Subtype.val ⁻¹' hlFiltration.stratum j := rfl
    rw [hst, hlFiltration_stratum] at hx ⊢
    split_ifs at hx ⊢
    · rw [preimage_univ, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      rfl
    · simp at hx
  refine ⟨fun S hS T hT _ => ?_, (finite_singleton _).subset hsub⟩
  rw [mem_singleton_iff.1 (hsub hS), mem_singleton_iff.1 (hsub hT), closure_univ]

/-- The closed half-line `[0, ∞)`, trivially stratified (one `1`-stratum oriented as `ℝ`), its
boundary the point `0` oriented `-` (outward normal first).
Catalogue: qt-def-stratified-manifold-with-boundary. -/
def halfLine : StratifiedManifoldWithBoundary 1 (EuclideanHalfSpace 1) where
  toFiltration := hlFiltration
  chartedSpace := hlCharts
  isManifold := hlIsManifold
  orientation := hlOrientation
  boundary_stratum j := by
    rcases j with _ | _ | j
    · ext x
      exact ⟨fun ⟨p, _, _⟩ => isEmptyElim p, fun ⟨h, _⟩ =>
        isEmptyElim (⟨x, h⟩ : hlFiltration.stratum ((0 : ℕ) : ℤ))⟩
    · ext x
      exact ⟨fun ⟨p, hp, hpx⟩ => hpx ▸ ⟨p.2, hp⟩, fun ⟨h, hb⟩ => ⟨⟨x, h⟩, hb, rfl⟩⟩
    · ext x
      exact ⟨fun ⟨p, _, _⟩ => isEmptyElim p, fun ⟨h, _⟩ =>
        isEmptyElim (⟨x, h⟩ : hlFiltration.stratum ((j + 2 : ℕ) : ℤ))⟩
  meets_interior := hl_meets_interior
  interior_isFrontierFinite := hl_interior_isFrontierFinite
  boundaryCharts := (isOpenEmbedding_unique _).singletonChartedSpace
  boundary := bdStrata
  boundary_isFrontierFinite :=
    ⟨fun _ _ _ _ ⟨x, _, hxT⟩ y _ => Subsingleton.elim x y ▸ hxT, Set.toFinite _⟩
  boundary_set _ := rfl
  boundary_incl j := by
    rcases j with _ | j
    · let _ : ChartedSpace (HalfSpaceModel (0 + 1)) (hlFiltration.stratum ((0 + 1 : ℕ) : ℤ)) :=
        hlCharts 1
      have _ : IsManifold (halfSpaceModel (0 + 1)) ∞ (hlFiltration.stratum ((0 + 1 : ℕ) : ℤ)) :=
        hlIsManifold 1
      let _ : ChartedSpace (𝔼 0) (bdStrata.stratum ((0 : ℕ) : ℤ)) := bdCharts 0
      have _ : IsManifold (𝓡 0) ∞ (bdStrata.stratum ((0 : ℕ) : ℤ)) := bdIsManifold 0
      have _ : Subsingleton (bdStrata.stratum ((0 : ℕ) : ℤ)) :=
        inferInstanceAs (Subsingleton (bdFiltration.stratum ((0 : ℕ) : ℤ)))
      let ι : bdStrata.stratum ((0 : ℕ) : ℤ) → hlFiltration.stratum ((0 + 1 : ℕ) : ℤ) :=
        fun y => ⟨y.1.1, mem_hlFiltration_stratum_one _⟩
      have hι : ∀ y, (ι y).1 = hlZero := fun y => (hl_mem_boundary _).1 y.1.2
      refine ⟨ι, fun _ => rfl, ⟨⟨𝔼 1, inferInstance, inferInstance, fun y => ?_⟩,
        IsEmbedding.of_subsingleton _⟩, ?_⟩
      · refine IsImmersionAtOfComplement.mk_of_charts
          (ContinuousLinearEquiv.uniqueProd (R := ℝ) (N := 𝔼 0) (M := 𝔼 1))
          (chartAt (𝔼 0) y) (chartAt (HalfSpaceModel (0 + 1)) (ι y)) (mem_chart_source _ _)
          (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
          (IsManifold.chart_mem_maximalAtlas _) (fun z _ => by
            obtain rfl := Subsingleton.elim y z
            exact mem_chart_source (HalfSpaceModel (0 + 1)) (ι y)) ?_
        intro u _
        simp only [Function.comp_apply]
        rw [Subsingleton.elim (((chartAt (𝔼 0) y).extend (𝓡 0)).symm u) y]
        show ((ι y).1 : EuclideanHalfSpace 1).val = _
        rw [hι]
        simp [hlZero]
      · intro y c e _ hneg
        have : Subsingleton (TangentSpace (𝓡 0) y) := inferInstanceAs (Subsingleton (𝔼 0))
        rw [Module.Basis.orientation_isEmpty e]
        have h2 : (bdStrata.orientation 0).toFun y = -positiveOrientation :=
          congrArg (fun o => -o)
            (Module.Basis.orientation_isEmpty (Module.Basis.empty (TangentSpace (𝓡 0) y)))
        refine iff_of_false (fun h => ?_) (fun h => Module.Ray.ne_neg_self _ (h.trans h2))
        have hpos := ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation_eq_iff_det_pos
          c).1 h.symm
        simp [Module.Basis.det_apply, Matrix.det_unique, Module.Basis.toMatrix_apply] at hpos
        exact absurd hneg (not_lt.2 hpos.le)
    · have _ : IsEmpty (bdStrata.stratum ((j + 1 : ℕ) : ℤ)) :=
        inferInstanceAs (IsEmpty (bdFiltration.stratum ((j + 1 : ℕ) : ℤ)))
      let _ : ChartedSpace (HalfSpaceModel (j + 1 + 1))
          (hlFiltration.stratum ((j + 1 + 1 : ℕ) : ℤ)) := hlCharts (j + 2)
      exact ⟨fun y => isEmptyElim y, fun y => isEmptyElim y,
        ⟨⟨ℝ, inferInstance, inferInstance, fun y => isEmptyElim y⟩, IsEmbedding.of_subsingleton _⟩,
        fun y => isEmptyElim y⟩

/-- The identity of the trivially stratified half-line. -/
def halfLineHomId : halfLine.Hom halfLine where
  toHom := homId _
  boundaryHom := homId _
  boundaryHom_apply _ := rfl

end QT.Witnesses.Geometry.Manifold.Stratified.Bordism
