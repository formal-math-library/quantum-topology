/-
The model of the exterior of a fundamental shadow link as a manifold with boundary.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorCharts

/-!
# The exterior as a manifold

The inverses of the parametrisations at the frames are charts of the model of the exterior in
the half-space, so it is a manifold with boundary, and its boundary is the image of the cuts.

## Main definitions

* `FundamentalShadowLink.cellChartedSpace`: the charts.

## Main results

* `FundamentalShadowLink.isTopologicalManifold_cellSpace`.
* `FundamentalShadowLink.boundary_cellSpace`: the boundary is `D.cellBoundary`.
* `FundamentalShadowLink.nonempty_boundary_cellSpace`.
-/

noncomputable section

open Set Topology

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

namespace CellFrame

variable (C : CellFrame (g := g))

/-- The chart at a frame. -/
def chart : OpenPartialHomeomorph D.CellSpace (EuclideanHalfSpace 3) :=
  haveI : Nonempty C.domain := ⟨C.centre⟩
  ((C.isOpenEmbedding_param D).toOpenPartialHomeomorph (C.param D)).symm.trans
    (C.isOpen_domain.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : C.domain → _))

theorem chart_source : (C.chart D).source = range (C.param D) := by
  simp [chart]

theorem chart_param (y : C.domain) : C.chart D (C.param D y) = y.1 := by
  simp [chart, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

end CellFrame

/-- A frame at a representative of a point. -/
def frameAt (z : D.CellSpace) : CellFrame (g := g) :=
  (exists_cellFrame (g := g) (Function.surjInv Quot.mk_surjective z)).choose

theorem param_frameAt (z : D.CellSpace) :
    (D.frameAt z).param D (D.frameAt z).centre = z := by
  rw [(D.frameAt z).param_centre D, frameAt,
    (exists_cellFrame (g := g) (Function.surjInv Quot.mk_surjective z)).choose_spec]
  exact Function.surjInv_eq Quot.mk_surjective z

theorem mem_chart_frameAt_source (z : D.CellSpace) : z ∈ ((D.frameAt z).chart D).source := by
  rw [CellFrame.chart_source]
  exact ⟨_, D.param_frameAt z⟩

/-- The charts of the model of the exterior. -/
@[reducible] def cellChartedSpace : ChartedSpace (EuclideanHalfSpace 3) D.CellSpace where
  atlas := range fun z => (D.frameAt z).chart D
  chartAt z := (D.frameAt z).chart D
  mem_chart_source := D.mem_chart_frameAt_source
  chart_mem_atlas z := ⟨z, rfl⟩

/-- The model of the exterior is a three-manifold. -/
theorem isTopologicalManifold_cellSpace : TopManifold.IsTopologicalManifold 3 D.CellSpace :=
  haveI := D.t2Space_cellSpace
  haveI := D.compactSpace_cellSpace
  TopManifold.isTopologicalManifold_of_compactSpace fun z =>
    ⟨_, D.mem_chart_frameAt_source z⟩

/-- **The boundary** of the model of the exterior is the image of the cuts. -/
theorem boundary_cellSpace : TopManifold.boundary 3 D.CellSpace = D.cellBoundary := by
  ext z
  rw [TopManifold.mem_boundary_iff_of_mem_source _ (D.mem_chart_frameAt_source z)]
  have key : ∀ C : CellFrame (g := g), C.param D C.centre = z →
      ((C.chart D z).1 0 = 0 ↔ z ∈ D.cellBoundary) := by
    rintro C rfl
    rw [C.chart_param, C.param_mem_cellBoundary_iff]
  exact key _ (D.param_frameAt z)

/-- The boundary is not empty. -/
theorem nonempty_boundary_cellSpace : (TopManifold.boundary 3 D.CellSpace).Nonempty := by
  rw [D.boundary_cellSpace]
  let q : OctCell := ⟨![5 / 12, 5 / 12, 1 / 12, 1 / 12], ⟨fun n => by fin_cases n <;> norm_num,
    fun i j h => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num⟩, by
    simp [Fin.sum_univ_four]; norm_num⟩
  exact ⟨D.cellMk (⟨0, D.pos⟩, q, false), D.cellMk_mem_cellBoundary_iff.2
    ⟨0, 1, by decide, by show (5 : ℝ) / 12 + 5 / 12 = 5 / 6; norm_num⟩⟩

end FundamentalShadowLink

end
