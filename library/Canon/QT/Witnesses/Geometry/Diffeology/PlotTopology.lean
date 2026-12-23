import Canon.Geometry.Diffeology.PlotTopology
import Canon.Geometry.Diffeology.PlotTopology.Sanity
import Mathlib.Geometry.Manifold.Instances.Sphere

open Topology Manifold ContDiff Set TopologicalSpace Metric

namespace QT.Witnesses.Geometry.Diffeology.PlotTopology

/-- The canonical plot of `ℝ³` given by the inclusion of the unit sphere `S²`, a smooth manifold
modelled on `ℝ²`. -/
noncomputable def spherePlot : ManifoldPlot (EuclideanSpace ℝ (Fin 3)) where
  dim := 2
  Dom := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  toContinuousMap := ⟨Subtype.val, continuous_subtype_val⟩

/-- The quasi-topological space of a topological space `X`: the plots `J → X` are the continuous
maps out of compact Hausdorff spaces `J`. -/
def ofTopologicalSpace (X : Type) [TopologicalSpace X] : QuasiTopologicalSpace.{0, 0} X where
  plots _ _ _ _ := {p | Continuous p}
  const_mem _ _ _ _ _ := continuous_const
  comp_mem := fun {_ _} _ _ _ _ _ _ {_} hp {_} hf => hp.comp hf
  mem_iff_of_isClosed := fun {J} _ _ _ J₁ J₂ h₁ h₂ hd hu p => by
    refine ⟨fun hp => ⟨hp.comp continuous_subtype_val, hp.comp continuous_subtype_val⟩,
      fun ⟨hp₁, hp₂⟩ => continuous_iff_continuousAt.2 fun x => ?_⟩
    rcases (hu ▸ mem_univ x : x ∈ J₁ ∪ J₂) with hx | hx
    · have h₁' : J₁ ∈ 𝓝 x := Filter.mem_of_superset
        (h₂.isOpen_compl.mem_nhds (Set.disjoint_left.1 hd hx))
        fun y hy => (hu ▸ mem_univ y : y ∈ J₁ ∪ J₂).resolve_right hy
      exact (show ContinuousOn p J₁ from
        continuousOn_iff_continuous_domRestrict.2 hp₁).continuousAt h₁'
    · have h₂' : J₂ ∈ 𝓝 x := Filter.mem_of_superset
        (h₁.isOpen_compl.mem_nhds (Set.disjoint_right.1 hd hx))
        fun y hy => (hu ▸ mem_univ y : y ∈ J₁ ∪ J₂).resolve_left hy
      exact (show ContinuousOn p J₂ from
        continuousOn_iff_continuous_domRestrict.2 hp₂).continuousAt h₂'
  mem_iff_of_surjective := fun {_ _} _ _ _ _ _ _ {_} hf hs _ =>
    ⟨fun hp => hp.comp hf, fun hp => (hf.isClosedMap.isQuotientMap hf hs).continuous_iff.2 hp⟩

/-- The quasi-topological space underlying the real line: its plots are the continuous maps
`J → ℝ` out of compact Hausdorff spaces `J`. -/
def qtR : QuasiTopologicalSpace.{0, 0} ℝ :=
  ofTopologicalSpace ℝ

/-- Check: the plots of `qtR` out of a compact Hausdorff space `J` are the continuous maps. -/
theorem qtR_plots_iff (J : Type) [TopologicalSpace J] [CompactSpace J] [T2Space J]
    (p : J → ℝ) : p ∈ qtR.plots J ↔ Continuous p :=
  Iff.rfl

/-- The translation `x ↦ x + 1` of `ℝ` as an open smooth embedding `ℝ → ℝ`. -/
noncomputable def translationOne : OpenSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ :=
  TopologicalSpace.PlotTopologySanity.translationEmb 1

end QT.Witnesses.Geometry.Diffeology.PlotTopology

