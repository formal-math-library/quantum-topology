import Canon.Geometry.Manifold.Jet.Transversality
import Mathlib.Geometry.Manifold.Instances.Real


open Set Manifold Topology
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.Jet.Transversality

abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

def origin : Set E2 := {0}

def puncturedPlane : TopologicalSpace.Opens E2 := ⟨{0}ᶜ, isOpen_compl_singleton⟩

instance : Unique origin := inferInstanceAs (Unique ({0} : Set E2))

def originChart : OpenPartialHomeomorph origin (EuclideanSpace ℝ (Fin 0)) :=
  (Homeomorph.homeomorphOfUnique origin (EuclideanSpace ℝ (Fin 0))).toOpenPartialHomeomorph

instance originChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 0)) origin :=
  originChart.singletonChartedSpace (by simp [originChart])

instance : IsManifold (𝓡 0) ∞ origin := originChart.isManifold_singleton (by simp [originChart])

theorem isSmoothEmbedding_origin :
    IsSmoothEmbedding (𝓡 0) (𝓡 2) ∞ (Subtype.val : origin → E2) := by
  refine ⟨⟨E2, inferInstance, inferInstance, fun x => ?_⟩, IsEmbedding.subtypeVal⟩
  refine IsImmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.uniqueProd ℝ E2 (EuclideanSpace ℝ (Fin 0)))
    originChart (OpenPartialHomeomorph.refl E2) (by simp [originChart]) (by simp)
    ?_ ?_ (by simp) fun u _ => ?_
  · have := IsManifold.chart_mem_maximalAtlas (I := 𝓡 0) (n := ∞) x
    rwa [originChart.singletonChartedSpace_chartAt_eq] at this
  · exact IsManifold.subset_maximalAtlas (chart_mem_atlas E2 (0 : E2))
  · have h0 : (originChart.symm u : E2) = 0 := Set.mem_singleton_iff.1 (originChart.symm u).2
    simp [Function.comp, h0]

def coneStratum : Bool → Set E2
  | false => origin
  | true => (puncturedPlane : Set E2)

def coneDim : Bool → ℕ
  | false => 0
  | true => 2

@[reducible] def coneChartedSpace :
    ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (coneDim i))) (coneStratum i)
  | false => originChartedSpace
  | true => inferInstanceAs (ChartedSpace E2 puncturedPlane)

def cone : Stratification (𝓡 2) E2 where
  Index := Bool
  stratum := coneStratum
  dim := coneDim
  chartedSpace := coneChartedSpace
  isSmoothEmbedding
    | false => isSmoothEmbedding_origin
    | true => IsSmoothEmbedding.of_opens (I := 𝓡 2) (n := ∞) puncturedPlane
  pairwise_disjoint i j h := by
    cases i <;> cases j <;> first
      | exact absurd rfl h
      | exact disjoint_compl_right
      | exact disjoint_compl_left
  iUnion_eq_univ := by
    refine eq_univ_of_forall fun p => mem_iUnion.2 ?_
    by_cases hp : p = 0
    · exact ⟨false, hp⟩
    · exact ⟨true, hp⟩

theorem cone_dim :
    cone.dim false = 0 ∧ cone.dim true = 2 := ⟨rfl, rfl⟩


end QT.Witnesses.Geometry.Manifold.Jet.Transversality
