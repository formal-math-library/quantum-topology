import Canon.Skein.Module.Relation
import Mathlib.Topology.Maps.Basic


noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace RelationChartEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)]

theorem injective_of_mem_orientedCharts (o : ManifoldOrientation IM M)
    {β : C(SkeinCube, M)} (hβ : β ∈ SkeinCube.orientedCharts o) : Function.Injective β := by
  obtain ⟨T, hT, rfl⟩ := SkeinCube.isTameBall_of_mem_orientedCharts o hβ
  refine hT.injective.comp fun p q h => Subtype.ext ?_
  have h' := congrArg Subtype.val h
  simp only [SkeinCube.halfBall, ContinuousMap.coe_mk] at h'
  exact smul_right_injective _ (by norm_num) h'

theorem isClosedEmbedding_of_mem_orientedCharts (o : ManifoldOrientation IM M)
    {β : C(SkeinCube, M)} (hβ : β ∈ SkeinCube.orientedCharts o) : IsClosedEmbedding β := by
  have : T2Space M := hβ.1
  have : CompactSpace SkeinCube := isCompact_iff_compactSpace.mp isCompact_Icc
  exact β.continuous.isClosedEmbedding (injective_of_mem_orientedCharts o hβ)

theorem isEmbedding_of_mem_orientedCharts (o : ManifoldOrientation IM M)
    {β : C(SkeinCube, M)} (hβ : β ∈ SkeinCube.orientedCharts o) : IsEmbedding β :=
  (isClosedEmbedding_of_mem_orientedCharts o hβ).isEmbedding

theorem exists_isClosedEmbedding_of_isUnionUnknot (o : ManifoldOrientation IM M)
    {L L' : FramedLink M} (h : L.IsUnionUnknot o L') :
    ∃ β : C(SkeinCube, M), IsClosedEmbedding β ∧ Disjoint (range β) L.ribbon ∧
      L'.ribbon = L.ribbon ∪ β '' Kauffman.unknotRibbon ∧
      IsClosed (β '' Kauffman.unknotRibbon) := by
  obtain ⟨β, hβ, hd, hL⟩ := h
  have he := isClosedEmbedding_of_mem_orientedCharts o hβ
  refine ⟨β, he, hd, hL, he.isClosedMap _ ?_⟩
  have hx : Continuous fun p : SkeinCube => p.1.1 := by fun_prop
  have hy : Continuous fun p : SkeinCube => p.1.2.1 := by fun_prop
  have hz : Continuous fun p : SkeinCube => p.1.2.2 := by fun_prop
  have hr : Continuous fun p : SkeinCube => p.1.1 ^ 2 + p.1.2.1 ^ 2 :=
    (hx.pow 2).add (hy.pow 2)
  exact (isClosed_eq hz continuous_const).inter
    ((isClosed_le continuous_const hr).inter (isClosed_le hr continuous_const))

end RelationChartEmbedding
