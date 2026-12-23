import Canon.Topology.ThreeManifold.ThurstonNorm.NormMinimizing
import Canon.Topology.ThreeManifold.ThurstonNorm.NormMinimizing.Sanity


universe u

noncomputable section

namespace NormMinimizingFurtherChecks

open scoped Manifold

theorem not_isNormMinimizing_of_class_eq_zero {F M : Type u} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [CompactSpace F] [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M] [T2Space M] (f : C(F, M))
    (o : (TopCat.of F).OrientingCycle ((𝓡∂ 2).boundary F) 2)
    (hM : Nonempty ((TopCat.of M).OrientingCycle ((𝓡∂ 3).boundary M) 3))
    (h0 : ((TopCat.of M).relativeBoundaries ((𝓡∂ 3).boundary M) 2).mkQ
      (TopCat.pushRealChain (TopCat.ofHom f) 2 o.cycle) = 0)
    (hpos : 0 < Surface.chiMinus F) : ¬ f.IsNormMinimizing o hM := by
  intro h
  let : ChartedSpace (EuclideanHalfSpace 2) PEmpty.{u + 1} := ChartedSpace.empty _ _
  let e : C(PEmpty.{u + 1}, M) :=
    ⟨fun x => isEmptyElim x, (Topology.IsOpenEmbedding.of_isEmpty _).continuous⟩
  let o₀ := NormMinimizingSanity.zeroOrientingCycle PEmpty.{u + 1}
    ((𝓡∂ 2).boundary PEmpty.{u + 1}) 2
  have he := NormMinimizingSanity.isNormMinimizing_of_isEmpty e o₀ hM
  have hle := h.2 PEmpty.{u + 1} e o₀ he.1.1 (he.2.trans h0.symm)
  rw [NormMinimizingSanity.chiMinus_of_isEmpty PEmpty.{u + 1}] at hle
  omega

end NormMinimizingFurtherChecks

end
