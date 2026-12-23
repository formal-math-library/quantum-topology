/-
Charts in which the cores of smooth tubes are linear.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.StraightLink

/-!
# Smooth tubes of a tame link

In the coordinates of disjoint smooth tubes of a closed smooth 3-manifold, the union of their
cores is linear.

## Main results

* `QuantumHyperbolic.exists_linearChart_of_tubes`
-/

noncomputable section

open Set Function Topology TopologicalSpace Metric OpenPartialHomeomorph
open scoped Manifold ContDiff

namespace QuantumHyperbolic

open Canon

/-- Euclidean 3-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M]

/-- About every point the union of the cores of smooth tubes is missed by, or linear in, a chart
of the maximal atlas. -/
theorem exists_linearChart_of_tubes {k : ℕ} {σ : Fin k → Circle × ℂ → M}
    (hσ : ∀ i, IsOpenEmbedding (σ i))
    (hσl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (σ i))
    (hd : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j))) (p : M) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧
      (Disjoint φ.source (⋃ i, σ i '' {q | q.2 = 0}) ∨ ∃ Λ : Submodule ℝ E3,
        ∀ q ∈ φ.source, q ∈ (⋃ i, σ i '' {q | q.2 = 0}) ↔ φ q ∈ Λ) := by
  by_cases hp : p ∈ ⋃ i, σ i '' {q | q.2 = 0}
  · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨v, rfl⟩ := IsOrientedTube.exists_solidTorusCoord x
    obtain ⟨Φ, hvΦ, hΦ⟩ := (TubeGluing.isLocalDiffeomorph_solidTorusCoord v).comp (𝓡 3) M
      (g := σ i) (hσl i _)
    have hval : σ i (solidTorusCoord v) = Φ v := hΦ hvΦ
    refine ⟨Φ.toOpenPartialHomeomorph.symm, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      _ Φ.contMDiffOn_invFun Φ.contMDiffOn_toFun, hval ▸ Φ.map_source hvΦ, .inr
      ⟨LinearMap.ker (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).toLinearMap ⊓
        LinearMap.ker (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).toLinearMap,
        fun q hq => ?_⟩⟩
    obtain ⟨w, hw, rfl⟩ : ∃ w ∈ Φ.source, Φ w = q :=
      ⟨_, Φ.map_target hq, Φ.right_inv hq⟩
    rw [show Φ.toOpenPartialHomeomorph.symm (Φ w) = w from Φ.left_inv hw, ← hΦ hw]
    show σ i (solidTorusCoord w) ∈ _ ↔ w 1 = 0 ∧ w 2 = 0
    rw [show w 1 = 0 ∧ w 2 = 0 ↔ (solidTorusCoord w).2 = 0 from (Complex.ext_iff (w := 0)
      (z := (solidTorusCoord w).2)).symm]
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, _, h, rfl⟩⟩
    obtain ⟨i', y, hy, e⟩ := mem_iUnion.1 h
    obtain rfl : i' = i := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨y, e⟩ ⟨_, rfl⟩
    exact (hσ i').injective e ▸ hy
  · have hX := isClosed_tubeCores hσ
    refine ⟨(chartAt E3 p).restrOpen _ hX.isOpen_compl,
      OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
        (contMDiffOn_chart.mono inter_subset_left) (contMDiffOn_chart_symm.mono inter_subset_left),
      ⟨mem_chart_source E3 p, hp⟩, .inl (disjoint_left.2 fun q hq => hq.2)⟩

end QuantumHyperbolic

end
