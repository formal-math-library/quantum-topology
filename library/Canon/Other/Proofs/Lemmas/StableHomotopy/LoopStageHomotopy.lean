import Canon.Other.Proofs.Lemmas.StableHomotopy.LoopStages
import Canon.Other.Proofs.Lemmas.Topology.ConeCompression
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SimplexDegree
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The homotopy and homology of the stages of cones on all loops of a sphere

In the stage `i` the sphere carries all homotopy up to degree `N + i`: the stage is path connected,
its groups in the degrees `p ≤ N + i` other than `0` and `N` vanish, and the degree of simplices of
the sphere passes to it. So a multiple that kills the chains on cocycles kills its homology.

## Main statements

* `Canon.StableHomotopy.subsingleton_homotopyGroup_loopStage`
* `Canon.StableHomotopy.exists_boundary_eq_nsmul_loopStage`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology Topology.Homotopy
open LinkHomology

theorem pathConnectedSpace_loopStage {N : ℕ} (hN : 0 < N) :
    ∀ i, PathConnectedSpace (loopStage N i).1
  | 0 => by
    have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast Nat.lt_add_of_pos_left hN) _ zero_le_one)
    exact (sphereWedgeHomeomorphSphere N).symm.surjective.pathConnectedSpace
      (sphereWedgeHomeomorphSphere N).symm.continuous
  | i + 1 =>
    have := pathConnectedSpace_loopStage hN i
    MappingCone.pathConnectedSpace (g := stageAttach N i) (x₀ := (loopStage N i).2) rfl

/-- Below `N + i + 1` the only homotopy of the stage `i` in positive degree is in degree `N`. -/
theorem subsingleton_homotopyGroup_loopStage (N : ℕ) :
    ∀ i p, p < N ∨ (N < p ∧ p ≤ N + i) →
      Subsingleton (π_ p (loopStage N i).1 (loopStage N i).2)
  | 0, p, h => by
    have hp : p < N := h.elim id fun h => absurd h.2 (by omega)
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.ind with
    | _ f =>
      induction b using Quotient.ind with
      | _ g =>
        exact Quotient.sound ((genLoop_homotopic_const_sphereWedge hp f).trans
          (genLoop_homotopic_const_sphereWedge hp g).symm)
  | i + 1, p, h => by
    rcases lt_or_eq_of_le (show p ≤ N + 1 + i from h.elim (fun h => by omega) fun h => by omega)
      with hp | rfl
    · exact MappingCone.subsingleton_homotopyGroup (g := stageAttach N i) (x₀ := (loopStage N i).2)
        rfl hp.le (subsingleton_homotopyGroup_loopStage N i p
          (h.imp_right fun h => ⟨h.1, by omega⟩))
    · exact MappingCone.subsingleton_homotopyGroup_of_attaches (g := stageAttach N i)
        (x₀ := (loopStage N i).2) rfl fun l => ⟨l, fun w => rfl⟩

theorem isEmbedding_stageInclusion (N : ℕ) :
    ∀ i, Topology.IsEmbedding (stageInclusion N i)
  | 0 => Topology.IsEmbedding.id
  | i + 1 => (MappingCone.isClosedEmbedding_ofTarget (g := stageAttach N i)
      (x₀ := (loopStage N i).2) rfl).isEmbedding.comp (isEmbedding_stageInclusion N i)

/-- Maps of cubes of dimension at most `N + 1` compress into the sphere, keeping fixed what already
lies there. -/
theorem exists_homotopicRel_sphere (N : ℕ) :
    ∀ i, ∀ j ≤ N + 1, ∀ f : C(Fin j → I, (loopStage N i).1),
      ∃ f₁ : C(Fin j → I, sphereWedge N Unit), f.HomotopicRel ((stageInclusion N i).comp f₁)
        (f ⁻¹' Set.range (stageInclusion N i))
  | 0, _, _, f => ⟨f, ⟨ContinuousMap.HomotopyRel.refl f _⟩⟩
  | i + 1, j, hj, f => by
    let ι := MappingCone.ofTarget (stageAttach N i) SphereWedge.base (loopStage N i).2
    obtain ⟨f₀, ⟨G⟩⟩ := MappingCone.exists_homotopicRel_target (g := stageAttach N i)
      (x₀ := (loopStage N i).2) rfl (show j ≤ N + 1 + i by omega) f
    obtain ⟨f₁, ⟨G'⟩⟩ := exists_homotopicRel_sphere N i j hj f₀
    have hS : f ⁻¹' Set.range (stageInclusion N (i + 1)) ⊆ f ⁻¹' Set.range ι :=
      fun y ⟨z, hz⟩ => ⟨stageInclusion N i z, hz⟩
    let G₁ : f.HomotopyRel (ι.comp f₀) (f ⁻¹' Set.range (stageInclusion N (i + 1))) :=
      ⟨G.toHomotopy, fun t y hy => G.eq_fst t (hS hy)⟩
    let G₂ : (ι.comp f₀).HomotopyRel (ι.comp ((stageInclusion N i).comp f₁))
        (f ⁻¹' Set.range (stageInclusion N (i + 1))) :=
      ⟨(G'.compContinuousMap ι).toHomotopy, fun t y hy => (G'.compContinuousMap ι).eq_fst t (by
        obtain ⟨z, hz⟩ := hy
        exact ⟨z, MappingCone.injective_ofTarget (g := stageAttach N i) (x₀ := (loopStage N i).2)
          rfl (hz.trans (G.fst_eq_snd (hS ⟨z, hz⟩)))⟩)⟩
    exact ⟨f₁, ⟨G₁.trans G₂⟩⟩

/-- A multiple that kills the chains on cocycles of degree `N` in dimension `m + 1` kills the
homology of that dimension of a stage with no homotopy above `N` up to there. -/
theorem exists_boundary_eq_nsmul_loopStage {N : ℕ} (hN : 0 < N) {i m e : ℕ} (hm : m + 1 ≤ N + i)
    (he : ∀ z : simplexCocycles N (m + 1) →₀ ℤ, cocycleBoundary N m z = 0 →
      ∃ w, cocycleBoundary N (m + 1) w = e • z)
    {c : singularChains (loopStage N i).1 (m + 1)}
    (hc : singularBoundary (loopStage N i).1 m c = 0) :
    ∃ w, singularBoundary (loopStage N i).1 (m + 1) w = e • c := by
  have := pathConnectedSpace_loopStage hN i
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨deg, hdeg⟩ := exists_isSimplexDegree_sphereWedge M
  obtain ⟨deg', hdeg'⟩ := exists_isSimplexDegree_of_compression
    (isEmbedding_stageInclusion (M + 1) i) hdeg fun j hj f => by
      obtain ⟨f₁, ⟨G⟩⟩ := exists_homotopicRel_sphere (M + 1) i j hj f
      exact ⟨G.toHomotopy.toContinuousMap, G.apply_zero, fun y => ⟨f₁ y, (G.apply_one y).symm⟩,
        fun t y hy => G.eq_fst t hy⟩
  rw [stageInclusion_base] at hdeg'
  exact exists_boundary_eq_nsmul_of_degree hdeg' hN
    (fun p _ hp => subsingleton_homotopyGroup_loopStage _ i p (.inl hp))
    (fun p hp hp' => subsingleton_homotopyGroup_loopStage _ i p (.inr ⟨hp, by omega⟩)) he hc

end StableHomotopy

end Canon

end
