import Canon.Published2.EmbeddedGraph
import Canon.Published2.PlaneTopology.ComplementaryDomain
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests of the complementary domains

* for a closed set: the connected open sets off `K` whose boundary lies on `K`;
* the two complementary domains of the unit circle in the plane;
* the faces of an embedded graph.
-/

namespace Published2.PlaneTopology.ComplementaryDomainTests

open Set Metric

/-- In a locally connected space the complementary domains of a closed set are the connected open
sets that do not meet it and whose boundary lies on it. -/
theorem isComplementaryDomain_iff {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {K U : Set X} (hK : IsClosed K) :
    IsComplementaryDomain K U ↔ IsConnected U ∧ IsOpen U ∧ Disjoint U K ∧ frontier U ⊆ K := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨isConnected_connectedComponentIn_iff.2 hx, hK.isOpen_compl.connectedComponentIn,
      subset_compl_iff_disjoint_right.1 (connectedComponentIn_subset _ _), fun y hy => ?_⟩
    by_contra hyK
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hy.1 _ hK.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hyK)
    rw [hK.isOpen_compl.connectedComponentIn.frontier_eq] at hy
    refine hy.2 ?_
    rw [connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hyK
  · rintro ⟨⟨⟨x, hx⟩, hU⟩, hU', hd, hf⟩
    have hUK : U ⊆ Kᶜ := subset_compl_iff_disjoint_right.2 hd
    refine ⟨x, hUK hx, Subset.antisymm ?_ (hU.subset_connectedComponentIn hx hUK)⟩
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hU'
      isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure)
      (fun y hy => ?_) ⟨x, mem_connectedComponentIn (hUK hx), hx⟩
    by_contra! h
    rw [mem_union, not_or, notMem_compl_iff] at h
    exact connectedComponentIn_subset _ _ hy (hf (hU'.frontier_eq ▸ ⟨h.2, h.1⟩))

/-- The unit circle has two complementary domains in the plane, its inside and its outside. -/
theorem isComplementaryDomain_circle (U : Set ℂ) :
    IsComplementaryDomain (sphere 0 1) U ↔ U = ball 0 1 ∨ U = (closedBall 0 1)ᶜ := by
  have h1 : IsComplementaryDomain (sphere (0 : ℂ) 1) (ball 0 1) := by
    refine (isComplementaryDomain_iff isClosed_sphere).2 ⟨isConnected_ball one_pos, isOpen_ball,
      sphere_disjoint_ball.symm, ?_⟩
    exact frontier_ball_subset_sphere
  have h2 : IsComplementaryDomain (sphere (0 : ℂ) 1) (closedBall 0 1)ᶜ := by
    refine (isComplementaryDomain_iff isClosed_sphere).2 ⟨?_, isClosed_closedBall.isOpen_compl,
      ?_, ?_⟩
    · have h := (isConnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) zero_le_one).prod
        (isConnected_Ioi (a := (1 : ℝ)))
      convert h.image (fun p => p.2 • p.1) (by fun_prop) using 1
      ext z
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_image, mem_prod,
        mem_sphere_zero_iff_norm, mem_Ioi, Prod.exists]
      constructor
      · intro hz
        have hz' : ‖z‖ ≠ 0 := (one_pos.trans hz).ne'
        exact ⟨‖z‖⁻¹ • z, ‖z‖, ⟨by simp [hz'], hz⟩, smul_inv_smul₀ hz' z⟩
      · rintro ⟨w, r, ⟨hw, hr⟩, rfl⟩
        rwa [norm_smul, hw, mul_one, Real.norm_of_nonneg (one_pos.trans hr).le]
    · exact disjoint_compl_left_iff_subset.2 sphere_subset_closedBall
    · rw [frontier_compl]
      exact frontier_closedBall_subset_sphere
  refine ⟨?_, by rintro (rfl | rfl) <;> assumption⟩
  have h3 {D : Set ℂ} {x : ℂ} (hD : IsComplementaryDomain (sphere (0 : ℂ) 1) D) (hx : x ∈ D) :
      connectedComponentIn (sphere 0 1)ᶜ x = D := by
    obtain ⟨y, -, rfl⟩ := hD
    exact (connectedComponentIn_eq hx).symm
  rintro ⟨x, hx, rfl⟩
  by_cases h : x ∈ ball (0 : ℂ) 1
  · exact .inl (h3 h1 h)
  · refine .inr (h3 h2 fun h' => hx ?_)
    rw [← closedBall_sdiff_ball]
    exact ⟨h', h⟩

/-- The faces of a graph embedded in a space are the complementary domains of the set of its
points. -/
theorem mem_faces_iff {X : Type*} [TopologicalSpace X] (G : Graph X (Set X)) (U : Set X) :
    U ∈ EmbeddedGraph.faces G ↔ IsComplementaryDomain (EmbeddedGraph.carrier G) U :=
  .rfl

end Published2.PlaneTopology.ComplementaryDomainTests
