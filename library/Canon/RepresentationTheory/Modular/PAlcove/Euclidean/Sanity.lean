import Canon.RepresentationTheory.Modular.PAlcove.Euclidean
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

namespace PAlcoveEuclideanSanity

open RootPairing

/-- For a pairing with the coroots `±1` and `P = B`, a point lies off every affine coroot
hyperplane iff it is not an integer. -/
theorem mem_pAlcoveComplement_empty_iff (P : RootPairing (Fin 2) ℝ ℝ ℝ)
    (h0 : ∀ x, P.coroot' 0 x = x) (h1 : ∀ x, P.coroot' 1 x = -x) (x : ℝ) :
    x ∈ P.pAlcoveComplement ∅ ↔ ∀ n : ℤ, x ≠ n := by
  have hW : ∀ y : ℝ, y ∈ (P.pWall ∅ : Set ℝ) := fun y => (P.mem_pWall ∅ y).2 fun _ hi => hi.elim
  constructor
  · intro hx n e
    refine hx.2 0 n (fun hs => ?_) (by rw [h0]; exact e)
    have a : P.coroot' 0 0 = n := hs (hW 0)
    have b : P.coroot' 0 1 = n := hs (hW 1)
    rw [h0] at a b
    linarith
  · intro h
    refine ⟨hW x, fun i n _ e => ?_⟩
    fin_cases i
    · exact h n ((h0 x).symm.trans e)
    · have e' : -x = n := (h1 x).symm.trans e
      exact h (-n) (by push_cast; linarith)

/-- For a pairing with the coroots `±1` and `P = B`, the point `1/2` lies off every affine coroot
hyperplane. -/
theorem half_mem_pAlcoveComplement_empty (P : RootPairing (Fin 2) ℝ ℝ ℝ)
    (h0 : ∀ x, P.coroot' 0 x = x) (h1 : ∀ x, P.coroot' 1 x = -x) :
    (1 / 2 : ℝ) ∈ P.pAlcoveComplement ∅ := by
  rw [PAlcoveEuclideanSanity.mem_pAlcoveComplement_empty_iff P h0 h1]
  intro n e
  have a : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have b : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  omega

/-- For a pairing with the coroots `±1`, `P = B` and the usual topology of `ℝ`, the fundamental
alcove `(0, 1)` is a connected component of the complement `P.pAlcoveComplement ∅`, i.e. it
belongs to `P.pAlcoves ∅`. -/
theorem Ioo_mem_pAlcoves_empty (P : RootPairing (Fin 2) ℝ ℝ ℝ)
    (h0 : ∀ x, P.coroot' 0 x = x) (h1 : ∀ x, P.coroot' 1 x = -x) :
    Set.Ioo (0 : ℝ) 1 ∈ P.pAlcoves ∅ := by
  have hm := PAlcoveEuclideanSanity.mem_pAlcoveComplement_empty_iff P h0 h1
  have hS : Set.Ioo (0 : ℝ) 1 ⊆ P.pAlcoveComplement ∅ := by
    intro x hx
    rw [hm]
    intro n hn
    rw [hn] at hx
    have a : (0 : ℤ) < n := by exact_mod_cast hx.1
    have b : n < 1 := by exact_mod_cast hx.2
    omega
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨1 / 2, hS h12,
    Set.Subset.antisymm (isPreconnected_Ioo.subset_connectedComponentIn h12 hS) ?_⟩
  intro y hy
  have hC := isPreconnected_connectedComponentIn (F := P.pAlcoveComplement ∅) (x := (1 / 2 : ℝ))
  have hmem := mem_connectedComponentIn (hS h12)
  have hsub := connectedComponentIn_subset (P.pAlcoveComplement ∅) (1 / 2 : ℝ)
  rw [Set.mem_Ioo]
  refine ⟨not_le.mp fun hy0 => ?_, not_le.mp fun hy1 => ?_⟩
  · exact (hm 0).1 (hsub (hC.Icc_subset hy hmem ⟨hy0, by norm_num⟩)) 0 (by norm_num)
  · exact (hm 1).1 (hsub (hC.Icc_subset hmem hy ⟨by norm_num, hy1⟩)) 1 (by norm_num)

/-- For every topology on `ℝ` that makes it a Hausdorff topological real vector space, and a
pairing with the coroots `±1`, the fundamental alcove `(0, 1)` is a P-alcove for `P = B`. Would
fail if the components were taken in a topology other than the one bound by the instances (the
discrete one gives points).
Catalogue: rt-def-p-alcove. -/
theorem Ioo_mem_euclideanPAlcoves_empty_of_coroot :
    ∀ (t : TopologicalSpace ℝ) (ht₁ : @IsTopologicalAddGroup ℝ t _)
      (ht₂ : @ContinuousSMul ℝ ℝ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace t)
      (ht₃ : @T2Space ℝ t) (P : RootPairing (Fin 2) ℝ ℝ ℝ),
      (∀ x, P.coroot' 0 x = x) → (∀ x, P.coroot' 1 x = -x) →
        Set.Ioo (0 : ℝ) 1 ∈ @RootPairing.euclideanPAlcoves _ _ _ _ _ _ _ P t ht₁ ht₂ ht₃ _ ∅ := by
  intro t ht₁ ht₂ ht₃ P h0 h1
  obtain rfl := unique_topology_of_t2 ht₁ ht₂ ht₃
  exact PAlcoveEuclideanSanity.Ioo_mem_pAlcoves_empty P h0 h1

/-- For a pairing with the coroots `±1` and `L = {α}` (`W_P = 0`), the point `{0}` is a P-alcove:
the hyperplane `H_{α̌,0}` contains `W_P` and is kept.
Catalogue: rt-def-p-alcove. -/
theorem singleton_zero_mem_euclideanPAlcoves_zero_of_coroot :
    ∀ P : RootPairing (Fin 2) ℝ ℝ ℝ, (∀ x, P.coroot' 0 x = x) →
      ({0} : Set ℝ) ∈ P.euclideanPAlcoves {0} := by
  intro P h0
  have hW : ∀ y ∈ (P.pWall {0} : Set ℝ), y = 0 := fun y hy => by
    rw [← h0 y]
    exact (P.mem_pWall _ _).1 hy 0 (Set.mem_singleton 0)
  have hz : (0 : ℝ) ∈ P.pAlcoveComplement {0} :=
    ⟨zero_mem _, fun i n hn e => hn fun y hy => by
      change P.coroot' i y = n
      rw [hW y hy]
      exact e⟩
  exact ⟨0, hz, Set.Subset.antisymm (Set.singleton_subset_iff.2 (mem_connectedComponentIn hz))
    fun y hy => hW y (connectedComponentIn_subset _ _ hy).1⟩

/-- Near miss for `[ContinuousSMul ℝ M]`: the discrete topology on `ℝ` makes it a Hausdorff
topological additive group, scalar multiplication is not continuous into it, and there the
auxiliary `pAlcoves ∅` has the point `{1/2}` as a component: the helper then has one-point
members, which are not the printed P-alcoves.
Catalogue: rt-def-p-alcove. -/
theorem discrete_near_miss_of_coroot :
    ∀ P : RootPairing (Fin 2) ℝ ℝ ℝ, (∀ x, P.coroot' 0 x = x) → (∀ x, P.coroot' 1 x = -x) →
      @IsTopologicalAddGroup ℝ ⊥ _ ∧ @T2Space ℝ ⊥ ∧
        ¬ @ContinuousSMul ℝ ℝ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace ⊥ ∧
        ({1 / 2} : Set ℝ) ∈ @RootPairing.pAlcoves _ _ _ _ _ _ _ P ⊥ ∅ := by
  intro P h0 h1
  have hx := PAlcoveEuclideanSanity.half_mem_pAlcoveComplement_empty P h0 h1
  have hA : @IsTopologicalAddGroup ℝ ⊥ _ := by
    let _t : TopologicalSpace ℝ := ⊥
    have : DiscreteTopology ℝ := ⟨rfl⟩
    exact { continuous_add := continuous_of_discreteTopology
            continuous_neg := continuous_of_discreteTopology }
  have hT : @T2Space ℝ ⊥ := by
    let _t : TopologicalSpace ℝ := ⊥
    have : DiscreteTopology ℝ := ⟨rfl⟩
    infer_instance
  refine ⟨hA, hT, fun hs => ?_, ?_⟩
  · have e := unique_topology_of_t2 hA hs hT
    have ho : @IsOpen ℝ ⊥ ({0} : Set ℝ) := by
      let _t : TopologicalSpace ℝ := ⊥
      have : DiscreteTopology ℝ := ⟨rfl⟩
      exact isOpen_discrete _
    rw [e] at ho
    exact not_isOpen_singleton (0 : ℝ) ho
  · let _t : TopologicalSpace ℝ := ⊥
    have : DiscreteTopology ℝ := ⟨rfl⟩
    refine ⟨1 / 2, hx, Set.Subset.antisymm
      (Set.singleton_subset_iff.2 (mem_connectedComponentIn hx)) fun y hy => ?_⟩
    exact isPreconnected_connectedComponentIn.subsingleton hy (mem_connectedComponentIn hx)

/-- Near miss for `[T2Space M]`: the indiscrete topology on `ℝ` makes it a topological additive
group with continuous scalar multiplication and is not Hausdorff, and there the auxiliary
`pAlcoves ∅` has the whole complement of the affine coroot hyperplanes as its one component (it
contains `1/2` and `3/2`).
Catalogue: rt-def-p-alcove. -/
theorem indiscrete_near_miss_of_coroot :
    ∀ P : RootPairing (Fin 2) ℝ ℝ ℝ, (∀ x, P.coroot' 0 x = x) → (∀ x, P.coroot' 1 x = -x) →
      @IsTopologicalAddGroup ℝ ⊤ _ ∧
        @ContinuousSMul ℝ ℝ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace ⊤ ∧
        ¬ @T2Space ℝ ⊤ ∧ P.pAlcoveComplement ∅ ∈ @RootPairing.pAlcoves _ _ _ _ _ _ _ P ⊤ ∅ := by
  intro P h0 h1
  have hx := PAlcoveEuclideanSanity.half_mem_pAlcoveComplement_empty P h0 h1
  have hA : @IsTopologicalAddGroup ℝ ⊤ _ := by
    let _t : TopologicalSpace ℝ := ⊤
    exact { continuous_add := continuous_top
            continuous_neg := continuous_top }
  refine ⟨hA, @ContinuousSMul.mk ℝ ℝ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace ⊤
    continuous_top, fun h => ?_, ?_⟩
  · obtain ⟨u, v, hu, hv, h0u, h1v, huv⟩ := @t2_separation ℝ ⊤ h 0 1 zero_ne_one
    rcases (TopologicalSpace.isOpen_top_iff u).1 hu with rfl | rfl
    · exact h0u.elim
    rcases (TopologicalSpace.isOpen_top_iff v).1 hv with rfl | rfl
    · exact h1v.elim
    exact Set.univ_nonempty.ne_empty (Set.disjoint_univ.1 huv)
  · let _t : TopologicalSpace ℝ := ⊤
    have hpre : IsPreconnected (P.pAlcoveComplement ∅) := by
      intro u v hu hv _ ⟨a, has, hau⟩ ⟨b, _, hbv⟩
      rcases (TopologicalSpace.isOpen_top_iff u).1 hu with rfl | rfl
      · exact hau.elim
      rcases (TopologicalSpace.isOpen_top_iff v).1 hv with rfl | rfl
      · exact hbv.elim
      exact ⟨a, has, Set.mem_univ a, Set.mem_univ a⟩
    exact ⟨1 / 2, hx, Set.Subset.antisymm
      (hpre.subset_connectedComponentIn hx subset_rfl) (connectedComponentIn_subset _ _)⟩

end PAlcoveEuclideanSanity
