import Canon.RepresentationTheory.Modular.PAlcove.EuclideanChambers
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

namespace PAlcoveEuclideanChambersSanity

open RootPairing

/-- For a pairing with the coroots `±1`, each coroot is the identity or its negative. -/
theorem coroot'_eq_or_eq_neg (P : RootPairing (Fin 2) ℝ ℝ ℝ)
    (h0 : ∀ x, P.coroot' 0 x = x) (h1 : ∀ x, P.coroot' 1 x = -x) (i : Fin 2) (x : ℝ) :
    P.coroot' i x = x ∨ P.coroot' i x = -x := by
  fin_cases i
  exacts [Or.inl (h0 x), Or.inr (h1 x)]

/-- For a pairing with the coroots `±1` and `P = B`, a point lies off every linear coroot
hyperplane iff it is not `0`. -/
theorem mem_pChamberComplement_empty_iff (P : RootPairing (Fin 2) ℝ ℝ ℝ)
    (h0 : ∀ x, P.coroot' 0 x = x) (h1 : ∀ x, P.coroot' 1 x = -x) (x : ℝ) :
    x ∈ P.pChamberComplement ∅ ↔ x ≠ 0 := by
  have hc := PAlcoveEuclideanChambersSanity.coroot'_eq_or_eq_neg P h0 h1
  have hW : ∀ y : ℝ, y ∈ (P.pWall ∅ : Set ℝ) := fun y => (P.mem_pWall ∅ y).2 fun _ hi => hi.elim
  have hnot : ∀ i, ¬ ((P.pWall ∅ : Set ℝ) ⊆ {y | P.coroot' i y = 0}) := by
    intro i hs
    have a : P.coroot' i 1 = 0 := hs (hW 1)
    rcases hc i 1 with e | e <;> rw [e] at a <;> norm_num at a
  refine ⟨fun h e => h.2 0 (hnot 0) (by rw [h0]; exact e), fun h => ⟨hW x, ?_⟩⟩
  intro i _ e
  rcases hc i x with e' | e' <;> rw [e'] at e
  · exact h e
  · exact h (neg_eq_zero.mp e)

/-- For a pairing with the coroots `±1`, `P = B` and the usual topology of `ℝ`, the half-line
`(0, ∞)` is a component of the complement of the linear coroot hyperplanes. -/
theorem Ioi_mem_pChambers_empty (P : RootPairing (Fin 2) ℝ ℝ ℝ)
    (h0 : ∀ x, P.coroot' 0 x = x) (h1 : ∀ x, P.coroot' 1 x = -x) :
    Set.Ioi (0 : ℝ) ∈ P.pChambers ∅ := by
  have hm := PAlcoveEuclideanChambersSanity.mem_pChamberComplement_empty_iff P h0 h1
  have hS : Set.Ioi (0 : ℝ) ⊆ P.pChamberComplement ∅ := fun x hx => (hm x).2 (ne_of_gt hx)
  have h1m : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  refine ⟨1, hS h1m,
    Set.Subset.antisymm (isPreconnected_Ioi.subset_connectedComponentIn h1m hS) ?_⟩
  intro y hy
  have hC := isPreconnected_connectedComponentIn (F := P.pChamberComplement ∅) (x := (1 : ℝ))
  have hmem := mem_connectedComponentIn (hS h1m)
  have hsub := connectedComponentIn_subset (P.pChamberComplement ∅) (1 : ℝ)
  rw [Set.mem_Ioi]
  refine not_le.mp fun hy0 => ?_
  exact (hm 0).1 (hsub (hC.Icc_subset hy hmem ⟨hy0, by norm_num⟩)) rfl

/-- For a pairing with the coroots `±1`, `P = B` and the usual topology of `ℝ`, the half-line
`(-∞, 0)` is a component of the complement of the linear coroot hyperplanes. -/
theorem Iio_mem_pChambers_empty (P : RootPairing (Fin 2) ℝ ℝ ℝ)
    (h0 : ∀ x, P.coroot' 0 x = x) (h1 : ∀ x, P.coroot' 1 x = -x) :
    Set.Iio (0 : ℝ) ∈ P.pChambers ∅ := by
  have hm := PAlcoveEuclideanChambersSanity.mem_pChamberComplement_empty_iff P h0 h1
  have hS : Set.Iio (0 : ℝ) ⊆ P.pChamberComplement ∅ := fun x hx => (hm x).2 (ne_of_lt hx)
  have h1m : (-1 : ℝ) ∈ Set.Iio (0 : ℝ) := by norm_num
  refine ⟨-1, hS h1m,
    Set.Subset.antisymm (isPreconnected_Iio.subset_connectedComponentIn h1m hS) ?_⟩
  intro y hy
  have hC := isPreconnected_connectedComponentIn (F := P.pChamberComplement ∅) (x := (-1 : ℝ))
  have hmem := mem_connectedComponentIn (hS h1m)
  have hsub := connectedComponentIn_subset (P.pChamberComplement ∅) (-1 : ℝ)
  rw [Set.mem_Iio]
  refine not_le.mp fun hy0 => ?_
  exact (hm 0).1 (hsub (hC.Icc_subset hmem hy ⟨by norm_num, hy0⟩)) rfl

/-- For a pairing with the coroots `±1`, `L = {α}` and any topology on `ℝ`, the point `{0}` is a
component of the complement in `W_P = 0`: the hyperplane `H_{α̌,0}` contains `W_P` and is kept. -/
theorem singleton_zero_mem_pChambers_zero [TopologicalSpace ℝ] (P : RootPairing (Fin 2) ℝ ℝ ℝ)
    (h0 : ∀ x, P.coroot' 0 x = x) : ({0} : Set ℝ) ∈ P.pChambers {0} := by
  have hW : ∀ y ∈ (P.pWall {0} : Set ℝ), y = 0 := fun y hy => by
    rw [← h0 y]
    exact (P.mem_pWall _ _).1 hy 0 (Set.mem_singleton 0)
  have hz : (0 : ℝ) ∈ P.pChamberComplement {0} :=
    ⟨zero_mem _, fun i hn e => hn fun y hy => by
      change P.coroot' i y = 0
      rw [hW y hy]
      exact e⟩
  exact ⟨0, hz, Set.Subset.antisymm (Set.singleton_subset_iff.2 (mem_connectedComponentIn hz))
    fun y hy => hW y (connectedComponentIn_subset _ _ hy).1⟩

/-- For every topology on `ℝ` that makes it a Hausdorff topological real vector space, and a
pairing with the coroots `±1`, the two half-lines `(0, ∞)` and `(-∞, 0)` are P-chambers for
`P = B`: the two Weyl chambers. Would fail if the components were taken in a topology other than
the one bound by the instances (the discrete one gives points).
Catalogue: rt-def-p-chamber. -/
theorem halfLines_mem_euclideanPChambers_empty_of_coroot :
    ∀ (t : TopologicalSpace ℝ) (ht₁ : @IsTopologicalAddGroup ℝ t _)
      (ht₂ : @ContinuousSMul ℝ ℝ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace t)
      (ht₃ : @T2Space ℝ t) (P : RootPairing (Fin 2) ℝ ℝ ℝ),
      (∀ x, P.coroot' 0 x = x) → (∀ x, P.coroot' 1 x = -x) →
        Set.Ioi (0 : ℝ) ∈ @RootPairing.euclideanPChambers _ _ _ _ _ _ _ P t ht₁ ht₂ ht₃ _ ∅ ∧
        Set.Iio (0 : ℝ) ∈ @RootPairing.euclideanPChambers _ _ _ _ _ _ _ P t ht₁ ht₂ ht₃ _ ∅ := by
  intro t ht₁ ht₂ ht₃ P h0 h1
  obtain rfl := unique_topology_of_t2 ht₁ ht₂ ht₃
  exact ⟨PAlcoveEuclideanChambersSanity.Ioi_mem_pChambers_empty P h0 h1,
    PAlcoveEuclideanChambersSanity.Iio_mem_pChambers_empty P h0 h1⟩

/-- For a pairing with the coroots `±1` and `L = {α}` (`W_P = 0`), the point `{0}` is a
P-chamber: the hyperplane `H_{α̌,0}` contains `W_P` and is kept.
Catalogue: rt-def-p-chamber. -/
theorem singleton_zero_mem_euclideanPChambers_zero_of_coroot :
    ∀ P : RootPairing (Fin 2) ℝ ℝ ℝ, (∀ x, P.coroot' 0 x = x) →
      ({0} : Set ℝ) ∈ P.euclideanPChambers {0} := by
  intro P h0
  exact PAlcoveEuclideanChambersSanity.singleton_zero_mem_pChambers_zero P h0

/-- For every topology on `ℝ` that makes it a Hausdorff topological real vector space, and a
pairing with the coroots `±1`, the Weyl chamber `(0, ∞)` is near the P-wall `W_P = 0` of
`L = {α}`: its closure `[0, ∞)` contains the P-chamber `{0}`. Would fail if chambers or closure
were taken in a topology other than the one bound by the instances (in the discrete one `(0, ∞)`
is no Weyl chamber).
Catalogue: rt-def-weyl-chamber-near-p-wall. -/
theorem Ioi_isNearPWallEuclidean_zero_of_coroot :
    ∀ (t : TopologicalSpace ℝ) (ht₁ : @IsTopologicalAddGroup ℝ t _)
      (ht₂ : @ContinuousSMul ℝ ℝ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace t)
      (ht₃ : @T2Space ℝ t) (P : RootPairing (Fin 2) ℝ ℝ ℝ),
      (∀ x, P.coroot' 0 x = x) → (∀ x, P.coroot' 1 x = -x) →
        @RootPairing.IsNearPWallEuclidean _ _ _ _ _ _ _ P t ht₁ ht₂ ht₃ _ {0} (Set.Ioi 0) := by
  intro t ht₁ ht₂ ht₃ P h0 h1
  obtain rfl := unique_topology_of_t2 ht₁ ht₂ ht₃
  refine ⟨PAlcoveEuclideanChambersSanity.Ioi_mem_pChambers_empty P h0 h1, {0},
    PAlcoveEuclideanChambersSanity.singleton_zero_mem_pChambers_zero P h0, ?_⟩
  rw [closure_Ioi]
  exact Set.singleton_subset_iff.2 Set.self_mem_Ici

/-- Near miss for `[ContinuousSMul ℝ M]` (the discrete separator): the discrete topology on `ℝ`
makes it a Hausdorff topological additive group, scalar multiplication is not continuous into
it, and there the auxiliary `pChambers ∅` has the point `{1}` as a member and not the half-line
`(0, ∞)`: the helper then has one-point members, which are not the printed P-chambers.
Catalogue: rt-def-p-chamber. -/
theorem discrete_near_miss_pChambers_of_coroot :
    ∀ P : RootPairing (Fin 2) ℝ ℝ ℝ, (∀ x, P.coroot' 0 x = x) → (∀ x, P.coroot' 1 x = -x) →
      @IsTopologicalAddGroup ℝ ⊥ _ ∧ @T2Space ℝ ⊥ ∧
        ¬ @ContinuousSMul ℝ ℝ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace ⊥ ∧
        ({1} : Set ℝ) ∈ @RootPairing.pChambers _ _ _ _ _ _ _ P ⊥ ∅ ∧
        Set.Ioi (0 : ℝ) ∉ @RootPairing.pChambers _ _ _ _ _ _ _ P ⊥ ∅ := by
  intro P h0 h1
  have hS := PAlcoveEuclideanChambersSanity.mem_pChamberComplement_empty_iff P h0 h1
  have hA : @IsTopologicalAddGroup ℝ ⊥ _ := by
    let _t : TopologicalSpace ℝ := ⊥
    have : DiscreteTopology ℝ := ⟨rfl⟩
    exact { continuous_add := continuous_of_discreteTopology
            continuous_neg := continuous_of_discreteTopology }
  have hT : @T2Space ℝ ⊥ := by
    let _t : TopologicalSpace ℝ := ⊥
    have : DiscreteTopology ℝ := ⟨rfl⟩
    infer_instance
  have hpt : ∀ x ∈ P.pChamberComplement ∅,
      @connectedComponentIn ℝ ⊥ (P.pChamberComplement ∅) x = {x} := by
    intro x hx
    let _t : TopologicalSpace ℝ := ⊥
    have : DiscreteTopology ℝ := ⟨rfl⟩
    exact isPreconnected_connectedComponentIn.subsingleton.eq_singleton_of_mem
      (mem_connectedComponentIn hx)
  have hone : (1 : ℝ) ∈ P.pChamberComplement ∅ := (hS 1).2 one_ne_zero
  refine ⟨hA, hT, fun hs => ?_, ⟨1, hone, (hpt _ hone).symm⟩, ?_⟩
  · have e := unique_topology_of_t2 hA hs hT
    have ho : @IsOpen ℝ ⊥ ({0} : Set ℝ) := by
      let _t : TopologicalSpace ℝ := ⊥
      have : DiscreteTopology ℝ := ⟨rfl⟩
      exact isOpen_discrete _
    rw [e] at ho
    exact not_isOpen_singleton (0 : ℝ) ho
  · rintro ⟨x, hx, e⟩
    rw [hpt x hx] at e
    have ha : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
    have hb : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
    rw [e, Set.mem_singleton_iff] at ha hb
    rw [← hb] at ha
    norm_num at ha

/-- Near miss for the auxiliary `IsNearPWall`: with the discrete topology on `ℝ` and a pairing
with the coroots `±1`, no set is near the P-wall `W_P = 0` of `L = {α}`: chambers are points off
`0` and closures add nothing. In the Euclidean topology `(0, ∞)` is near it.
Catalogue: rt-def-weyl-chamber-near-p-wall. -/
theorem discrete_not_isNearPWall_zero_of_coroot :
    ∀ P : RootPairing (Fin 2) ℝ ℝ ℝ, (∀ x, P.coroot' 0 x = x) → (∀ x, P.coroot' 1 x = -x) →
      ∀ C : Set ℝ, ¬ @RootPairing.IsNearPWall _ _ _ _ _ _ _ P ⊥ {0} C := by
  intro P h0 h1 C h
  let _t : TopologicalSpace ℝ := ⊥
  have : DiscreteTopology ℝ := ⟨rfl⟩
  have hS := PAlcoveEuclideanChambersSanity.mem_pChamberComplement_empty_iff P h0 h1
  obtain ⟨⟨x, -, rfl⟩, D, ⟨y, hy, rfl⟩, hD⟩ := h
  have hyC := hD (mem_connectedComponentIn hy)
  rw [closure_discrete] at hyC
  have hy0 : y = 0 := by
    rw [← h0 y]
    exact (P.mem_pWall _ _).1 hy.1 0 (Set.mem_singleton 0)
  rw [hy0] at hyC
  exact (hS 0).1 (connectedComponentIn_subset _ _ hyC) rfl

end PAlcoveEuclideanChambersSanity
