/-
Tests for cellular subsets.
-/
import Canon.Published3.Topology.CellularSubset
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for cellular subsets

* Points and closed balls of space are cellular.
* A subset is squeezed by cells: every neighbourhood of a cellular subset contains a cell whose
  interior contains the subset.
* A cellular subset is compact, not empty and connected, so that a pair of points is not cellular.
-/

namespace Published3.CellularSubsetSanity

open Metric Set

variable {M : Type*} [TopologicalSpace M] {n : ℕ}

/-- The closed ball of centre `p` and radius `r ≥ 0` is cellular in space. -/
theorem isCellularSubset_closedBall (p : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    IsCellularSubset n (closedBall p r) := by
  set ρ : ℕ → ℝ := fun i => r + 1 / ((i : ℝ) + 1) with hρ
  have hpos : ∀ i, 0 < ρ i := fun i => by positivity
  have hanti : ∀ i, ρ (i + 1) < ρ i := fun i => by
    simp only [hρ]
    gcongr
    linarith
  have hball : ∀ i, (p + ρ i • ·) '' ball 0 1 = ball p (ρ i) := fun i => by
    rw [← affinity_unitBall (hpos i) p, ← image_smul, ← image_vadd, image_image]
    rfl
  have hclosed : ∀ i, (p + ρ i • ·) '' closedBall 0 1 = closedBall p (ρ i) := fun i => by
    rw [← affinity_unitClosedBall (hpos i).le p, ← image_smul, ← image_vadd, image_image]
    rfl
  refine ⟨fun i x => p + ρ i • x, fun i => ⟨by fun_prop, ?_, ?_⟩, fun i => ?_, ?_⟩
  · intro x _ y _ h
    exact smul_right_injective _ (hpos i).ne' (add_left_cancel h)
  · rw [hball]
    exact isOpen_ball
  · rw [hball, hclosed]
    exact closedBall_subset_ball (hanti i)
  · simp only [hclosed]
    have hle : ∀ i, r ≤ ρ i := fun i =>
      le_add_of_nonneg_right (b := 1 / ((i : ℝ) + 1)) (by positivity)
    refine subset_antisymm (fun x hx => ?_) (subset_iInter fun i =>
      closedBall_subset_closedBall (hle i))
    refine mem_closedBall.2 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
    exact (mem_closedBall.1 (mem_iInter.1 hx i)).trans (by simp only [hρ]; linarith)

/-- **Cells squeeze a cellular subset**: every neighbourhood of it contains a closed cell whose
interior contains it. -/
theorem exists_cell [T2Space M] {X U : Set M} (hX : IsCellularSubset n X) (hU : IsOpen U)
    (hXU : X ⊆ U) :
    ∃ e : EuclideanSpace ℝ (Fin n) → M, ContinuousOn e (closedBall 0 1) ∧
      InjOn e (closedBall 0 1) ∧ IsOpen (e '' ball 0 1) ∧ X ⊆ e '' ball 0 1 ∧
      e '' closedBall 0 1 ⊆ U := by
  obtain ⟨e, he, hs, rfl⟩ := hX
  have hanti : Antitone fun i => e i '' closedBall 0 1 :=
    antitone_nat_of_succ_le fun i => (hs i).trans (image_mono ball_subset_closedBall)
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact (V := fun i => e i '' closedBall 0 1)
    hanti.directed_ge (fun i => (isCompact_closedBall _ _).image_of_continuousOn (he i).1)
    (U := U) fun x hx => hU.mem_nhds (hXU hx)
  exact ⟨e i, (he i).1, (he i).2.1, (he i).2.2, (iInter_subset _ (i + 1)).trans (hs i), hi⟩

/-- A cellular subset is compact, connected and not empty. -/
theorem isCompact_isConnected [T2Space M] {X : Set M} (hX : IsCellularSubset n X) :
    IsCompact X ∧ IsConnected X := by
  have hc : IsCompact X := by
    obtain ⟨e, he, -, rfl⟩ := hX
    have h i := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).image_of_continuousOn (he i).1
    exact (h 0).of_isClosed_subset (isClosed_iInter fun i => (h i).isClosed) (iInter_subset _ 0)
  refine ⟨hc, ?_, ?_⟩
  · by_contra h
    obtain ⟨e, -, -, -, -, h1⟩ := exists_cell hX isOpen_empty (not_nonempty_iff_eq_empty.1 h).le
    exact h1 (mem_image_of_mem e (mem_closedBall_self zero_le_one))
  · refine (isPreconnected_iff_subset_of_fully_disjoint_closed hc.isClosed).2
      fun u v hu hv huv hd => ?_
    obtain ⟨U, V, hU, hV, hUX, hVX, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
      (hc.inter_right hu) (hc.inter_right hv) (hd.mono inter_subset_right inter_subset_right)
    have hXUV : X ⊆ U ∪ V := fun x hx =>
      (huv hx).imp (fun h => hUX ⟨hx, h⟩) fun h => hVX ⟨hx, h⟩
    obtain ⟨e, h1, -, -, h2, h3⟩ := exists_cell hX (hU.union hV) hXUV
    have hpre : IsPreconnected (e '' closedBall 0 1) :=
      (convex_closedBall _ _).isPreconnected.image e h1
    have h2' := h2.trans (image_mono ball_subset_closedBall)
    rcases hpre.subset_or_subset hU hV hUV h3 with h | h
    · exact Or.inl fun x hx => (huv hx).resolve_right fun hv =>
        disjoint_left.1 hUV (h (h2' hx)) (hVX ⟨hx, hv⟩)
    · exact Or.inr fun x hx => (huv hx).resolve_left fun hu =>
        disjoint_left.1 hUV (hUX ⟨hx, hu⟩) (h (h2' hx))

/-- A pair of different points is not cellular. -/
theorem not_isCellularSubset_pair [T2Space M] {p q : M} (h : p ≠ q) :
    ¬ IsCellularSubset n {p, q} := fun hX => by
  obtain ⟨x, -, hp, hq⟩ := isPreconnected_closed_iff.1 (isCompact_isConnected hX).2.isPreconnected
    {p} {q} isClosed_singleton isClosed_singleton (insert_eq p {q}).le ⟨p, by simp⟩ ⟨q, by simp⟩
  exact h (hp.symm.trans hq)

end Published3.CellularSubsetSanity
