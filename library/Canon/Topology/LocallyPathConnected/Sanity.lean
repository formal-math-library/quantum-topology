/-
Tests for locally path-connected spaces.
-/
import Canon.Topology.LocallyPathConnected
import Canon.Lemmas.Topology.RationalFan
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Instances.RatLemmas

/-!
# Tests for `Topology.IsLocallyPathConnected`

* The definition agrees with Mathlib's class `LocallyPathConnectedSpace`
  (`isLocallyPathConnected_iff_locallyPathConnectedSpace`), and it may be read with open
  neighbourhoods `U` only (`isLocallyPathConnected_iff_forall_isOpen`).
* Examples: the real line, every real normed space, every discrete space.
* Non-examples: the rational numbers, whose path-connected subsets are points; the rational fan,
  the cone over the rational points of a line, which is path-connected, so that each of its points
  has an open path-connected neighbourhood, but has no small ones near the foot of a rib.
* Properties: the path components of a locally path-connected space are open; a connected locally
  path-connected space is path-connected; open subspaces and products of two locally
  path-connected spaces are locally path-connected.
-/

namespace Topology

open Set

/-- The definition agrees with Mathlib's class `LocallyPathConnectedSpace`. -/
theorem isLocallyPathConnected_iff_locallyPathConnectedSpace {Y : Type*} [TopologicalSpace Y] :
    IsLocallyPathConnected Y ↔ LocallyPathConnectedSpace Y := by
  constructor
  · intro h
    refine ⟨fun y => ⟨fun U => ⟨fun hU => ?_, fun ⟨V, hV, hVU⟩ => Filter.mem_of_superset hV.1 hVU⟩⟩⟩
    obtain ⟨V, hVo, hyV, hVU, hVp⟩ := h y U hU
    exact ⟨V, ⟨hVo.mem_nhds hyV, hVp⟩, hVU⟩
  · intro h y U hU
    obtain ⟨W, hWU, hWo, hyW⟩ := mem_nhds_iff.mp hU
    exact ⟨pathComponentIn W y, hWo.pathComponentIn y, mem_pathComponentIn_self hyW,
      pathComponentIn_subset.trans hWU, isPathConnected_pathComponentIn hyW⟩

/-- Property. It is enough to test open sets `U`: a space is locally path-connected if and only
if every open set `U` and every point `y` of `U` admit an open path-connected `V` with
`y ∈ V ⊆ U`. -/
theorem isLocallyPathConnected_iff_forall_isOpen {Y : Type*} [TopologicalSpace Y] :
    IsLocallyPathConnected Y ↔
      ∀ U : Set Y, IsOpen U → ∀ y ∈ U, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ IsPathConnected V := by
  constructor
  · intro h U hU y hy
    exact h y U (hU.mem_nhds hy)
  · intro h y U hU
    obtain ⟨W, hWU, hWo, hyW⟩ := mem_nhds_iff.mp hU
    obtain ⟨V, hVo, hyV, hVW, hVp⟩ := h W hWo y hyW
    exact ⟨V, hVo, hyV, hVW.trans hWU, hVp⟩

/-- Example. Every real normed space is locally path-connected: the open balls are convex. -/
theorem isLocallyPathConnected_of_normedSpace (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : IsLocallyPathConnected E := by
  intro y U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨Metric.ball y ε, Metric.isOpen_ball, Metric.mem_ball_self hε, hball,
    (convex_ball y ε).isPathConnected ⟨y, Metric.mem_ball_self hε⟩⟩

/-- Example. The real line is locally path-connected. -/
theorem isLocallyPathConnected_real : IsLocallyPathConnected ℝ :=
  isLocallyPathConnected_of_normedSpace ℝ

/-- Example. Every discrete space is locally path-connected: the points are open. -/
theorem isLocallyPathConnected_of_discreteTopology (Y : Type*) [TopologicalSpace Y]
    [DiscreteTopology Y] : IsLocallyPathConnected Y := fun y _ hU =>
  ⟨{y}, isOpen_discrete _, rfl, singleton_subset_iff.mpr (mem_of_mem_nhds hU),
    isPathConnected_singleton y⟩

/-- Non-example. The rational numbers are not locally path-connected: every open set around `0`
contains a second point, and no path of rational numbers joins two distinct points. -/
theorem not_isLocallyPathConnected_rat : ¬ IsLocallyPathConnected ℚ := by
  intro h
  obtain ⟨V, hVo, h0V, -, hVp⟩ := h 0 univ Filter.univ_mem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo 0 h0V
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  have hqV : q ∈ V := by
    apply hball
    rw [Metric.mem_ball, Rat.dist_eq]
    simpa [abs_of_pos hq0] using hqε
  obtain ⟨γ, -⟩ := hVp.joinedIn 0 h0V q hqV
  have hsub : (range γ).Subsingleton := (isPreconnected_range γ.continuous).subsingleton
  have := hsub (mem_range_self 0) (mem_range_self 1)
  simp only [Path.source, Path.target] at this
  exact hq0'.ne this

/-- Non-example. The rational fan, the union of the segments that join the apex `(0, 1)` of the
plane to the rational points `(q, 0)` of the horizontal axis, is not locally path-connected,
although it is path-connected: below the height `1 / 2`, no path leads from the foot `(0, 0)`
of the middle rib to a point of another rib. -/
theorem not_isLocallyPathConnected_rationalFan :
    ¬ IsLocallyPathConnected {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ q : ℚ, p.1 = q * (1 - p.2)} := by
  intro h
  let x₀ : {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ q : ℚ, p.1 = q * (1 - p.2)} :=
    ⟨(0, 0), le_rfl, zero_le_one, 0, by simp⟩
  have hUo : IsOpen {p : {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ q : ℚ, p.1 = q * (1 - p.2)} |
      (p : ℝ × ℝ).2 < 1} :=
    isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
  obtain ⟨V, hVo, hxV, hVU, hVp⟩ := h x₀ _ (hUo.mem_nhds (show ((0 : ℝ), (0 : ℝ)).2 < 1 by simp))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo x₀ hxV
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  let z : {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ q : ℚ, p.1 = q * (1 - p.2)} :=
    ⟨((q : ℝ), 0), le_rfl, zero_le_one, q, by simp⟩
  have hzV : z ∈ V := by
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
    simp only [z, x₀, dist_self, Real.dist_eq, sub_zero, abs_of_pos hq0]
    simpa using ⟨hqε, hε⟩
  have := slope_eq_of_joinedIn_rationalFan (fun p hp => hVU hp) (hVp.joinedIn x₀ hxV z hzV)
  simp only [x₀, z, sub_zero, div_one] at this
  exact hq0.ne this

/-- The rational fan is path-connected, so each of its points has an open path-connected
neighbourhood, the whole fan; only the small neighbourhoods are missing. -/
theorem pathConnectedSpace_rationalFan :
    PathConnectedSpace {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ q : ℚ, p.1 = q * (1 - p.2)} :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_rationalFan

/-- Property. In a locally path-connected space the path components are open. -/
theorem IsLocallyPathConnected.isOpen_pathComponent {Y : Type*} [TopologicalSpace Y]
    (h : IsLocallyPathConnected Y) (y : Y) : IsOpen (pathComponent y) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨V, hVo, hzV, -, hVp⟩ := h z univ Filter.univ_mem
  refine Filter.mem_of_superset (hVo.mem_nhds hzV) fun w hw => ?_
  exact hz.trans ((hVp.joinedIn z hzV w hw).joined)

/-- Property. A connected, locally path-connected space is path-connected. -/
theorem IsLocallyPathConnected.pathConnectedSpace {Y : Type*} [TopologicalSpace Y]
    [ConnectedSpace Y] (h : IsLocallyPathConnected Y) : PathConnectedSpace Y := by
  have := isLocallyPathConnected_iff_locallyPathConnectedSpace.mp h
  exact PathConnectedSpace.of_locallyPathConnectedSpace

/-- Property. An open subspace of a locally path-connected space is locally path-connected. -/
theorem IsLocallyPathConnected.of_isOpen {Y : Type*} [TopologicalSpace Y]
    (h : IsLocallyPathConnected Y) {W : Set Y} (hW : IsOpen W) : IsLocallyPathConnected W := by
  have := isLocallyPathConnected_iff_locallyPathConnectedSpace.mp h
  exact isLocallyPathConnected_iff_locallyPathConnectedSpace.mpr hW.locallyPathConnectedSpace

/-- Property. The product of two locally path-connected spaces is locally path-connected. -/
theorem IsLocallyPathConnected.prod {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (hY : IsLocallyPathConnected Y) (hZ : IsLocallyPathConnected Z) :
    IsLocallyPathConnected (Y × Z) := by
  intro p U hU
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨V, hVo, hV, hVA, hVp⟩ := hY p.1 A hA
  obtain ⟨W, hWo, hW, hWB, hWp⟩ := hZ p.2 B hB
  exact ⟨V ×ˢ W, hVo.prod hWo, ⟨hV, hW⟩, (prod_mono hVA hWB).trans hAB, hVp.prod hWp⟩

end Topology
