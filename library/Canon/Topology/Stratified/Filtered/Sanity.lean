/-
Tests of stratified spaces given by a filtration.
-/
import Canon.Lemmas.Topology.StratifiedExamples
import Canon.Lemmas.Topology.StratifiedModels
import Canon.Topology.Stratified.Filtered
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Tests of filtered stratified spaces

A manifold is stratified by its dimension, a discrete space by `0`, and the line is stratified
at the origin, with link two points.  The line is not stratified by the dimension `0`, nor by a
filtration whose origin is above the rest.  A point in the top dimension has a neighbourhood
inside its stratum, and the cone over two points takes the cone point to the lower stratum.
Stratified spaces are locally compact, so an open half-plane with a point of its edge added is no
stratified space, though its strata are manifolds and the filtration is closed.
-/

namespace Topology

open TopologicalSpace NNReal

universe u

/-- A point of the top dimension has, in each of its neighbourhoods, a neighbourhood inside its
stratum. -/
theorem eq_of_isStratifiedBasicNbhd {X : Type u} [TopologicalSpace X] {s : X → ℕ}
    {m : ℕ} {U : Opens X} {x : X} (hU : IsStratifiedBasicNbhd m s U x) (hm : m ≤ s x + 1)
    (y : U) : s y = s x := by
  obtain ⟨_, L, _, _, sL, e, hL, hs, -⟩ := hU
  rw [IsFilteredStratification] at hL
  have hLempty : IsEmpty L := ⟨fun l => by have := hL.2.2.1 l; omega⟩
  rw [hs y]
  rcases OpenCone.eq_apex_or_eq_mk (e y).2 with h | ⟨t, l, -, -⟩
  · rw [h]
    rfl
  · exact isEmptyElim l

/-- A basic neighbourhood of a point meets no stratum below that of the point. -/
theorem le_of_isStratifiedBasicNbhd {X : Type u} [TopologicalSpace X] {s : X → ℕ} {m : ℕ}
    {U : Opens X} {x : X} (hU : IsStratifiedBasicNbhd m s U x) (y : U) : s x ≤ s y := by
  obtain ⟨_, L, _, _, sL, e, -, hs, -⟩ := hU
  rw [hs y]
  rcases OpenCone.eq_apex_or_eq_mk (e y).2 with h | ⟨t, l, ht, h⟩
  · rw [h]
    exact le_rfl
  · rw [h, show coneLevel (s x) sL (OpenCone.mk t l) = s x + 1 + sL l from if_neg ht.ne']
    omega

/-- The cone point goes to the origin, and the other points of the cone elsewhere. -/
theorem originStrata_coneBoolHomeomorph (c : OpenCone Bool) :
    originStrata (coneBoolHomeomorph c) = coneLevel 0 (fun _ : Bool => 0) c := by
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, b, ht, rfl⟩
  · exact if_pos rfl
  · have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    have h : coneLevel 0 (fun _ : Bool => 0) (OpenCone.mk t b) = 1 := if_neg ht.ne'
    rw [h]
    cases b
    · exact if_neg (show (-(t : ℝ)) ≠ 0 from neg_ne_zero.2 ht')
    · exact if_neg ht'

/-- The line stratified at the origin is a stratified space, with link two points at the
origin. -/
theorem isFilteredStratification_origin : IsFilteredStratification 2 ℝ originStrata := by
  rw [IsFilteredStratification]
  refine ⟨inferInstance, inferInstance, fun x => ?_, fun p => ?_, fun p => ?_, fun x V hV => ?_⟩
  · unfold originStrata
    split_ifs <;> omega
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · have : {x : ℝ | originStrata x ≤ 0} = {0} := by
        ext x
        simp [originStrata]
      rw [this]
      exact isClosed_singleton
    · have : {x : ℝ | originStrata x ≤ p} = Set.univ := by
        ext x
        simp only [originStrata, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        split_ifs <;> omega
      rw [this]
      exact isClosed_univ
  · rcases p with _ | _ | p
    · have : Subsingleton {x : ℝ // originStrata x = 0} :=
        ⟨fun x y => Subtype.ext <| by
          have hx := x.2; have hy := y.2
          simp only [originStrata] at hx hy
          split_ifs at hx hy with h h'
          simp_all⟩
      exact ⟨ChartedSpace.ofDiscreteTopology⟩
    · have h1 : {x : ℝ | originStrata x = 1} = {0}ᶜ := by
        ext x
        simp [originStrata]
      let ι : {x : ℝ // originStrata x = 1} → EuclideanSpace ℝ (Fin 1) :=
        fun x => lineToEuclidean x.1
      have hι : IsOpenEmbedding ι :=
        lineToEuclidean.isOpenEmbedding.comp
          (IsOpen.isOpenEmbedding_subtypeVal (s := {x : ℝ | originStrata x = 1})
            (h1 ▸ isOpen_compl_singleton))
      rcases isEmpty_or_nonempty {x : ℝ // originStrata x = 1} with h | h
      · exact ⟨ChartedSpace.empty _ _⟩
      · exact ⟨hι.singletonChartedSpace⟩
    · have : IsEmpty {x : ℝ // originStrata x = p + 2} := ⟨fun x => by
        have hx := x.2
        unfold originStrata at hx
        split_ifs at hx
        omega⟩
      exact ⟨ChartedSpace.empty _ _⟩
  · obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
    by_cases hx : x = 0
    · subst hx
      refine ⟨⟨Metric.ball 0 r, Metric.isOpen_ball⟩, hrV, Metric.mem_ball_self hr, Bool,
        inferInstance, inferInstance, fun _ => 0, ?_⟩
      have h0 : originStrata 0 = 0 := if_pos rfl
      rw [h0]
      refine ⟨((ballHomeomorph 0 hr).trans coneBoolHomeomorph.symm).trans
          (Homeomorph.uniqueProd (EuclideanSpace ℝ (Fin 0)) (OpenCone Bool)).symm,
        ⟨two_pos, isFilteredStratification_discrete⟩, fun y => ?_, ?_⟩
      · have hc := originStrata_coneBoolHomeomorph (coneBoolHomeomorph.symm (ballHomeomorph 0 hr y))
        rw [Homeomorph.apply_symm_apply] at hc
        refine Eq.trans ?_ hc
        have hinj : (y : ℝ) = 0 ↔ ballHomeomorph 0 hr y = 0 := by
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rw [show y = ⟨0, Metric.mem_ball_self hr⟩ from Subtype.ext h, ballHomeomorph_center]
          · exact congrArg Subtype.val
              ((ballHomeomorph 0 hr).injective (h.trans (ballHomeomorph_center 0 hr).symm))
        simp only [originStrata, hinj]
      · refine Prod.ext (Subsingleton.elim _ _) ?_
        show coneBoolHomeomorph.symm (ballHomeomorph 0 hr ⟨0, Metric.mem_ball_self hr⟩) =
          OpenCone.apex
        rw [ballHomeomorph_center]
        exact coneBoolHomeomorph.symm_apply_apply OpenCone.apex
    · have hr' : 0 < min r |x| := lt_min hr (abs_pos.2 hx)
      refine ⟨⟨Metric.ball x (min r |x|), Metric.isOpen_ball⟩,
        (Metric.ball_subset_ball (min_le_left _ _)).trans hrV,
        isBasicNbhd_interval hr' ⟨one_lt_two, isFilteredStratification_isEmpty _ _⟩
          (if_neg hx) fun y hy => if_neg fun h => ?_⟩
      have h2 := (Metric.mem_ball.1 hy).trans_le (min_le_right r |x|)
      simp [h, Real.dist_eq] at h2

/-- The line is not stratified by the dimension `0`. -/
theorem not_isFilteredStratification_line_zero :
    ¬ IsFilteredStratification 1 ℝ fun _ => 0 := by
  intro h
  rw [IsFilteredStratification] at h
  obtain ⟨c⟩ := h.2.2.2.2.1 0
  have := c
  have : DiscreteTopology {x : ℝ // 0 = 0} :=
    ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) _
  let e : ℝ → {x : ℝ // (0 : ℕ) = 0} := fun x => ⟨x, rfl⟩
  have he : Continuous e := continuous_id.subtype_mk _
  have hc : IsLocallyConstant e := (IsLocallyConstant.iff_continuous e).2 he
  exact zero_ne_one (congrArg Subtype.val (hc.apply_eq_of_preconnectedSpace (0 : ℝ) 1))

/-- A filtration with the origin above the rest of the line is no stratification: the lower
part is not closed. -/
theorem not_isFilteredStratification_origin_above (m : ℕ) :
    ¬ IsFilteredStratification m ℝ fun x => 1 - originStrata x := by
  intro h
  rw [IsFilteredStratification] at h
  have h0 := h.2.2.2.1 0
  have hset : {x : ℝ | 1 - originStrata x ≤ 0} = {0}ᶜ := by
    ext x
    simp only [originStrata, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    split_ifs with h <;> simp [h]
  rw [hset, isClosed_compl_iff] at h0
  exact not_isOpen_singleton (0 : ℝ) h0

/-- A stratified space is locally compact. -/
theorem weaklyLocallyCompactSpace_of_isFilteredStratification {X : Type u} [TopologicalSpace X]
    {m : ℕ} {s : X → ℕ} (h : IsFilteredStratification m X s) : WeaklyLocallyCompactSpace X := by
  rw [IsFilteredStratification] at h
  refine ⟨fun x => ?_⟩
  obtain ⟨U, -, hx, L, _, _, sL, e, ⟨_, hL⟩, -, -⟩ := h.2.2.2.2.2 x Set.univ Filter.univ_mem
  have : WeaklyLocallyCompactSpace U := e.isClosedEmbedding.weaklyLocallyCompactSpace
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : U)
  exact ⟨Subtype.val '' K, hK.image continuous_subtype_val,
    U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hKx⟩

/-- The open upper half-plane with the origin added is no stratified space, whatever the
strata: the origin has no compact neighbourhood. -/
theorem not_isFilteredStratification_halfPlaneWithOrigin (m : ℕ)
    (s : halfPlaneWithOrigin → ℕ) :
    ¬ IsFilteredStratification m halfPlaneWithOrigin s := by
  intro h
  have := weaklyLocallyCompactSpace_of_isFilteredStratification h
  obtain ⟨K, hK, hK0⟩ := exists_compact_mem_nhds (⟨0, Or.inl rfl⟩ : halfPlaneWithOrigin)
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1 hK0
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => WithLp.toLp 2 ![r / 2, t]
  have hf : Continuous f := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have hnorm : ‖f 0‖ < r := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [f, abs_of_pos hr, Real.sqrt_sq (half_pos hr).le]
    linarith
  have hmem : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f t ∈ Subtype.val '' K := by
    have hlt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖f t‖ < r :=
      nhdsWithin_le_nhds ((hf.norm.tendsto 0).eventually_lt_const hnorm)
    filter_upwards [hlt, self_mem_nhdsWithin] with t ht ht0
    refine ⟨⟨f t, Or.inr (by simpa [f] using ht0)⟩, hrK ?_, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
    exact ht
  obtain ⟨⟨v, hv⟩, -, hv'⟩ := (hK.image continuous_subtype_val).isClosed.mem_of_tendsto
    ((hf.tendsto 0).mono_left nhdsWithin_le_nhds) hmem
  rcases hv with h0 | h1
  · have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) (hv'.symm.trans h0)
    simp [f] at this
    linarith
  · have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hv'
    simp [f] at this
    linarith

end Topology
