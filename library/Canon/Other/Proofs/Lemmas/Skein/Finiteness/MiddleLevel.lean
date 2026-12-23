import Canon.Other.Proofs.Lemmas.Skein.Finiteness.GraphModels
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.SlabLevels
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Test functions on the middle parts of the slabs

For each edge of a graph model there is a smooth function on the manifold that is the first
coordinate on the middle quarter of its slab and is supported near the middle, so that on the open
thickening it vanishes outside the middle part `|p 0| < 1/2` of this slab.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The coordinate, cut off beyond `7/16`. -/
def middleCut (x : ℝ) : ℝ := x * evenCutoff (1 / 4) (7 / 16) x

/-- The first coordinate, cut off outside the box of half sides `7/16`, `1 + δ` and `1 + δ`. -/
def middleCutCoord (δ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  middleCut (p 0) * (evenCutoff 1 (1 + δ) (p 1) * evenCutoff 1 (1 + δ) (p 2))

/-- The cut off coordinate is smooth. -/
lemma contDiff_middleCutCoord (δ : ℝ) : ContDiff ℝ ∞ (middleCutCoord δ) := by
  have h : ∀ k, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    contDiff_piLp_apply (p := 2) (i := k)
  exact ((h 0).mul ((contDiff_evenCutoff _ _).comp (h 0))).mul
    (((contDiff_evenCutoff _ _).comp (h 1)).mul ((contDiff_evenCutoff _ _).comp (h 2)))

/-- Where the cut off coordinate is not zero, the point is in its box. -/
lemma abs_lt_of_middleCutCoord_ne_zero {δ : ℝ} (hδ : 0 < δ) {p : EuclideanSpace ℝ (Fin 3)}
    (h : middleCutCoord δ p ≠ 0) : |p 0| < 7 / 16 ∧ |p 1| < 1 + δ ∧ |p 2| < 1 + δ := by
  simp only [middleCutCoord, middleCut, ne_eq, mul_eq_zero, not_or] at h
  exact ⟨not_le.1 fun hle => h.1.2 (evenCutoff_of_le_abs (by norm_num) (by norm_num) hle),
    not_le.1 fun hle => h.2.1 (evenCutoff_of_le_abs zero_le_one (by linarith) hle),
    not_le.1 fun hle => h.2.2 (evenCutoff_of_le_abs zero_le_one (by linarith) hle)⟩

namespace GraphModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o) (e : Γ.Edge)

/-- Near the closed middle part of a slab the open thickening is the open slab alone. -/
lemma exists_middle_margin : ∃ δ > 0, ∀ p : EuclideanSpace ℝ (Fin 3), |p 0| < 7 / 16 →
    |p 1| < 1 + δ → |p 2| < 1 + δ → Γ.tube e p ∈ Γ.region → p ∈ openSlab := by
  classical
  set Bad : Set M := (⋃ v, Γ.ball v '' closedBall 0 3) ∪
    ⋃ e', ⋃ (_ : e' ≠ e), Γ.tube e' '' closedSlab
  have hslab : IsCompact closedSlab := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3).of_isClosed_subset ?_
      fun p hp => ?_
    · simp only [closedSlab, ofPred_and]
      exact (isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_le (by fun_prop) continuous_const))
    · obtain ⟨h0, h1, h2⟩ := hp
      rw [mem_closedBall_zero_iff]
      refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2)]
  have hBad : IsClosed Bad :=
    (isClosed_iUnion_of_finite fun v =>
      ((isCompact_closedBall _ _).image (Γ.isPositiveEmbedding_ball v).1.continuous).isClosed).union
    (isClosed_iUnion_of_finite fun e' => isClosed_iUnion_of_finite fun _ =>
      (hslab.image (Γ.isPositiveEmbedding_tube e').1.continuous).isClosed)
  set K : Set (EuclideanSpace ℝ (Fin 3)) := {p | |p 0| ≤ 7 / 16} ∩ closedSlab
  have hK : IsCompact K :=
    hslab.inter_left (isClosed_le (by fun_prop) continuous_const)
  have hKU : K ⊆ Γ.tube e ⁻¹' Badᶜ := by
    rintro p ⟨hp0, hp⟩ (h | h)
    · obtain ⟨v, q, hq, hqp⟩ := mem_iUnion.1 h
      obtain ⟨s, hs, -, -⟩ := Γ.eq_portMap_of_ball_eq_tube v e q hq p hp hqp
      have : endSign s * p 0 ≤ |p 0| := by
        cases s <;> simp [endSign, le_abs_self, neg_le_abs]
      linarith [show |p 0| ≤ 7 / 16 from hp0]
    · obtain ⟨e', he'⟩ := mem_iUnion.1 h
      obtain ⟨hne, h'⟩ := mem_iUnion.1 he'
      exact (Γ.disjoint_tube e' e hne).ne_of_mem h' (mem_image_of_mem _ hp) rfl
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open
    (hBad.isOpen_compl.preimage (Γ.isPositiveEmbedding_tube e).1.continuous) hKU
  refine ⟨δ / 2, half_pos hδ, fun p h0 h1 h2 hreg => ?_⟩
  have hout : Γ.tube e p ∉ Bad := by
    have hclamp : ∀ x : ℝ, |x| < 1 + δ / 2 →
        |max (-1) (min 1 x)| ≤ 1 ∧ |x - max (-1) (min 1 x)| ≤ δ / 2 := fun x hx => by
      rw [abs_lt] at hx
      rw [abs_le, abs_le]
      grind
    obtain ⟨a1, b1⟩ := hclamp _ h1
    obtain ⟨a2, b2⟩ := hclamp _ h2
    set q : EuclideanSpace ℝ (Fin 3) := !₂[p 0, max (-1) (min 1 (p 1)), max (-1) (min 1 (p 2))]
    have hq : q ∈ K := ⟨show |q 0| ≤ 7 / 16 by simpa [q] using h0.le,
      show |q 0| ≤ 2 by simp [q]; linarith, show |q 1| ≤ 1 by simpa [q] using a1,
      show |q 2| ≤ 1 by simpa [q] using a2⟩
    refine hδK (mem_cthickening_of_dist_le p q δ K hq ?_)
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_left hδ.le, Fin.sum_univ_three]
    simp [q, Real.dist_eq, sq_abs]
    nlinarith [abs_nonneg (p 1 - max (-1) (min 1 (p 1))),
      abs_nonneg (p 2 - max (-1) (min 1 (p 2))), sq_abs (p 1 - max (-1) (min 1 (p 1))),
      sq_abs (p 2 - max (-1) (min 1 (p 2)))]
  rcases hreg with h | h
  · obtain ⟨v, hv⟩ := mem_iUnion.1 h
    exact absurd (Or.inl (mem_iUnion.2 ⟨v, image_mono ball_subset_closedBall hv⟩)) hout
  · obtain ⟨e', q, hq, hqp⟩ := mem_iUnion.1 h
    by_cases he : e' = e
    · subst he
      rwa [← (Γ.isPositiveEmbedding_tube e').1.injective hqp]
    · refine absurd (Or.inr (mem_iUnion.2 ⟨e', mem_iUnion.2 ⟨he, ?_⟩⟩)) hout
      exact ⟨q, ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩, hqp⟩

/-- The margin around the middle part of a slab. -/
def middleMargin : ℝ := (Γ.exists_middle_margin e).choose

/-- The margin is positive. -/
lemma middleMargin_pos : 0 < Γ.middleMargin e := (Γ.exists_middle_margin e).choose_spec.1

/-- The test function of an edge: the first coordinate, cut off near the middle of its slab. -/
def middleLevel : M → ℝ := extend (Γ.tube e) (middleCutCoord (Γ.middleMargin e)) 0

/-- On the middle quarter of a slab the test function is the first coordinate. -/
lemma middleLevel_tube {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ closedSlab) (h0 : |p 0| ≤ 1 / 4) :
    Γ.middleLevel e (Γ.tube e p) = p 0 := by
  have hδ := Γ.middleMargin_pos e
  rw [middleLevel, (Γ.isPositiveEmbedding_tube e).1.injective.extend_apply]
  simp only [middleCutCoord, middleCut,
    evenCutoff_of_abs_le
        (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 7 / 16 by norm_num) h0,
    evenCutoff_of_abs_le zero_le_one (lt_add_of_pos_right 1 hδ) hp.2.1,
    evenCutoff_of_abs_le zero_le_one (lt_add_of_pos_right 1 hδ) hp.2.2, mul_one]

/-- Where the test function does not vanish on the open thickening, the point is in the middle
part of the open slab. -/
lemma exists_of_middleLevel_ne_zero {x : M} (hx : x ∈ Γ.region) (h : Γ.middleLevel e x ≠ 0) :
    ∃ p ∈ closedSlab, |p 0| < 1 / 2 ∧ Γ.tube e p = x := by
  by_cases hr : x ∈ range (Γ.tube e)
  · obtain ⟨p, rfl⟩ := hr
    rw [middleLevel, (Γ.isPositiveEmbedding_tube e).1.injective.extend_apply] at h
    obtain ⟨h0, h1, h2⟩ := abs_lt_of_middleCutCoord_ne_zero (Γ.middleMargin_pos e) h
    have hp := (Γ.exists_middle_margin e).choose_spec.2 p h0 h1 h2 hx
    exact ⟨p, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, by linarith, rfl⟩
  · exact absurd (extend_apply' _ _ _ hr) h

/-- The test functions are smooth. -/
theorem contMDiff_middleLevel : ContMDiff I 𝓘(ℝ) ∞ (Γ.middleLevel e) := by
  have hem := Γ.isPositiveEmbedding_tube e
  intro x
  by_cases h : x ∈ range (Γ.tube e)
  · obtain ⟨q, rfl⟩ := h
    refine ((contDiff_middleCutCoord (Γ.middleMargin e)).contMDiff.contMDiffAt.comp _
      (contMDiffAt_invFun hem.2.1 hem.1 (hem.bijective_mfderiv q))).congr_of_eventuallyEq ?_
    filter_upwards [hem.1.isOpen_range.mem_nhds ⟨q, rfl⟩] with y hy
    obtain ⟨r, rfl⟩ := hy
    rw [middleLevel, hem.1.injective.extend_apply, comp_apply,
      leftInverse_invFun hem.1.injective r]
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hcpt := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (4 + 2 * Γ.middleMargin e)
    filter_upwards [(hcpt.image hem.1.continuous).isClosed.isOpen_compl.mem_nhds
      fun h' => h (image_subset_range _ _ h')] with y hy
    by_cases hr : y ∈ range (Γ.tube e)
    · obtain ⟨r, rfl⟩ := hr
      rw [middleLevel, hem.1.injective.extend_apply]
      by_contra hne
      obtain ⟨h0, h1, h2⟩ := abs_lt_of_middleCutCoord_ne_zero (Γ.middleMargin_pos e) hne
      refine hy ⟨r, mem_closedBall_zero_iff.2 ((sq_le_sq₀ (norm_nonneg _)
        (by linarith [Γ.middleMargin_pos e])).1 ?_), rfl⟩
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (r 0), abs_nonneg (r 1), abs_nonneg (r 2), Γ.middleMargin_pos e]
    · rw [middleLevel, extend_apply' _ _ _ hr, Pi.zero_apply]

/-- An injective map of the open thickening that fixes the middle part of the slab keeps the test
function. -/
theorem middleLevel_comp_eq {g : Γ.regionOpens → Γ.regionOpens} (hg : Injective g)
    (hfix : ∀ p ∈ closedSlab, |p 0| < 1 / 2 → ∀ x : Γ.regionOpens, (x : M) = Γ.tube e p → g x = x)
    (x : Γ.regionOpens) : Γ.middleLevel e (g x) = Γ.middleLevel e x := by
  by_contra hne
  rcases eq_or_ne (Γ.middleLevel e x) 0 with h | h
  · obtain ⟨p, hp, hp0, hpx⟩ :=
      Γ.exists_of_middleLevel_ne_zero e (g x).2 fun h' => hne (h'.trans h.symm)
    exact hne (congrArg (fun y : Γ.regionOpens => Γ.middleLevel e y)
      (hg (hfix p hp hp0 (g x) hpx.symm)))
  · obtain ⟨p, hp, hp0, hpx⟩ := Γ.exists_of_middleLevel_ne_zero e x.2 h
    exact hne (congrArg (fun y : Γ.regionOpens => Γ.middleLevel e y) (hfix p hp hp0 x hpx.symm))

end GraphModel

end Canon.Skein
