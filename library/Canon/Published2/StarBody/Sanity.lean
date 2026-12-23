/-
Tests for `Canon.Published2.StarBody`.
-/
import Canon.Published2.StarBody
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for the radial function of a set

* The radial function of the ball of radius `r` is `r / ‖u‖`, so it is `r` on the unit sphere.
* A compact set holds its farthest point on each ray that meets it, so that the supremum is a
  maximum.
* A closed set that is star-shaped about the origin is given by its radial function.
* The radial function is homogeneous of degree `-1`, monotone, and the inverse of the gauge.
* The whole space has the radial function `∞`, and a direction that misses the set gives `0`.
* Of a set that is not star-shaped only the farthest part on each ray counts.
-/

namespace Published2.StarBody.Sanity

open Published2.StarBody Set Metric
open scoped ENNReal NNReal

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K L : Set E} {u : E}

/-- A point of the set gives a lower bound. -/
theorem le_radialFunction {a : ℝ} (ha : 0 ≤ a) (h : a • u ∈ K) :
    ENNReal.ofReal a ≤ radialFunction K u :=
  le_iSup₂_of_le a.toNNReal (by rwa [Real.coe_toNNReal _ ha]) le_rfl

/-- The radial function is the least upper bound. -/
theorem radialFunction_le_iff {c : ℝ≥0∞} :
    radialFunction K u ≤ c ↔ ∀ a : ℝ, 0 ≤ a → a • u ∈ K → ENNReal.ofReal a ≤ c := by
  refine ⟨fun h a ha hu => (le_radialFunction ha hu).trans h, fun h => iSup₂_le fun a ha => ?_⟩
  simpa using h a a.2 ha

/-- A larger set has a larger radial function. -/
theorem radialFunction_mono (h : K ⊆ L) : radialFunction K u ≤ radialFunction L u :=
  radialFunction_le_iff.2 fun _ ha hu => le_radialFunction ha (h hu)

/-- The radial function is homogeneous of degree `-1`. -/
theorem radialFunction_smul {c : ℝ} (hc : 0 < c) :
    radialFunction K (c • u) = (ENNReal.ofReal c)⁻¹ * radialFunction K u := by
  have h₀ : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  apply le_antisymm
  · refine radialFunction_le_iff.2 fun a ha hu => ?_
    rw [smul_smul] at hu
    have := le_radialFunction (mul_nonneg ha hc.le) hu
    rw [ENNReal.ofReal_mul ha, mul_comm] at this
    calc ENNReal.ofReal a = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * ENNReal.ofReal a) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h₀ ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := by gcongr
  · rw [ENNReal.inv_mul_le_iff h₀ ENNReal.ofReal_ne_top]
    refine radialFunction_le_iff.2 fun a ha hu => ?_
    have := le_radialFunction (K := K) (u := c • u) (div_nonneg ha hc.le)
      (by rwa [smul_smul, div_mul_cancel₀ _ hc.ne'])
    calc ENNReal.ofReal a = ENNReal.ofReal c * ENNReal.ofReal (a / c) := by
          rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne']
      _ ≤ _ := by gcongr

/-- The whole space has an infinite radial function. -/
theorem radialFunction_univ : radialFunction (univ : Set E) u = ∞ :=
  ENNReal.eq_top_of_forall_nnreal_le fun r => by
    simpa using le_radialFunction (K := univ) (u := u) r.2 (mem_univ _)

/-- In a direction that misses the set the radial function is zero. -/
theorem radialFunction_eq_zero (h : ∀ a : ℝ, 0 < a → a • u ∉ K) : radialFunction K u = 0 :=
  le_antisymm (radialFunction_le_iff.2 fun a ha hu => by
    rw [(ha.eq_or_lt.resolve_right fun ha => h a ha hu).symm, ENNReal.ofReal_zero]) zero_le

/-- The radial function is the inverse of the gauge, in every direction that meets the set. -/
theorem radialFunction_eq_inv_gauge {a : ℝ} (ha : 0 < a) (h : a • u ∈ K) :
    radialFunction K u = (ENNReal.ofReal (gauge K u))⁻¹ := by
  have hbdd : BddBelow {r ∈ Ioi (0 : ℝ) | r⁻¹ • u ∈ K} := ⟨0, fun r hr => le_of_lt hr.1⟩
  apply le_antisymm
  · refine radialFunction_le_iff.2 fun b hb hu => ?_
    rcases hb.eq_or_lt with rfl | hb
    · simp
    · rw [ENNReal.le_inv_iff_le_inv, ← ENNReal.ofReal_inv_of_pos hb, gauge_def']
      exact ENNReal.ofReal_le_ofReal (csInf_le hbdd ⟨inv_pos.2 hb, by rwa [inv_inv]⟩)
  · rw [ENNReal.inv_le_iff_inv_le]
    by_contra! hlt
    obtain ⟨r, hr, hr₁, hr₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (gauge_nonneg _), gauge_def'] at hr₁
    have hne : {r ∈ Ioi (0 : ℝ) | r⁻¹ • u ∈ K}.Nonempty := ⟨a⁻¹, inv_pos.2 ha, by rwa [inv_inv]⟩
    obtain ⟨s, ⟨hs, hs'⟩, hsr⟩ := exists_lt_of_csInf_lt hne hr₁
    have := le_radialFunction (inv_pos.2 hs).le hs'
    rw [ENNReal.ofReal_inv_of_pos hs, ENNReal.inv_le_iff_inv_le] at this
    exact absurd (hr₂.trans_le (this.trans (ENNReal.ofReal_le_ofReal hsr.le))) (lt_irrefl _)

end Module

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {u : E}

/-- The radial function of a ball. -/
theorem radialFunction_closedBall {r : ℝ} (hr : 0 ≤ r) (hu : u ≠ 0) :
    radialFunction (closedBall 0 r) u = ENNReal.ofReal (r / ‖u‖) := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  apply le_antisymm
  · refine radialFunction_le_iff.2 fun a ha h => ENNReal.ofReal_le_ofReal ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ha] at h
    rwa [le_div_iff₀ hu']
  · refine le_radialFunction (by positivity) ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hu'.ne']

/-- In a compact set the supremum is a maximum. -/
theorem exists_radialFunction_eq (hK : IsCompact K) (hu : u ≠ 0) {a : ℝ} (ha : 0 ≤ a)
    (h : a • u ∈ K) : ∃ b : ℝ, 0 ≤ b ∧ b • u ∈ K ∧ radialFunction K u = ENNReal.ofReal b := by
  have hc : IsCompact (Ici (0 : ℝ) ∩ (fun x : ℝ => x • u) ⁻¹' K) :=
    ((isClosedEmbedding_smul_left hu).isCompact_preimage hK).inter_left isClosed_Ici
  obtain ⟨b, ⟨hb, hbK⟩, hmax⟩ := hc.exists_isGreatest ⟨a, ha, h⟩
  exact ⟨b, hb, hbK, le_antisymm (radialFunction_le_iff.2 fun c hc hcK =>
    ENNReal.ofReal_le_ofReal (hmax ⟨hc, hcK⟩)) (le_radialFunction hb hbK)⟩

/-- A closed set that is star-shaped about the origin is given by its radial function: it consists
of the vectors at which this function is at least one. -/
theorem mem_iff_one_le_radialFunction (hK : IsClosed K) (hs : StarConvex ℝ 0 K) :
    u ∈ K ↔ 1 ≤ radialFunction K u := by
  refine ⟨fun h => by simpa using le_radialFunction zero_le_one (by rwa [one_smul]), fun h => ?_⟩
  by_contra hu
  -- no multiple `a u` with `a` near `1` lies in `K`
  have hopen : IsOpen {a : ℝ | a • u ∉ K} :=
    hK.isOpen_compl.preimage (continuous_id.smul continuous_const)
  obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.1 hopen 1 (by simpa using hu)
  have hle : radialFunction K u ≤ ENNReal.ofReal (1 - ε) := by
    refine radialFunction_le_iff.2 fun a ha hau => ENNReal.ofReal_le_ofReal ?_
    by_contra! ha'
    rcases lt_or_ge a 1 with h₁ | h₁
    · refine hε' ?_ hau
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    · refine hu ?_
      have := hs hau (a := 1 - a⁻¹) (b := a⁻¹) (sub_nonneg.2 (inv_le_one_of_one_le₀ h₁))
        (by positivity) (by ring)
      rwa [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ (by linarith), one_smul] at this
  exact absurd (h.trans hle) (by
    rw [not_le, ENNReal.ofReal_lt_one]
    linarith)

end Normed

/-- Of a set that is not star-shaped only the farthest part counts: the two points `1` and `2` of
the line have the radial function `2` in the positive direction. -/
theorem radialFunction_pair : radialFunction ({1, 2} : Set ℝ) 1 = 2 := by
  apply le_antisymm
  · refine radialFunction_le_iff.2 fun a _ h => ?_
    rcases h with h | h
    · simp_all
    · simp_all
  · simpa using le_radialFunction (K := {1, 2}) (u := (1 : ℝ)) zero_le_two (by simp)

end Published2.StarBody.Sanity
