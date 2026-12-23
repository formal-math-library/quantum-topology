/-
The displacement which rounds off a corner in a chart.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Profile
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Lipschitz
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The displacement rounding off a corner

On a small ball the displacement is the sum of a map with small Lipschitz constant, which makes a
chart linear on the edges, and a small multiple of the rescaled profile in the second coordinate,
cut off by a bump function. Its Lipschitz constant is at most one half.

## Main results

* `SpineCalculus.exists_roundingField`
-/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal ContDiff

namespace SpineCalculus

/-- Euclidean 3-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- There are bounds below which the cut-off sum of a Lipschitz map vanishing at the centre and the
rescaled profile of its first coordinate is a displacement with Lipschitz constant one half. -/
theorem exists_roundingField : ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
    ∀ (q₀ : R3) (r : ℝ), 0 < r → ∃ (β : R3 → ℝ) (g : ℝ → ℝ), ContDiff ℝ ∞ β ∧ ContDiff ℝ ∞ g ∧
      (∀ q ∈ closedBall q₀ r, β q = 1) ∧ (∀ q ∉ closedBall q₀ (2 * r), β q = 0) ∧
      ∀ (e : R3 → R3) (δ' : ℝ), |δ'| ≤ δ → e q₀ = 0 →
        (∀ y ∈ closedBall q₀ (3 * r), ∀ z ∈ closedBall q₀ (3 * r),
          ‖e y - e z‖ ≤ η * ‖y - z‖) →
        LipschitzWith (1 / 2 : ℝ≥0) fun q => β q •
          (e q + (δ' * (g ((q + e q - q₀) 0) - |(q + e q - q₀) 0|)) •
            EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
  obtain ⟨k, C, hk, hk0, hks⟩ := exists_profile
  let b : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨L, hL⟩ := (b.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport
    b.hasCompactSupport one_ne_zero
  refine ⟨1 / (4 * (3 * C * L + 2 * C + 1)), min 1 (1 / (4 * (3 * L + 1))), by positivity,
    by positivity, fun q₀ r hr => ?_⟩
  set β : R3 → ℝ := fun q => b (r⁻¹ • (q - q₀))
  set g : ℝ → ℝ := fun x => r * (k (x / r) + |x / r|)
  have hnorm : ∀ q, ‖r⁻¹ • (q - q₀)‖ = ‖q - q₀‖ / r := fun q => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div]
  have hβ0 : ∀ q ∉ closedBall q₀ (2 * r), β q = 0 := fun q hq => by
    refine b.zero_of_le_dist ?_
    rw [mem_closedBall, not_le, dist_eq_norm] at hq
    rw [dist_zero_right, hnorm]
    exact (le_div_iff₀ hr).2 hq.le
  refine ⟨β, g, b.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹),
    contDiff_const.mul (hks.comp (contDiff_id.div_const r)), fun q hq => ?_, hβ0,
    fun e δ' hδ' he0 he => ?_⟩
  · refine b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    rw [mem_closedBall, dist_eq_norm] at hq
    rw [hnorm]
    exact (div_le_one hr).2 hq
  have hg : ∀ x, g x - |x| = r * k (x / r) := fun x => by
    simp only [g, abs_div, abs_of_pos hr]
    field_simp
    ring
  have hkb : ∀ x, |k x| ≤ 3 * C := fun x => by
    rcases le_or_gt 1 |x| with h | h
    · rw [hk0 x h, abs_zero]
      positivity
    · have := hk.dist_le_mul x 2
      rw [hk0 2 (by norm_num), Real.dist_eq, Real.dist_eq, sub_zero] at this
      refine this.trans ?_
      have h3 : |x - 2| ≤ 3 := by
        rw [abs_le]
        constructor <;> linarith [abs_lt.1 h]
      linarith [mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg C)]
  set ey : R3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have hey : ‖ey‖ = 1 := by simp [ey]
  set x : R3 → ℝ := fun q => (q + e q - q₀) 0
  set G : R3 → R3 := fun q => e q + (δ' * (g (x q) - |x q|)) • ey
  show LipschitzWith (1 / 2 : ℝ≥0) fun q => β q • G q
  set η := min 1 (1 / (4 * (3 * (L : ℝ) + 1)))
  set δ := 1 / (4 * (3 * (C : ℝ) * L + 2 * C + 1))
  have hη : η * (3 * L + 1) ≤ 1 / 4 := by
    calc η * (3 * L + 1) ≤ 1 / (4 * (3 * L + 1)) * (3 * L + 1) := by
          gcongr
          exact min_le_right _ _
      _ = 1 / 4 := by field_simp
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη0 : 0 ≤ η := le_min zero_le_one (by positivity)
  have hδ : δ * (3 * C * L + 2 * C) ≤ 1 / 4 := by
    calc δ * (3 * C * L + 2 * C) ≤ δ * (3 * C * L + 2 * C + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = 1 / 4 := by simp only [δ]; field_simp
  have hq₀ : q₀ ∈ closedBall q₀ (3 * r) := mem_closedBall_self (by positivity)
  have hG : ∀ q ∈ closedBall q₀ (3 * r), ‖G q‖ ≤ r * (3 * η + 3 * C * δ) := fun q hq => by
    have h1 := he q hq q₀ hq₀
    rw [he0, sub_zero] at h1
    rw [mem_closedBall, dist_eq_norm] at hq
    calc ‖G q‖ ≤ ‖e q‖ + ‖(δ' * (g (x q) - |x q|)) • ey‖ := norm_add_le _ _
      _ ≤ η * (3 * r) + δ * (r * (3 * C)) := by
          refine add_le_add (h1.trans (by gcongr)) ?_
          rw [norm_smul, hey, mul_one, hg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr]
          exact mul_le_mul hδ' (mul_le_mul_of_nonneg_left (hkb _) hr.le) (by positivity)
            (by positivity)
      _ = r * (3 * η + 3 * C * δ) := by ring
  have hGlip : ∀ y ∈ closedBall q₀ (3 * r), ∀ z ∈ closedBall q₀ (3 * r),
      ‖G y - G z‖ ≤ (η + 2 * C * δ) * ‖y - z‖ := fun y hy z hz => by
    have h1 := he y hy z hz
    have hx : |x y - x z| ≤ 2 * ‖y - z‖ := by
      have hcoord : x y - x z = ((y - z) + (e y - e z)) 0 := by
        simp only [x, PiLp.sub_apply, PiLp.add_apply]
        ring
      rw [hcoord, ← Real.norm_eq_abs]
      refine (PiLp.norm_apply_le _ 0).trans ((norm_add_le _ _).trans ?_)
      nlinarith [norm_nonneg (y - z)]
    have hkd : |r * k (x y / r) - r * k (x z / r)| ≤ C * (2 * ‖y - z‖) := by
      have h := hk.dist_le_mul (x y / r) (x z / r)
      rw [Real.dist_eq, Real.dist_eq, div_sub_div_same, abs_div, abs_of_pos hr] at h
      rw [← mul_sub, abs_mul, abs_of_pos hr]
      calc r * |k (x y / r) - k (x z / r)| ≤ r * (C * (|x y - x z| / r)) := by gcongr
        _ = C * |x y - x z| := by field_simp
        _ ≤ C * (2 * ‖y - z‖) := by gcongr
    calc ‖G y - G z‖
        = ‖(e y - e z) + (δ' * (r * k (x y / r) - r * k (x z / r))) • ey‖ := by
          simp only [G, hg]
          congr 1
          module
      _ ≤ η * ‖y - z‖ + δ * (C * (2 * ‖y - z‖)) := by
          refine (norm_add_le _ _).trans (add_le_add h1 ?_)
          rw [norm_smul, hey, mul_one, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul hδ' hkd (abs_nonneg _) (by positivity)
      _ = (η + 2 * C * δ) * ‖y - z‖ := by ring
  have hβlip : ∀ y z, |β y - β z| ≤ L / r * ‖y - z‖ := fun y z => by
    have h := hL.dist_le_mul (r⁻¹ • (y - q₀)) (r⁻¹ • (z - q₀))
    rw [Real.dist_eq, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv,
      Real.norm_of_nonneg hr.le] at h
    calc |β y - β z| ≤ L * (r⁻¹ * ‖y - z‖) := h
      _ = L / r * ‖y - z‖ := by ring
  have hloc : ∀ q ∈ closedBall q₀ (3 * r), ∀ y ∈ closedBall q₀ (3 * r),
      ‖β y • G y - β q • G q‖ ≤ (1 / 2 : ℝ≥0) * ‖y - q‖ := fun q hq y hy => by
    have hb1 : |β y| ≤ 1 := by
      rw [abs_of_nonneg b.nonneg]
      exact b.le_one
    calc ‖β y • G y - β q • G q‖ = ‖(β y - β q) • G q + β y • (G y - G q)‖ := by
          congr 1
          module
      _ ≤ L / r * ‖y - q‖ * (r * (3 * η + 3 * C * δ)) + 1 * ((η + 2 * C * δ) * ‖y - q‖) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
          · exact mul_le_mul (hβlip y q) (hG q hq) (norm_nonneg _) (by positivity)
          · exact mul_le_mul hb1 (hGlip y hy q hq) (norm_nonneg _) zero_le_one
      _ = (η * (3 * L + 1) + δ * (3 * C * L + 2 * C)) * ‖y - q‖ := by field_simp; ring
      _ ≤ (1 / 2 : ℝ≥0) * ‖y - q‖ := by
          gcongr
          push_cast
          linarith
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine Canon.norm_sub_le_of_eventually_le (f := fun q => β q • G q)
    (convex_univ (𝕜 := ℝ) (E := R3)) (fun q _ => ?_) (mem_univ z) (mem_univ y)
  rw [nhdsWithin_univ]
  rcases lt_or_ge (dist q q₀) (3 * r) with h | h
  · exact eventually_of_mem (isOpen_ball.mem_nhds h) fun y hy =>
      hloc q h.le y (ball_subset_closedBall hy)
  · have hq : q ∈ (closedBall q₀ (2 * r))ᶜ := fun h' => by
      rw [mem_closedBall] at h'
      linarith
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hq] with y hy
    simp [hβ0 y hy, hβ0 q hq]

end SpineCalculus

end
