import Canon.Skein.TQFT.TraceLimit
import Mathlib.Tactic.LinearCombination

open MeasureTheory Real Kauffman

namespace TraceLimit.Sanity

/-- The theta graph: at each of the two vertices, the `k`-th leg is the edge `k`, so both
vertices meet all three edges. -/
def thetaLeg : Fin 2 → Fin 3 → Fin 3 := fun _ k ↦ k

/-- The dumbbell graph: loops `0` and `2` at the two vertices, joined by the bridge `1`. -/
def dumbbellLeg : Fin 2 → Fin 3 → Fin 3 := ![![0, 0, 1], ![2, 2, 1]]

/-- The graph of the genus-one pants decomposition: one edge and no vertex. -/
def torusLeg : Empty → Fin 3 → Unit := fun v ↦ v.elim

/-- A single vertex with three distinct edges. -/
def tripodLeg : Unit → Fin 3 → Fin 3 := fun _ k ↦ k

/-- On the theta graph the constant weighting `2/3` lies in `U_G` (vertex sum exactly `2`), and
the constant weighting `1` does not (vertex sum `3 > 2`). -/
theorem theta_const_mem_and_one_not_mem :
    (fun _ ↦ 2 / 3 : Fin 3 → ℝ) ∈ admissibleEdgeWeightings thetaLeg ∧
      (fun _ ↦ 1 : Fin 3 → ℝ) ∉ admissibleEdgeWeightings thetaLeg := by
  refine ⟨⟨fun _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩, ?_⟩
  rintro ⟨-, h⟩
  have := (h 0).1
  norm_num at this

/-- On the dumbbell graph, `(1/2, 1, 1/2)` (loops, bridge, loops) lies in `U_G` and
`(1/4, 1, 1/4)` does not: at a loop vertex the bridge weight is bounded by twice the loop
weight. -/
theorem dumbbell_loop_condition :
    (![1 / 2, 1, 1 / 2] : Fin 3 → ℝ) ∈ admissibleEdgeWeightings dumbbellLeg ∧
      (![1 / 4, 1, 1 / 4] : Fin 3 → ℝ) ∉ admissibleEdgeWeightings dumbbellLeg := by
  refine ⟨⟨fun e ↦ ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩, ?_⟩
  · fin_cases e <;> norm_num
  · simp only [one_div, dumbbellLeg, Fin.isValue, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val, le_add_iff_nonneg_right,
      zero_le_one, le_add_iff_nonneg_left, true_and]
    norm_num
  · simp only [one_div, dumbbellLeg, Fin.isValue, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val, le_add_iff_nonneg_right,
      zero_le_one, le_add_iff_nonneg_left, true_and]
    norm_num
  · rintro ⟨-, h⟩
    have := (h 0).2.2.2
    simp only [one_div, dumbbellLeg, Fin.isValue, Matrix.cons_val', Matrix.cons_val,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    norm_num at this

/-- For genus one (one edge, no vertex) `U_G = [0, 1]` and `dτ` has total mass `1`. -/
theorem torus_total_mass : edgeWeightingMeasure torusLeg Set.univ = 1 := by
  have hU : admissibleEdgeWeightings torusLeg = Set.Icc 0 1 := by
    ext τ
    constructor
    · rintro ⟨h, -⟩
      exact ⟨fun e ↦ (h e).1, fun e ↦ (h e).2⟩
    · rintro ⟨h0, h1⟩
      exact ⟨fun e ↦ ⟨h0 e, h1 e⟩, fun v ↦ v.elim⟩
  rw [edgeWeightingMeasure, Measure.restrict_apply_univ, hU, Real.volume_Icc_pi]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Pi.one_apply, Pi.zero_apply, sub_zero,
    ENNReal.ofReal_one, Finset.prod_const_one]

/-- On a single vertex with three edges the box `[1/2, 2/3]^3` lies in `U_G` and gets its
Lebesgue volume `(1/6)^3`: `dτ` is not normalised by the volume of `U_G`. -/
theorem tripod_box_measure :
    edgeWeightingMeasure tripodLeg (Set.Icc (fun _ ↦ 1 / 2) fun _ ↦ 2 / 3) =
      ENNReal.ofReal (1 / 6) ^ 3 := by
  have hsub : Set.Icc (fun _ ↦ 1 / 2 : Fin 3 → ℝ) (fun _ ↦ 2 / 3) ⊆
      admissibleEdgeWeightings tripodLeg := by
    rintro τ ⟨h1, h2⟩
    have a e : 1 / 2 ≤ τ e := h1 e
    have b e : τ e ≤ 2 / 3 := h2 e
    refine ⟨fun e ↦ ⟨by linarith [a e], by linarith [b e]⟩, fun _ ↦ ?_⟩
    simp only [tripodLeg]
    have := a 0; have := a 1; have := a 2; have := b 0; have := b 1; have := b 2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [edgeWeightingMeasure, Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.2 hsub,
    Real.volume_Icc_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Marché's explicit case `a/b = -1/2`, `ζ = 1`:
`F_μ(τ) = (∏_e ((-1)^{μ_e})^{m_e}) · ∏_e (2 cos(π τ_e))^{m_e}`. -/
theorem traceLimitIntegrand_neg_half {E : Type*} [Fintype E] (m : E → ℕ) (μ : E → ℤ)
    (τ : E → ℝ) :
    traceLimitIntegrand (-1 / 2) 1 m μ τ =
      (∏ e, ((-1 : ℝ) ^ μ e) ^ m e) * ∏ e, (2 * cos (π * τ e)) ^ m e := by
  unfold traceLimitIntegrand
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [← mul_pow]
  congr 1
  have h : 2 * π * ((-1 / 2 : ℚ) : ℝ) * ((μ e : ℝ) + 1) + π * ((1 : ℚ) : ℝ) * τ e =
      π * τ e - ((μ e + 1 : ℤ) : ℝ) * π := by
    push_cast; ring
  rw [h, cos_sub_int_mul_pi, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
  ring

/-- `F_μ` descends to `Λ_B`: it is unchanged by `μ ↦ μ + b ν` for every `ν : E → ℤ`, where
`b` is the denominator of `a/b`. -/
theorem traceLimitIntegrand_add_den_smul {E : Type*} [Fintype E] (q c : ℚ) (m : E → ℕ)
    (μ ν : E → ℤ) (τ : E → ℝ) :
    traceLimitIntegrand q c m (μ + (q.den : ℤ) • ν) τ = traceLimitIntegrand q c m μ τ := by
  unfold traceLimitIntegrand
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hq : (q : ℝ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
  rw [← cos_add_int_mul_two_pi (2 * π * q * ((μ e : ℝ) + 1) + π * c * τ e) (q.num * ν e)]
  congr 3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  linear_combination (2 * π * ν e) * hq

/-- The empty multicurve (every `m_e = 0`): `F_μ = 1`, an empty product of powers. -/
theorem traceLimitIntegrand_zero_mult {E : Type*} [Fintype E] (q c : ℚ) (μ : E → ℤ)
    (τ : E → ℝ) :
    traceLimitIntegrand q c (0 : E → ℕ) μ τ = 1 := by
  simp only [traceLimitIntegrand, Pi.zero_apply, pow_zero, Finset.prod_const_one]

/-- The empty graph (the sphere, no edge): `F_μ = 1`, an empty product. -/
theorem traceLimitIntegrand_of_isEmpty {E : Type*} [Fintype E] [IsEmpty E] (q c : ℚ)
    (m : E → ℕ) (μ : E → ℤ) (τ : E → ℝ) :
    traceLimitIntegrand q c m μ τ = 1 := by
  simp only [traceLimitIntegrand, Finset.univ_eq_empty, Finset.prod_empty]

end TraceLimit.Sanity
