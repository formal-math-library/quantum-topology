import Canon.Skein.Surface.Pants
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open Set Metric

namespace SkeinSurfacePants.FurtherChecks

/-- The standard pair of pants `T` is homeomorphic to the two-sphere `S² ⊆ ℝ³` minus three open
discs: there are three open spherical caps `{p ∈ S² | c_i < ⟪w_i, p⟫}`, each nonempty and proper
(`|c_i| < ‖w_i‖`), whose closed caps `{p ∈ S² | c_i ≤ ⟪w_i, p⟫}` are pairwise disjoint, with
`T ≃ₜ S² ∖ (cap₀ ∪ cap₁ ∪ cap₂)`.
Catalogue: qt-def-pair-of-pants. -/
theorem standardPants_homeomorph_sphere_diff_three_discs :
    ∃ (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) (c : Fin 3 → ℝ), (∀ i, abs (c i) < ‖w i‖) ∧
      (Pairwise fun i j ↦
        Disjoint {p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | c i ≤ inner ℝ (w i) p}
          {p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | c j ≤ inner ℝ (w j) p}) ∧
      Nonempty (standardPants ≃ₜ
        ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 \ ⋃ i, {p | c i < inner ℝ (w i) p})) := by
  have hin : ∀ (a b d : ℝ) (p : EuclideanSpace ℝ (Fin 3)),
      inner ℝ (!₂[a, b, d]) p = a * p 0 + b * p 1 + d * p 2 := by
    intro a b d p
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hnorm : ∀ a b d : ℝ, ‖!₂[a, b, d]‖ = √(a ^ 2 + b ^ 2 + d ^ 2) := by
    intro a b d
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hsph : ∀ p : EuclideanSpace ℝ (Fin 3),
      p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    intro p
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hcn : ∀ (u : ℂ) (r : ℝ), 0 ≤ r → (r ≤ ‖u‖ ↔ r ^ 2 ≤ u.re ^ 2 + u.im ^ 2) := by
    intro u r hr
    rw [← sq_le_sq₀ hr (norm_nonneg u), Complex.sq_norm, Complex.normSq_apply]
    constructor <;> intro h <;> nlinarith
  have hcn' : ∀ (u : ℂ) (r : ℝ), 0 ≤ r → (‖u‖ ≤ r ↔ u.re ^ 2 + u.im ^ 2 ≤ r ^ 2) := by
    intro u r hr
    rw [← sq_le_sq₀ (norm_nonneg u) hr, Complex.sq_norm, Complex.normSq_apply]
    constructor <;> intro h <;> nlinarith
  have hT : ∀ z : ℂ, z ∈ standardPants ↔ z.re ^ 2 + z.im ^ 2 ≤ 1 ∧
      1 / 16 ≤ (z.re + 1 / 2) ^ 2 + z.im ^ 2 ∧ 1 / 16 ≤ (z.re - 1 / 2) ^ 2 + z.im ^ 2 := by
    intro z
    simp only [standardPants, mem_sdiff, mem_closedBall, mem_ball, mem_union, not_or, not_lt,
      dist_eq_norm, sub_zero, sub_neg_eq_add]
    rw [hcn' z 1 zero_le_one, hcn (z + 1 / 2) (1 / 4) (by norm_num),
      hcn (z - 1 / 2) (1 / 4) (by norm_num)]
    simp
    norm_num
  set w : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![!₂[0, 0, 1], !₂[16, 0, -13], !₂[-16, 0, -13]]
    with hw
  set c : Fin 3 → ℝ := ![0, 19, 19] with hc
  refine ⟨w, c, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hw, hc] <;> norm_num [hnorm, Real.lt_sqrt]
  · intro i j hij
    rw [Set.disjoint_left]
    rintro p ⟨hp, h1⟩ ⟨-, h2⟩
    rw [hsph] at hp
    fin_cases i <;> fin_cases j <;> simp [hw, hc, hin] at hij h1 h2 <;> nlinarith
  have hY : ∀ p : EuclideanSpace ℝ (Fin 3),
      p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 \ ⋃ i, {p | c i < inner ℝ (w i) p} ↔
        p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 ∧ p 2 ≤ 0 ∧ 16 * p 0 - 13 * p 2 ≤ 19 ∧
          -16 * p 0 - 13 * p 2 ≤ 19 := by
    intro p
    rw [mem_sdiff, hsph, mem_iUnion]
    have e0 : inner ℝ (w 0) p = p 2 := by simp [hw, hin]
    have e1 : inner ℝ (w 1) p = 16 * p 0 - 13 * p 2 := by simp [hw, hin]; ring
    have e2 : inner ℝ (w 2) p = -16 * p 0 - 13 * p 2 := by simp [hw, hin]; ring
    have c0 : c 0 = 0 := by simp [hc]
    have c1 : c 1 = 19 := by simp [hc]
    have c2 : c 2 = 19 := by simp [hc]
    simp only [mem_ofPred_eq, not_exists, not_lt]
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨h0, by linarith [h 0], by linarith [h 1], by linarith [h 2]⟩
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨h0, fun i ↦ ?_⟩
      fin_cases i <;> simp [hw, hc, hin] <;> linarith
  let σ : ℂ → EuclideanSpace ℝ (Fin 3) := fun z ↦
    !₂[2 * z.re / (z.re ^ 2 + z.im ^ 2 + 1), 2 * z.im / (z.re ^ 2 + z.im ^ 2 + 1),
      (z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + z.im ^ 2 + 1)]
  let τ : EuclideanSpace ℝ (Fin 3) → ℂ := fun p ↦ ⟨p 0 / (1 - p 2), p 1 / (1 - p 2)⟩
  have hσ0 : ∀ z : ℂ, σ z 0 = 2 * z.re / (z.re ^ 2 + z.im ^ 2 + 1) := fun z ↦ by simp [σ]
  have hσ1 : ∀ z : ℂ, σ z 1 = 2 * z.im / (z.re ^ 2 + z.im ^ 2 + 1) := fun z ↦ by simp [σ]
  have hσ2 : ∀ z : ℂ, σ z 2 = (z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + z.im ^ 2 + 1) :=
    fun z ↦ by simp [σ]
  have hσY : ∀ z ∈ standardPants, σ z ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 \
      ⋃ i, {p | c i < inner ℝ (w i) p} := by
    intro z hz
    rw [hT] at hz
    obtain ⟨h0, h1, h2⟩ := hz
    have hs : 0 < z.re ^ 2 + z.im ^ 2 + 1 := by positivity
    rw [hY, hσ0, hσ1, hσ2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp
      ring
    · rw [div_le_iff₀ hs]
      linarith
    · rw [show 16 * (2 * z.re / (z.re ^ 2 + z.im ^ 2 + 1)) -
          13 * ((z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + z.im ^ 2 + 1)) =
          (32 * z.re - 13 * (z.re ^ 2 + z.im ^ 2 - 1)) / (z.re ^ 2 + z.im ^ 2 + 1) by ring,
        div_le_iff₀ hs]
      nlinarith
    · rw [show -16 * (2 * z.re / (z.re ^ 2 + z.im ^ 2 + 1)) -
          13 * ((z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + z.im ^ 2 + 1)) =
          (-32 * z.re - 13 * (z.re ^ 2 + z.im ^ 2 - 1)) / (z.re ^ 2 + z.im ^ 2 + 1) by ring,
        div_le_iff₀ hs]
      nlinarith
  have hτT : ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 \ ⋃ i, {p | c i < inner ℝ (w i) p},
      τ p ∈ standardPants := by
    intro p hp
    rw [hY] at hp
    obtain ⟨h0, h1, h2, h3⟩ := hp
    have hq : 0 < 1 - p 2 := by linarith
    rw [hT]
    simp only [τ]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
      nlinarith
    · rw [show (p 0 / (1 - p 2) + 1 / 2) ^ 2 + (p 1 / (1 - p 2)) ^ 2 =
          ((p 0 + (1 - p 2) / 2) ^ 2 + p 1 ^ 2) / (1 - p 2) ^ 2 by field_simp,
        le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hq.le (show 0 ≤ 19 + 13 * p 2 + 16 * p 0 by linarith)]
    · rw [show (p 0 / (1 - p 2) - 1 / 2) ^ 2 + (p 1 / (1 - p 2)) ^ 2 =
          ((p 0 - (1 - p 2) / 2) ^ 2 + p 1 ^ 2) / (1 - p 2) ^ 2 by field_simp,
        le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hq.le (show 0 ≤ 19 + 13 * p 2 - 16 * p 0 by linarith)]
  have hσc : Continuous σ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> simp <;> exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
  let e : standardPants ≃ ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 \
      ⋃ i, {p | c i < inner ℝ (w i) p}) :=
    { toFun := fun z ↦ ⟨σ z, hσY z z.2⟩
      invFun := fun p ↦ ⟨τ p, hτT p p.2⟩
      left_inv := by
        rintro ⟨z, hz⟩
        apply Subtype.ext
        have hs : 0 < z.re ^ 2 + z.im ^ 2 + 1 := by positivity
        apply Complex.ext
        · simp only [τ, hσ0, hσ2]
          field_simp
          ring
        · simp only [τ, hσ1, hσ2]
          field_simp
          ring
      right_inv := by
        rintro ⟨p, hp⟩
        apply Subtype.ext
        have hp' := (hY p).1 hp
        obtain ⟨h0, h1, h2, h3⟩ := hp'
        have hq : 0 < 1 - p 2 := by linarith
        have hk : (p 0 / (1 - p 2)) ^ 2 + (p 1 / (1 - p 2)) ^ 2 + 1 = 2 / (1 - p 2) := by
          rw [div_pow, div_pow, ← add_div,
            show p 0 ^ 2 + p 1 ^ 2 = (1 - p 2) * (1 + p 2) by linear_combination h0]
          field_simp
          ring
        have hk' : (p 0 / (1 - p 2)) ^ 2 + (p 1 / (1 - p 2)) ^ 2 - 1 = 2 / (1 - p 2) - 2 := by
          linarith
        ext i
        fin_cases i
        · show (σ (τ p)) 0 = p 0
          rw [hσ0]
          dsimp only [τ]
          rw [hk]
          field_simp
        · show (σ (τ p)) 1 = p 1
          rw [hσ1]
          dsimp only [τ]
          rw [hk]
          field_simp
        · show (σ (τ p)) 2 = p 2
          rw [hσ2]
          dsimp only [τ]
          rw [hk, hk']
          field_simp
          ring }
  have hcomp : IsCompact standardPants :=
    (isCompact_closedBall 0 1).diff (isOpen_ball.union isOpen_ball)
  have : CompactSpace standardPants := isCompact_iff_compactSpace.mp hcomp
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e)
    (Continuous.subtype_mk (hσc.comp continuous_subtype_val) _)⟩

end SkeinSurfacePants.FurtherChecks
