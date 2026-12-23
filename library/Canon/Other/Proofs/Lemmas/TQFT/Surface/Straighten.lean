import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Basic
import Canon.Other.Proofs.Lemmas.TQFT.Surface.StraightenEnds
import Mathlib.LinearAlgebra.QuadraticForm.Real

/-!
# Straightening a Morse function to standard position

At a non-degenerate critical point of a function of two variables, blending the function with the
quadratic part of its Taylor expansion by a cutoff on a small disc creates no critical point,
since the remainder is `o(r ^ 2)` and the differential of the quadratic part is at least `2 r`. So
an adapted Morse function on a surface bordism has a standard modification.

## Main results

* `Bordism.exists_isStandardMorse_isModification`: standard modifications exist;
* `Bordism.exists_isStandardMorse`: every surface bordism has a standard Morse function.
-/

open Set Filter Function Metric Module Canon.Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

/-- The signed sum of two squares. -/
def signedSquares (σ τ : ℝ) (q : ℝ × ℝ) : ℝ := σ * q.1 ^ 2 + τ * q.2 ^ 2

/-- Half of the second derivative of a signed sum of two squares, doubled. -/
def signedSquaresForm (σ τ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
  ((2 * σ) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((2 * τ) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem signedSquaresForm_apply (σ τ : ℝ) (u v : ℝ × ℝ) :
    signedSquaresForm σ τ u v = 2 * (σ * u.1 * v.1 + τ * u.2 * v.2) := by
  simp [signedSquaresForm]
  ring

theorem hasFDerivAt_signedSquares (σ τ : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (signedSquares σ τ) (signedSquaresForm σ τ q) q := by
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).pow 2).const_mul σ).add
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).pow 2).const_mul τ)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [signedSquaresForm]
  ring

theorem contDiff_signedSquares (σ τ : ℝ) : ContDiff ℝ ∞ (signedSquares σ τ) :=
  (contDiff_const.mul (contDiff_fst.pow 2)).add (contDiff_const.mul (contDiff_snd.pow 2))

/-- The differential of a signed sum of squares grows linearly. -/
theorem le_norm_signedSquaresForm {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (q : ℝ × ℝ) : 2 * ‖q‖ ≤ ‖signedSquaresForm σ τ q‖ := by
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hτ' : |τ| = 1 := by rcases hτ with rfl | rfl <;> simp
  have hv : ‖((σ * q.1, τ * q.2) : ℝ × ℝ)‖ = ‖q‖ := by
    simp [Prod.norm_def, hσ', hτ']
  have h := (signedSquaresForm σ τ q).le_opNorm (σ * q.1, τ * q.2)
  rw [hv, signedSquaresForm_apply] at h
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hq)
  have h2 : ‖q‖ * ‖q‖ ≤ q.1 ^ 2 + q.2 ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases max_cases |q.1| |q.2| with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e, abs_mul_abs_self] <;> nlinarith
  refine le_trans ?_ h
  refine le_trans ?_ (le_abs_self _)
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> nlinarith

/-- At a non-degenerate critical point in two variables, blending a function with the quadratic
part of its expansion on a small disc creates no critical point. -/
theorem exists_quadratic_blend {g : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 2 g U) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hd : fderiv ℝ g 0 = 0) (hH : fderiv ℝ (fderiv ℝ g) 0 = signedSquaresForm σ τ)
    {O : Set (ℝ × ℝ)} (hO : O ∈ 𝓝 (0 : ℝ × ℝ)) (hU0 : (0 : ℝ × ℝ) ∈ U) :
    ∃ (β : ℝ × ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧ ball 0 ρ ⊆ U ∩ O ∧ ContDiff ℝ ∞ β ∧
      (∀ q, β q ∈ Icc (0 : ℝ) 1) ∧ (∀ q ∉ closedBall (0 : ℝ × ℝ) (ρ / 2), β q = 0) ∧
      β =ᶠ[𝓝 0] 1 ∧
      ∀ q ∈ ball (0 : ℝ × ℝ) ρ, q ≠ 0 → fderiv ℝ g q ≠ 0 ∧
        fderiv ℝ (fun q ↦ g q + β q * (g 0 + signedSquares σ τ q - g q)) q ≠ 0 := by
  set S := Real.smoothTransition
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  set χ : ℝ → ℝ := fun s ↦ S (2 - 2 * s)
  have hχ : ContDiff ℝ ∞ χ := hS.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hχ0 : ∀ s, 1 < s → χ =ᶠ[𝓝 s] fun _ ↦ 0 := fun s hs ↦ by
    filter_upwards [lt_mem_nhds hs] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  obtain ⟨C, hC⟩ : ∃ C, ∀ s, 0 ≤ s → |deriv χ s| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hχ.continuous_deriv (by simp)).continuousOn
    refine ⟨max C 0, fun s hs ↦ ?_⟩
    rcases le_or_gt s 1 with h | h
    · exact (hC s ⟨hs, h⟩).trans (le_max_left _ _)
    · rw [(hχ0 s h).deriv_eq]
      simp
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
  set ε := 1 / (1 + 4 * C)
  have hε : 0 < ε := by positivity
  -- the remainder and its differential
  set R : ℝ × ℝ → ℝ := fun q ↦ g q - g 0 - signedSquares σ τ q
  set ψ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun q ↦ fderiv ℝ g q - signedSquaresForm σ τ q
  have hR : ∀ q ∈ U, HasFDerivAt R (ψ q) q := fun q hq ↦
    (((hg.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.sub_const (g 0)).sub
      (hasFDerivAt_signedSquares σ τ q)
  have hψ0 : HasFDerivAt ψ (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) 0 := by
    have h := ((((hg.contDiffAt (hU.mem_nhds hU0)).fderiv_right (m := 1) le_rfl).differentiableAt
      (by simp)).hasFDerivAt).sub (signedSquaresForm σ τ).hasFDerivAt
    rwa [hH, sub_self] at h
  have hsmall : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ‖ψ q‖ ≤ ε * ‖q‖ := by
    filter_upwards [(hasFDerivAt_iff_isLittleO_nhds_zero.1 hψ0).bound hε] with q hq
    simpa [ψ, hd] using hq
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem (hU.mem_nhds hU0) hO) hsmall)
  have hRle : ∀ q ∈ ball (0 : ℝ × ℝ) ρ, ‖R q‖ ≤ ε * ‖q‖ * ‖q‖ := fun q hq ↦ by
    have hsub : closedBall (0 : ℝ × ℝ) ‖q‖ ⊆ ball 0 ρ :=
      closedBall_subset_ball (mem_ball_zero_iff.1 hq)
    have := (convex_closedBall (0 : ℝ × ℝ) ‖q‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx ↦ (hR x (hball (hsub hx)).1.1).hasFDerivWithinAt)
      (fun x hx ↦ ((hball (hsub hx)).2.trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) hε.le)))
      (mem_closedBall_self (norm_nonneg q)) (mem_closedBall_zero_iff.2 le_rfl)
    simpa [R, signedSquares] using this
  set r := ρ / 2
  have hr : 0 < r := half_pos hρ
  set β : ℝ × ℝ → ℝ := fun q ↦ χ ((q.1 ^ 2 + q.2 ^ 2) / r ^ 2)
  have hsq : ∀ q : ℝ × ℝ, r < ‖q‖ → r ^ 2 < q.1 ^ 2 + q.2 ^ 2 := fun q hq ↦ by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hq
    rcases hq with hq | hq <;>
      nlinarith [pow_lt_pow_left₀ hq hr.le two_ne_zero, sq_abs q.1, sq_abs q.2, sq_nonneg q.1,
        sq_nonneg q.2]
  refine ⟨β, ρ, hρ, fun q hq ↦ (hball hq).1, hχ.comp
    (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div_const _),
    fun q ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun q hq ↦ ?_, ?_,
    fun q hq hq0 ↦ ?_⟩
  · refine (hχ0 _ ((one_lt_div (by positivity)).2 (hsq q ?_))).eq_of_nhds
    simpa [r] using hq
  · have ht : Tendsto (fun q : ℝ × ℝ ↦ (q.1 ^ 2 + q.2 ^ 2) / r ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_fst.pow 2).add (continuous_snd.pow 2)).div_const (r ^ 2)
        |>.tendsto (0 : ℝ × ℝ)
    filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with q hq'
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hqU : q ∈ U := (hball hq).1.1
  have hψq : ‖ψ q‖ ≤ ε * ‖q‖ := (hball hq).2
  have hqpos : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have hQ := le_norm_signedSquaresForm hσ hτ q
  have hε1 : ε ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have e : ψ q = -signedSquaresForm σ τ q := by simp [ψ, h0]
    rw [e, norm_neg] at hψq
    nlinarith
  -- the differential of the blend
  set s := (q.1 ^ 2 + q.2 ^ 2) / r ^ 2
  set L : ℝ × ℝ →L[ℝ] ℝ := (r ^ 2)⁻¹ •
    ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hs : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 ^ 2 + q.2 ^ 2) / r ^ 2) L q := by
    simp only [div_eq_inv_mul]
    refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).pow 2) |>.const_mul (r ^ 2)⁻¹).congr_fderiv ?_
    ext <;> simp [L]
  have hβ : HasFDerivAt β (deriv χ s • L) q :=
    HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ ↦ (q.1 ^ 2 + q.2 ^ 2) / r ^ 2) q
      (hχ.differentiable (by simp) s).hasDerivAt hs
  have hF : HasFDerivAt (fun q ↦ g q + β q * (g 0 + signedSquares σ τ q - g q))
      (signedSquaresForm σ τ q + ((1 - β q) • ψ q - R q • (deriv χ s • L))) q := by
    have hd1 := ((hg.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)).hasFDerivAt
    refine (hd1.add (hβ.mul (((hasFDerivAt_signedSquares σ τ q).const_add (g 0)).sub hd1))
      ).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [ψ, R]
    ring
  rw [hF.fderiv] at h0
  have e : signedSquaresForm σ τ q = -((1 - β q) • ψ q - R q • (deriv χ s • L)) :=
    eq_neg_of_add_eq_zero_left h0
  have h1 : ‖(1 - β q) • ψ q‖ ≤ ε * ‖q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (sub_nonneg.2 (Real.smoothTransition.le_one _) : 0 ≤ 1 - β q)]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self _ (Real.smoothTransition.nonneg _))) hψq
  have h2 : ‖R q • (deriv χ s • L)‖ ≤ 4 * C * ε * ‖q‖ := by
    by_cases hqr : r < ‖q‖
    · rw [(hχ0 s ((one_lt_div (by positivity)).2 (hsq q hqr))).deriv_eq]
      simp
      positivity
    rw [norm_smul, norm_smul]
    have hL : ‖L‖ ≤ 4 / r := by
      refine L.opNorm_le_bound (by positivity) fun v ↦ ?_
      have hb : |2 * q.1 * v.1 + 2 * q.2 * v.2| ≤ 4 * r * ‖v‖ := by
        have a1 : |q.1| ≤ r := (norm_fst_le q).trans (not_lt.1 hqr)
        have a2 : |q.2| ≤ r := (norm_snd_le q).trans (not_lt.1 hqr)
        have b1 : |v.1| ≤ ‖v‖ := norm_fst_le v
        have b2 : |v.2| ≤ ‖v‖ := norm_snd_le v
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul, abs_two]
        nlinarith [mul_le_mul a1 b1 (abs_nonneg _) hr.le, mul_le_mul a2 b2 (abs_nonneg _) hr.le]
      have hLv : L v = (r ^ 2)⁻¹ * (2 * q.1 * v.1 + 2 * q.2 * v.2) := by simp [L]; ring
      rw [hLv, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (r ^ 2)⁻¹)]
      calc (r ^ 2)⁻¹ * |2 * q.1 * v.1 + 2 * q.2 * v.2| ≤ (r ^ 2)⁻¹ * (4 * r * ‖v‖) := by gcongr
        _ = 4 / r * ‖v‖ := by field_simp
    calc ‖R q‖ * (‖deriv χ s‖ * ‖L‖) ≤ (ε * ‖q‖ * r) * (C * (4 / r)) := by
          gcongr
          · exact (hRle q hq).trans (by gcongr; exact not_lt.1 hqr)
          · exact hC s (by positivity)
      _ = 4 * C * ε * ‖q‖ := by field_simp
  have h3 := norm_sub_le ((1 - β q) • ψ q) (R q • (deriv χ s • L))
  rw [e, norm_neg] at hQ
  have h4 : ε * (1 + 4 * C) = 1 := div_mul_cancel₀ 1 (by linarith)
  nlinarith

/-- A non-degenerate symmetric bilinear form on a plane is, in suitable linear coordinates, twice
a signed sum of products. -/
theorem exists_diagonalization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) (hn : ∀ u, (∀ v, B u v = 0) → u = 0) :
    ∃ (e : (ℝ × ℝ) ≃L[ℝ] E) (σ τ : ℝ), (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      ∀ u v, B (e u) (e v) = signedSquaresForm σ τ u v := by
  set b : LinearMap.BilinMap ℝ E ℝ := (1 / 2 : ℝ) •
    ((ContinuousLinearMap.coeLM ℝ).comp (B : E →ₗ[ℝ] E →L[ℝ] ℝ))
  set Q := LinearMap.BilinMap.toQuadraticMap b
  have hb : ∀ u v, b u v = (1 / 2) * B u v := fun u v ↦ rfl
  have hA : ∀ u v, QuadraticMap.associated (R := ℝ) Q u v = b u v := fun u v ↦ by
    simp [Q, QuadraticMap.associated_apply, hb, hs v u]
    ring
  have hsep : (QuadraticMap.associated (R := ℝ) Q).SeparatingLeft := fun u hu ↦
    hn u fun v ↦ by simpa [hA, hb] using hu v
  obtain ⟨n, hn2, w, hw, ⟨φ⟩⟩ : ∃ n, n = 2 ∧ ∃ w : Fin n → ℝ, (∀ i, w i = -1 ∨ w i = 1) ∧
      QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ w) :=
    ⟨_, hE, QuadraticForm.equivalent_one_neg_one_weighted_sum_squared Q hsep⟩
  subst hn2
  set e : (ℝ × ℝ) ≃ₗ[ℝ] E := (LinearEquiv.finTwoArrow ℝ ℝ).symm.trans φ.toLinearEquiv.symm
  refine ⟨e.toContinuousLinearEquiv, w 0, w 1, (hw 0).symm, (hw 1).symm, fun u v ↦ ?_⟩
  have hQe : ∀ p : ℝ × ℝ, (1 / 2) * B (e p) (e p) = signedSquares (w 0) (w 1) p := fun p ↦ by
    rw [← hb, show b (e p) (e p) = Q (e p) from rfl, ← φ.map_app]
    simp [e, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, signedSquares]
    ring
  have h1 := hQe (u + v)
  have h2 := hQe u
  have h3 := hQe v
  simp only [map_add, add_apply] at h1
  show B (e u) (e v) = _
  rw [signedSquaresForm_apply]
  simp only [signedSquares, Prod.fst_add, Prod.snd_add] at h1 h2 h3
  linarith [hs (e u) (e v)]

section Plane

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- Smoothness on the plane does not distinguish the product structure from that of a vector
space. -/
theorem contMDiffOn_plane_iff {f : ℝ × ℝ → M} {s : Set (ℝ × ℝ)} :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) J ∞ f s ↔ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ f s := by
  rw [modelWithCornersSelf_prod, chartedSpaceSelf_prod]

/-- Smoothness into the plane does not distinguish the product structure from that of a vector
space. -/
theorem contMDiffOn_to_plane_iff {f : M → ℝ × ℝ} {s : Set M} :
    ContMDiffOn J (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ f s ↔ ContMDiffOn J 𝓘(ℝ, ℝ × ℝ) ∞ f s := by
  rw [modelWithCornersSelf_prod, chartedSpaceSelf_prod]

/-- Differentiability on the plane does not distinguish the product structure from that of a
vector space. -/
theorem mdifferentiableAt_plane_iff {f : ℝ × ℝ → M} {q : ℝ × ℝ} :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) J f q ↔ MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J f q := by
  rw [modelWithCornersSelf_prod, chartedSpaceSelf_prod]

end Plane

namespace Bordism

open Canon.TQFT (planeOrientation IsStandardMorse)

variable {X Y : ClosedOrientedManifold 1} {W : Bordism X Y}

/-- Near a point `f` is, in positively oriented coordinates centred there, its value plus a
signed sum of two squares. -/
def HasQuadraticCoords (W : Bordism X Y) (f : W.carrier → ℝ) (z : W.carrier) : Prop :=
  ∃ (r : ℝ) (φ : ℝ × ℝ → W.carrier) (σ τ : ℝ), 0 < r ∧ (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
    φ (0, 0) = z ∧ InjOn φ (ball 0 r) ∧
    IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ φ (ball 0 r) ∧
    (∀ q ∈ ball (0 : ℝ × ℝ) r, PreservesOrientation
      (differential (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) φ q).toLinearMap
      (planeOrientation.orient q) (W.orientation.orient (φ q))) ∧
    ∀ q ∈ ball (0 : ℝ × ℝ) r, f (φ q) = f z + σ * q.1 ^ 2 + τ * q.2 ^ 2

/-- Quadratic coordinates only depend on the germ of the function. -/
theorem HasQuadraticCoords.congr {f f' : W.carrier → ℝ} {z : W.carrier}
    (h : HasQuadraticCoords W f z) (he : f' =ᶠ[𝓝 z] f) : HasQuadraticCoords W f' z := by
  obtain ⟨r, φ, σ, τ, hr, hσ, hτ, h0, hinj, hd, ho, hf⟩ := h
  have hc : ContinuousAt φ (0, 0) :=
    (hd ⟨(0, 0), mem_ball_self hr⟩).contMDiffAt.continuousAt
  have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), f' (φ q) = f (φ q) :=
    hc.tendsto.eventually (show ∀ᶠ y in 𝓝 (φ (0, 0)), f' y = f y from h0.symm ▸ he)
  obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hsub : ball (0 : ℝ × ℝ) (min r r') ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  refine ⟨min r r', φ, σ, τ, lt_min hr hr', hσ, hτ, h0, hinj.mono hsub,
    fun ⟨q, hq⟩ ↦ hd ⟨q, hsub hq⟩, fun q hq ↦ ho q (hsub hq), fun q hq ↦ ?_⟩
  rw [hball q (ball_subset_ball (min_le_right _ _) hq), hf q (hsub hq), he.eq_of_nhds]

omit W in
/-- Coordinates of a chart, linearly changed, form a local diffeomorphism of the plane. -/
theorem exists_linearChart {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) M]
    [IsManifold (collarModel 1) ∞ M] {z : M} (hz : (collarModel 1).IsInteriorPoint z)
    (e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    ∃ P : PartialDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) (ℝ × ℝ) M ∞,
      (0 : ℝ × ℝ) ∈ P.source ∧ P 0 = z ∧
      (∀ q, P q = (extChartAt (collarModel 1) z).symm (extChartAt (collarModel 1) z z + e q)) ∧
      ∀ y, P.symm y = e.symm (extChartAt (collarModel 1) z y - extChartAt (collarModel 1) z z) := by
  set c := extChartAt (collarModel 1) z
  set A : (ℝ × ℝ) → _ := fun q ↦ c z + e q
  have hA : ContDiff ℝ ∞ A := contDiff_const.add e.contDiff
  refine ⟨{ toFun := fun q ↦ c.symm (A q)
            invFun := fun y ↦ e.symm (c y - c z)
            source := A ⁻¹' interior c.target
            target := c.source ∩ c ⁻¹' interior c.target
            map_source' := fun q hq ↦ ⟨c.map_target (interior_subset hq), by
              rw [mem_preimage, c.right_inv (interior_subset hq)]; exact hq⟩
            map_target' := fun y hy ↦ by simpa [A] using hy.2
            left_inv' := fun q hq ↦ by simp [c.right_inv (interior_subset hq), A]
            right_inv' := fun y hy ↦ by simp [A, c.left_inv hy.1]
            open_source := isOpen_interior.preimage hA.continuous
            open_target := (continuousOn_extChartAt z).isOpen_inter_preimage
              (isOpen_extChartAt_source z) isOpen_interior
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ?_, ?_, fun q ↦ rfl, fun y ↦ rfl⟩
  · exact contMDiffOn_plane_iff.2 ((contMDiffOn_extChartAt_symm z).comp hA.contMDiff.contMDiffOn
      fun q hq ↦ interior_subset (s := c.target) hq)
  · refine contMDiffOn_to_plane_iff.2 ?_
    have hE : ContDiff ℝ ∞ fun v ↦ e.symm (v - c z) :=
      e.symm.contDiff.comp (contDiff_id.sub contDiff_const)
    exact hE.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt.mono fun y hy ↦ by
      simpa [c] using hy.1)
  · show A 0 ∈ interior c.target
    simp only [A, map_zero, add_zero]
    exact ((collarModel 1).isInteriorPoint_iff).1 hz
  · show c.symm (A 0) = z
    rw [show A 0 = c z by simp [A]]
    exact extChartAt_to_inv z

/-- A modification which is a signed sum of squares near a given critical point, with the same
Hessian there. -/
theorem exists_isModification_eq_quadratic {f : W.carrier → ℝ}
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary) {z : W.carrier}
    (hz : IsCriticalPoint (collarModel 1) f z) {N : Set W.carrier} (hN : IsOpen N) (hzN : z ∈ N)
    {T : Set ℝ} (hT : T.Finite) (hzT : f z ∉ T) :
    ∃ f', IsModification W N T f f' ∧ HasQuadraticCoords W f' z ∧
      chartHessian (collarModel 1) f' z = chartHessian (collarModel 1) f z := by
  obtain ⟨hint, hf2, -, hnd⟩ := hf.isMorse.2 z hz
  set c := extChartAt (collarModel 1) z
  set gc := f ∘ c.symm
  have hHs := (hf.isMorse.2 z hz).chartHessian_symm
  obtain ⟨e₀, σ, τ, hσ, hτ, he₀⟩ := exists_diagonalization (by simp)
    (chartHessian (collarModel 1) f z) hHs hnd
  -- choose the sign of the first axis so that the coordinates are positive
  obtain ⟨e, he, P, hP0, hPz, hPe, hPs, hPo⟩ :
      ∃ e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        (∀ u v, chartHessian (collarModel 1) f z (e u) (e v) = signedSquaresForm σ τ u v) ∧
        ∃ P : PartialDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) (ℝ × ℝ) W.carrier ∞,
          (0 : ℝ × ℝ) ∈ P.source ∧ P 0 = z ∧
          (∀ q, P q = c.symm (c z + e q)) ∧ (∀ y, P.symm y = e.symm (c y - c z)) ∧
          PreservesOrientationAt planeOrientation W.orientation P 0 := by
    obtain ⟨P, hP0, hPz, hPe, hPs⟩ := exists_linearChart hint e₀
    have hd := bijective_differential (P.isLocalDiffeomorphAt _ _ _ hP0) (by simp)
    rcases preservesOrientationAt_or_neg (o := planeOrientation) (o' := W.orientation) hd
      with hpo | hneg
    · exact ⟨e₀, he₀, P, hP0, hPz, hPe, hPs, hpo⟩
    set J : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
      (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    obtain ⟨P', hP'0, hP'z, hP'e, hP's⟩ := exists_linearChart hint (J.trans e₀)
    refine ⟨J.trans e₀, fun u v ↦ ?_, P', hP'0, hP'z, hP'e, hP's, ?_⟩
    · show chartHessian (collarModel 1) f z (e₀ (J u)) (e₀ (J v)) = _
      rw [he₀, signedSquaresForm_apply, signedSquaresForm_apply]
      simp [J]
    have hJd : differential (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) J 0 =
        (J : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
      rw [differential, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      exact J.fderiv
    have hJdet : LinearMap.det (J : ℝ × ℝ →L[ℝ] ℝ × ℝ).toLinearMap = -1 := by
      have : (J : ℝ × ℝ →L[ℝ] ℝ × ℝ).toLinearMap =
          LinearMap.prodMap (-LinearMap.id) LinearMap.id := by
        ext <;> simp [J]
      rw [this, LinearMap.det_prodMap, LinearMap.det_id, mul_one, ← neg_one_smul ℝ LinearMap.id,
        LinearMap.det_smul]
      simp
    have hJo : PreservesOrientationAt planeOrientation (-planeOrientation) J 0 := by
      refine (preservesOrientationAt_or_neg ?_).resolve_left fun hp ↦ ?_
      · rw [hJd]; exact J.bijective
      · unfold PreservesOrientationAt at hp
        rw [hJd, map_zero, preservesOrientation_self_iff_det_pos, hJdet] at hp
        norm_num at hp
    have hPJ : (P' : ℝ × ℝ → W.carrier) = P ∘ J := funext fun q ↦ by
      rw [hP'e, comp_apply, hPe]
      rfl
    rw [hPJ]
    have hJdiff : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) J 0 := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (J.differentiableAt).mdifferentiableAt
    exact PreservesOrientationAt.comp
      (show PreservesOrientationAt (-planeOrientation) W.orientation P (J 0) by
        rw [map_zero, preservesOrientationAt_neg_left_iff]; exact hneg)
      hJo ((P.mdifferentiableAt (by simp) (by rwa [map_zero]))) hJdiff
  have hQ := hPo
  set g : ℝ × ℝ → ℝ := fun q ↦ f (P q)
  have hU : IsOpen P.source := P.open_source
  have hg : ContDiffOn ℝ ∞ g P.source := by
    exact contMDiffOn_iff_contDiffOn.1
      (hf.isMorse.1.comp_contMDiffOn (contMDiffOn_plane_iff.1 P.contMDiffOn))
  -- the germ of the function in the coordinates
  set L := fun y ↦ e.symm (y - c z)
  have hL : ∀ y, HasFDerivAt L (e.symm : _ →L[ℝ] ℝ × ℝ) y := fun y ↦
    e.symm.toContinuousLinearMap.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const (c z))
  have hL0 : L (c z) = 0 := by simp [L]
  have hgc : gc =ᶠ[𝓝 (c z)] g ∘ L := .of_forall fun y ↦ by
    simp [gc, g, L, hPe]
  have hg2 : ContDiffAt ℝ 2 g 0 :=
    (hg.contDiffAt (hU.mem_nhds hP0)).of_le (WithTop.coe_le_coe.2 le_top)
  have hd0 : fderiv ℝ g 0 = 0 := by
    have h0 :=
        (isCriticalPoint_iff_fderiv_eq_zero hint (hf.isMorse.1.mdifferentiableAt (by simp))).1 hz
    have h1 : HasFDerivAt gc ((fderiv ℝ g 0).comp (e.symm : _ →L[ℝ] ℝ × ℝ)) (c z) :=
      (((hL0.symm ▸ (hg2.differentiableAt (by simp)).hasFDerivAt :
        HasFDerivAt g (fderiv ℝ g 0) (L (c z))).comp (c z) (hL _))).congr_of_eventuallyEq hgc
    rw [h1.fderiv] at h0
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simpa using DFunLike.congr_fun h0 (e v)
  have hcomp : ∀ {k : ℝ × ℝ → ℝ}, ContDiffAt ℝ 2 k 0 → fderiv ℝ k 0 = 0 → ∀ u v,
      fderiv ℝ (fderiv ℝ (k ∘ L)) (c z) u v =
        fderiv ℝ (fderiv ℝ k) 0 (e.symm u) (e.symm v) := fun {k} hk hk0 u v ↦ by
    have hLs : ContDiffAt ℝ 2 L (c z) :=
      (e.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    rw [fderiv_fderiv_comp_apply (hL0.symm ▸ hk) hLs (hL0.symm ▸ hk0), hL0, (hL _).fderiv]
    rfl
  have hH : fderiv ℝ (fderiv ℝ g) 0 = signedSquaresForm σ τ :=
    ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
    have h := hcomp hg2 hd0 (e u) (e v)
    rw [← hgc.fderiv.fderiv_eq, e.symm_apply_apply, e.symm_apply_apply] at h
    rw [← h, ← he]
    rfl
  -- thresholds
  obtain ⟨η, hη, hηT⟩ : ∃ η > (0 : ℝ), ∀ t ∈ insert 0 (insert 1 T), η ≤ |t - f z| := by
    have hfin := (((hT.insert 1).insert 0).image fun t ↦ |t - f z|)
    refine ⟨(hfin.toFinset).min' ⟨_, hfin.mem_toFinset.2 ⟨0, mem_insert _ _, rfl⟩⟩, ?_,
      fun t ht ↦ Finset.min'_le _ _ (hfin.mem_toFinset.2 ⟨t, ht, rfl⟩)⟩
    refine (Finset.lt_min'_iff _ _).2 fun b hb ↦ ?_
    obtain ⟨t, ht, rfl⟩ := hfin.mem_toFinset.1 hb
    refine abs_pos.2 (sub_ne_zero.2 ?_)
    have hv := hf.criticalValue_mem_Ioo hz
    rcases ht with rfl | rfl | ht
    exacts [hv.1.ne, hv.2.ne', fun h ↦ hzT (h ▸ ht)]
  have hg0 : g 0 = f z := by simp [g, hPz]
  set O : Set (ℝ × ℝ) := {q | P q ∈ N} ∩ {q | |g q - f z| < η} ∩ {q | |signedSquares σ τ q| < η}
  have hO : O ∈ 𝓝 (0 : ℝ × ℝ) := by
    refine inter_mem (inter_mem ?_ ?_) ?_
    · exact (P.isLocalDiffeomorphAt _ _ _ hP0).contMDiffAt.continuousAt.preimage_mem_nhds
        (hN.mem_nhds (by rwa [hPz]))
    · exact (((hg2.continuousAt).sub continuousAt_const).abs).preimage_mem_nhds
        (Iio_mem_nhds (by simpa [hg0] using hη))
    · exact ((contDiff_signedSquares σ τ).continuous.abs.continuousAt).preimage_mem_nhds
        (Iio_mem_nhds (by simpa [signedSquares] using hη))
  obtain ⟨β, ρ, hρ, hball, hβ, hβI, hβ0, hβ1, hreg⟩ :=
    exists_quadratic_blend hU (hg.of_le (WithTop.coe_le_coe.2 le_top)) hσ hτ hd0 hH hO hP0
  have hcl : closedBall (0 : ℝ × ℝ) (ρ / 2) ⊆ ball 0 ρ := closedBall_subset_ball (by linarith)
  set k : ℝ × ℝ → ℝ := fun q ↦ β q * (g 0 + signedSquares σ τ q - g q)
  set K : Set W.carrier := P '' closedBall 0 (ρ / 2)
  have hKt : K ⊆ P.target := image_subset_iff.2 fun q hq ↦ P.map_source (hball (hcl hq)).1
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (P.contMDiffOn.continuousOn.mono fun q hq ↦ (hball (hcl hq)).1)
  set h : W.carrier → ℝ := P.target.indicator (k ∘ P.symm)
  set f' : W.carrier → ℝ := fun y ↦ f y + h y
  have hk : ContDiffOn ℝ ∞ k P.source :=
    hβ.contDiffOn.mul ((contDiffOn_const.add (contDiff_signedSquares σ τ).contDiffOn).sub hg)
  have hh0 : ∀ y ∉ K, h y = 0 := fun y hy ↦ by
    by_cases hyt : y ∈ P.target
    · show P.target.indicator (k ∘ P.symm) y = 0
      rw [Set.indicator_of_mem hyt]
      have : P.symm y ∉ closedBall (0 : ℝ × ℝ) (ρ / 2) := fun hq ↦ hy ⟨_, hq, P.right_inv hyt⟩
      exact mul_eq_zero.2 (Or.inl (hβ0 _ this))
    · exact Set.indicator_of_notMem hyt _
  have hf' : ContMDiff (collarModel 1) 𝓘(ℝ, ℝ) ∞ f' := by
    refine hf.isMorse.1.add fun y ↦ ?_
    by_cases hyt : y ∈ P.target
    · have hsymm := P.symm.contMDiffOn
      have hk'' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ k P.source :=
        contMDiffOn_plane_iff.2 hk.contMDiffOn
      refine ((hk''.comp hsymm fun y hy ↦ P.map_target hy).contMDiffAt
        (P.open_target.mem_nhds hyt)).congr_of_eventuallyEq ?_
      filter_upwards [P.open_target.mem_nhds hyt] with w hw using Set.indicator_of_mem hw _
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun hy ↦ hyt (hKt hy)] with w hw
      exact hh0 w hw
  have hfar : ∀ y ∉ K, f' =ᶠ[𝓝 y] f := fun y hy ↦ by
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hy] with w hw
    simp [f', hh0 w hw]
  have hgP : ∀ q ∈ P.source, f' (P q) = g q + k q := fun q hq ↦ by
    simp only [f', h, Set.indicator_of_mem (P.map_source hq), comp_apply]
    rw [show P.symm (P q) = q from P.left_inv hq]
  have hnc : ∀ q ∈ ball (0 : ℝ × ℝ) ρ, q ≠ 0 → ¬ IsCriticalPoint (collarModel 1) f (P q) ∧
      ¬ IsCriticalPoint (collarModel 1) f' (P q) := fun q hq hq0 ↦ by
    have hPd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (collarModel 1) P q :=
      mdifferentiableAt_plane_iff.1 (P.mdifferentiableAt (by simp) (hball hq).1)
    have key : ∀ F : W.carrier → ℝ, IsCriticalPoint (collarModel 1) F (P q) →
        fderiv ℝ (F ∘ P) q = 0 := fun F hF ↦ by
      have := mfderiv_comp q hF.1 hPd
      rw [hF.2, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv] at this
      exact this
    refine ⟨fun hc ↦ (hreg q hq hq0).1 (key f hc), fun hc ↦ (hreg q hq hq0).2 ?_⟩
    rw [← key f' hc]
    exact Filter.EventuallyEq.fderiv_eq ((Filter.eventually_of_mem (hU.mem_nhds (hball hq).1)
      fun w hw ↦ (hgP w hw).symm))
  -- near the point the new function is the quadratic
  have hev : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), f' (P q) = g 0 + signedSquares σ τ q := by
    filter_upwards [hβ1, hU.mem_nhds hP0] with q hq hqs
    simp [hgP q hqs, k, hq]
  have hgc' : f' ∘ c.symm =ᶠ[𝓝 (c z)] (fun q ↦ g 0 + signedSquares σ τ q) ∘ L := by
    filter_upwards
        [(hL0 ▸ (hL (c z)).continuousAt.tendsto : Tendsto L (𝓝 (c z)) (𝓝 0)).eventually hev]
      with y hy
    simpa [L, hPe] using hy
  have hqd : ∀ q, HasFDerivAt (fun q ↦ g 0 + signedSquares σ τ q) (signedSquaresForm σ τ q) q :=
    fun q ↦ (hasFDerivAt_signedSquares σ τ q).const_add _
  have hHess : chartHessian (collarModel 1) f' z = chartHessian (collarModel 1) f z := by
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    rw [chartHessian, hgc'.fderiv.fderiv_eq,
      hcomp ((contDiff_const.add (contDiff_signedSquares σ τ)).contDiffAt.of_le
        (WithTop.coe_le_coe.2 le_top)) ((hqd 0).fderiv.trans (map_zero _)),
      show fderiv ℝ (fun q ↦ g 0 + signedSquares σ τ q) = signedSquaresForm σ τ from
        funext fun q ↦ (hqd q).fderiv, ContinuousLinearMap.fderiv, ← he]
    simp
  have hz' : IsNondegenerateCriticalPoint (collarModel 1) f' z := by
    have h2 : ContMDiffAt (collarModel 1) 𝓘(ℝ, ℝ) 2 f' z :=
      hf'.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
    refine ⟨hint, h2, (isCriticalPoint_iff_fderiv_eq_zero hint (h2.mdifferentiableAt (by simp))).2
        ?_,
      fun u hu ↦ hnd u fun v ↦ hHess ▸ hu v⟩
    rw [hgc'.fderiv_eq, ((hL0.symm ▸ hqd 0 : HasFDerivAt (fun q ↦ g 0 + signedSquares σ τ q)
      (signedSquaresForm σ τ 0) (L (c z))).comp (c z) (hL _)).fderiv]
    simp
  have hzK : ∀ y ∈ K, y = z ∨ ¬ IsCriticalPoint (collarModel 1) f y ∧
      ¬ IsCriticalPoint (collarModel 1) f' y := by
    rintro _ ⟨q, hq, rfl⟩
    by_cases hq0 : q = 0
    · exact Or.inl (hq0 ▸ hPz)
    · exact Or.inr (hnc q (hcl hq) hq0)
  have hf'z : f' z = f z := by
    have := hev.self_of_nhds
    rwa [hPz, hg0, show signedSquares σ τ 0 = 0 by simp [signedSquares], add_zero] at this
  have hcrit : ∀ y, IsCriticalPoint (collarModel 1) f' y ↔ IsCriticalPoint (collarModel 1) f y :=
    fun y ↦ by
    by_cases hy : y ∈ K
    · rcases hzK y hy with rfl | ⟨h1, h2⟩
      exacts [iff_of_true hz'.2.2.1 hz, iff_of_false h2 h1]
    · exact isCriticalPoint_congr (hfar y hy)
  refine ⟨f', IsModification.of_compare hf hf'
      (image_subset_iff.2 fun q hq ↦ (hball (hcl hq)).2.1.1)
    hfar hcrit (fun y hy ↦ ?_) (fun t ht y ↦ ?_), ?_, hHess⟩
  · by_cases hyK : y ∈ K
    · rcases hzK y hyK with rfl | ⟨h1, -⟩
      exacts [⟨hz', hf'z⟩, absurd hy h1]
    · exact ⟨(hf.isMorse.2 y hy).congr (hfar y hyK), (hfar y hyK).eq_of_nhds⟩
  · by_cases hyK : y ∈ K
    swap
    · rw [(hfar y hyK).eq_of_nhds]
      exact ⟨Iff.rfl, Iff.rfl⟩
    obtain ⟨q, hq, rfl⟩ := hyK
    obtain ⟨hqs, ⟨⟨-, h1⟩, h2⟩⟩ := hball (hcl hq)
    have hd := hηT t ht
    have h3 : |f' (P q) - f z| < η := by
      rw [hgP q hqs, hg0.symm]
      obtain ⟨hb0, hb1⟩ := hβI q
      calc |g q + k q - g 0| = |(1 - β q) * (g q - g 0) + β q * signedSquares σ τ q| := by
            congr 1; simp only [k]; ring
        _ ≤ (1 - β q) * |g q - g 0| + β q * |signedSquares σ τ q| := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg (sub_nonneg.2 hb1)]
        _ < η := by
            rw [hg0]
            rcases hb0.eq_or_lt with e | e
            · simpa [← e] using h1
            · nlinarith [abs_nonneg (g q - f z), show |g q - f z| < η from h1,
                show |signedSquares σ τ q| < η from h2]
    have h4 : |f (P q) - f z| < η := h1
    obtain ⟨h5, h6⟩ := abs_lt.1 h3
    obtain ⟨h7, h8⟩ := abs_lt.1 h4
    rcases le_or_gt (t - f z) 0 with hts | hts
    · rw [abs_of_nonpos hts] at hd
      exact ⟨iff_of_false (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩
    · rw [abs_of_pos hts] at hd
      exact ⟨iff_of_true (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩
  · obtain ⟨r₀, hr₀, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
    set r' := min r₀ ρ
    have hsub : ball (0 : ℝ × ℝ) r' ⊆ P.source := fun q hq ↦
      (hball (ball_subset_ball (min_le_right _ _) hq)).1
    refine ⟨r', P, σ, τ, lt_min hr₀ hρ, hσ, hτ, hPz, P.injOn.mono hsub,
      fun q ↦ P.isLocalDiffeomorphAt _ _ _ (hsub q.2), fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · exact hQ.of_isPreconnected (convex_ball _ _).isPreconnected
        (fun w hw ↦ (P.contMDiffOn.contMDiffAt (hU.mem_nhds (hsub hw))).of_le (by simp))
        (fun w hw ↦ bijective_differential (P.isLocalDiffeomorphAt _ _ _ (hsub hw)) (by simp))
        (mem_ball_self (lt_min hr₀ hρ)) hq
    · rw [hb q (ball_subset_ball (min_le_left _ _) hq), hf'z, hg0, signedSquares]
      ring

/-- Every adapted Morse function has a standard modification, changed only near the ends and
the critical points, with the same Hessians at the critical points. -/
theorem exists_isStandardMorse_isModification {f : W.carrier → ℝ}
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary)
    {N : Set W.carrier} (hN : IsOpen N) (hin : W.inBoundary ⊆ N) (hout : W.outBoundary ⊆ N)
    (hcN : {z | IsCriticalPoint (collarModel 1) f z} ⊆ N) {T : Set ℝ} (hT : T.Finite)
    (hfT : ∀ z, IsCriticalPoint (collarModel 1) f z → f z ∉ T) :
    ∃ f', IsStandardMorse W f' ∧ IsModification W N T f f' ∧
      ∀ z, IsCriticalPoint (collarModel 1) f z →
        chartHessian (collarModel 1) f' z = chartHessian (collarModel 1) f z := by
  classical
  set C := {z | IsCriticalPoint (collarModel 1) f z}
  have hC : IsClosed C := hf.finite_criticalPoints.isClosed
  have hCb : ∀ {z}, z ∈ C → z ∉ W.inBoundary ∧ z ∉ W.outBoundary := fun {z} hz ↦ by
    have hv := hf.criticalValue_mem_Ioo hz
    rw [← hf.preimage_zero, ← hf.preimage_one]
    exact ⟨hv.1.ne', hv.2.ne⟩
  -- the incoming end, then the outgoing one
  have hclI : IsClosed W.inBoundary := (isCompact_range
    (W.isOpenEmbedding_inCollar.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  have hclO : IsClosed W.outBoundary := (isCompact_range
    (W.isOpenEmbedding_outCollar.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  have hio : ∀ x y, W.inCollar (x, 0) ≠ W.outCollar (y, 0) := fun x y e ↦
    disjoint_left.1 W.disjoint_collars ⟨(x, 0), rfl⟩ ⟨(y, 0), e.symm⟩
  have hpa : ∀ p, f (W.inCollar p) = 0 ↔ p.2 = 0 := fun p ↦ by
    constructor
    · intro h
      obtain ⟨x, hx⟩ : W.inCollar p ∈ W.inBoundary := hf.preimage_zero ▸ h
      rw [← W.isOpenEmbedding_inCollar.injective hx]
    · intro h
      exact (hf.preimage_zero.symm ▸ (⟨p.1, by rw [← h]⟩ : W.inCollar p ∈ W.inBoundary) :
        W.inCollar p ∈ f ⁻¹' {0})
  obtain ⟨f₁, h₁, h₁e⟩ := exists_isModification_eq_coord hf W.isOpenEmbedding_inCollar
    W.isLocalDiffeomorph_inCollar (a := 0) (s := 1) (Or.inl ⟨rfl, rfl⟩) hpa
    ((hN.sdiff hC).sdiff hclO)
    (fun x ↦ ⟨⟨hin ⟨x, rfl⟩, fun h ↦ (hCb h).1 ⟨x, rfl⟩⟩, fun ⟨y, hy⟩ ↦ hio x y hy.symm⟩) hT
  have hpb : ∀ p, f₁ (W.outCollar p) = 1 ↔ p.2 = 0 := fun p ↦ by
    constructor
    · intro h
      obtain ⟨y, hy⟩ : W.outCollar p ∈ W.outBoundary := h₁.adapted.preimage_one ▸ h
      rw [← W.isOpenEmbedding_outCollar.injective hy]
    · intro h
      exact (h₁.adapted.preimage_one.symm ▸ (⟨p.1, by rw [← h]⟩ : W.outCollar p ∈ W.outBoundary) :
        W.outCollar p ∈ f₁ ⁻¹' {1})
  obtain ⟨f₂, h₂, h₂e⟩ := exists_isModification_eq_coord h₁.adapted W.isOpenEmbedding_outCollar
    W.isLocalDiffeomorph_outCollar (a := 1) (s := -1) (Or.inr ⟨rfl, rfl⟩) hpb
    ((hN.sdiff hC).sdiff hclI)
    (fun y ↦ ⟨⟨hout ⟨y, rfl⟩, fun h ↦ (hCb h).2 ⟨y, rfl⟩⟩, fun ⟨x, hx⟩ ↦ hio x y hx⟩) hT
  have h12 : IsModification W N T f f₂ :=
    (h₁.mono fun _ h ↦ h.1.1).trans (h₂.mono fun _ h ↦ h.1.1)
  have hnearC : ∀ z ∈ C, f₂ =ᶠ[𝓝 z] f := fun z hz ↦
    (h₂.eventuallyEq z fun h ↦ h.1.2 hz).trans (h₁.eventuallyEq z fun h ↦ h.1.2 hz)
  have main : ∀ s : Finset W.carrier, (↑s : Set W.carrier) ⊆ C → ∃ f', IsModification W N T f f' ∧
      (∀ z ∈ W.inBoundary ∪ W.outBoundary, f' =ᶠ[𝓝 z] f₂) ∧
      (∀ z ∈ C, z ∉ s → f' =ᶠ[𝓝 z] f) ∧
      ∀ z ∈ s, HasQuadraticCoords W f' z ∧
        chartHessian (collarModel 1) f' z = chartHessian (collarModel 1) f z := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨f₂, h12, fun _ _ ↦ .rfl, fun z hz _ ↦ hnearC z hz, by simp⟩
    | insert a s ha ih =>
      intro hs
      rw [Finset.coe_insert, insert_subset_iff] at hs
      obtain ⟨f', hm, hb, hrest, hdone⟩ := ih hs.2
      have hclosed : IsClosed ((C \ {a}) ∪ (W.inBoundary ∪ W.outBoundary)) :=
        (hf.finite_criticalPoints.subset sdiff_subset).isClosed.union (hclI.union hclO)
      obtain ⟨f'', hm', hq, hH⟩ := exists_isModification_eq_quadratic hm.adapted
        ((hm.isCriticalPoint_iff a).2 hs.1) (hN.sdiff hclosed)
        ⟨hcN hs.1, fun h ↦ h.elim (fun h ↦ h.2 rfl)
          fun h ↦ h.elim (hCb hs.1).1 (hCb hs.1).2⟩ hT
        (by rw [hm.apply_eq hs.1]; exact hfT a hs.1)
      refine ⟨f'', hm.trans (hm'.mono sdiff_subset), fun z hz ↦
        (hm'.eventuallyEq z fun h ↦ h.2 (Or.inr hz)).trans (hb z hz), fun z hz hzs ↦ ?_,
        fun z hz ↦ ?_⟩
      · simp only [Finset.mem_insert, not_or] at hzs
        exact (hm'.eventuallyEq z fun h ↦ h.2 (Or.inl ⟨hz, hzs.1⟩)).trans (hrest z hz hzs.2)
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · refine ⟨hq, hH.trans ?_⟩
          have he : f' ∘ (extChartAt (collarModel 1) z).symm
              =ᶠ[𝓝 (extChartAt (collarModel 1) z z)] f ∘ (extChartAt (collarModel 1) z).symm :=
            (hrest z hs.1 ha).comp_tendsto <| by
              have := (continuousAt_extChartAt_symm (I := collarModel 1) z).tendsto
              rwa [extChartAt_to_inv] at this
          rw [chartHessian, chartHessian, he.fderiv.fderiv_eq]
        · have hne : f'' =ᶠ[𝓝 z] f' :=
            hm'.eventuallyEq z fun h ↦ h.2 (Or.inl ⟨hs.2 hz, fun e ↦ ha (e ▸ hz)⟩)
          refine ⟨(hdone z hz).1.congr hne, ?_⟩
          have he : f'' ∘ (extChartAt (collarModel 1) z).symm
              =ᶠ[𝓝 (extChartAt (collarModel 1) z z)] f' ∘ (extChartAt (collarModel 1) z).symm :=
            hne.comp_tendsto <| by
              have := (continuousAt_extChartAt_symm (I := collarModel 1) z).tendsto
              rwa [extChartAt_to_inv] at this
          rw [← (hdone z hz).2, chartHessian, chartHessian, he.fderiv.fderiv_eq]
  obtain ⟨f', hm, hb, -, hdone⟩ := main hf.finite_criticalPoints.toFinset (by simp [C])
  refine ⟨f', ⟨hm.adapted, fun x ↦ ?_, fun y ↦ ?_, fun {z} hz ↦ ?_⟩, hm, fun z hz ↦
    (hdone z (hf.finite_criticalPoints.mem_toFinset.2 hz)).2⟩
  · have he : f₂ =ᶠ[𝓝 (W.inCollar (x, 0))] f₁ :=
      h₂.eventuallyEq _ fun h ↦ h.2 (show W.inCollar (x, 0) ∈ W.inBoundary from ⟨x, rfl⟩)
    refine (((hb _ (Or.inl ⟨x, rfl⟩)).trans he).comp_tendsto
      W.isOpenEmbedding_inCollar.continuous.continuousAt).trans ((h₁e x).trans ?_)
    exact .of_forall fun p ↦ by simp
  · refine ((hb _ (Or.inr ⟨y, rfl⟩)).comp_tendsto
      W.isOpenEmbedding_outCollar.continuous.continuousAt).trans ((h₂e y).trans ?_)
    exact .of_forall fun p ↦ by ring
  · exact (hdone z (hf.finite_criticalPoints.mem_toFinset.2 ((hm.isCriticalPoint_iff z).1 hz))).1

/-- Every surface bordism has a standard Morse function. -/
theorem exists_isStandardMorse (W : Bordism X Y) : ∃ f, IsStandardMorse W f := by
  obtain ⟨f, hf, -⟩ := W.exists_isAdaptedMorseFunction_eq_collar
  obtain ⟨f', hf', -⟩ := exists_isStandardMorse_isModification hf isOpen_univ (subset_univ _)
    (subset_univ _) (subset_univ _) finite_empty fun _ _ ↦ notMem_empty _
  exact ⟨f', hf'⟩

end Bordism

end Canon
