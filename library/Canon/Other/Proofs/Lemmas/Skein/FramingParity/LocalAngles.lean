import Canon.Other.Proofs.Lemmas.Skein.FramingParity.ModelTangency

/-!
# Directions of the strands of the local models

The directions, as angles in the horizontal plane, of the two strands of the crossing, of the arcs
of both smoothings and of the trivial circle.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology Real

namespace Canon.Skein.FrameParity

lemma hasDerivAt_coord {u : ℝ → E3} {d : E3} {t : ℝ} (h : HasDerivAt u d t) (k : Fin 3) :
    HasDerivAt (fun s => u s k) (d k) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := u t)).comp_hasDerivAt t h

/-- A coordinate that is constant along a curve has derivative zero. -/
lemma coord_eq_zero {u : ℝ → E3} {d : E3} {t₀ : ℝ} (h : HasDerivAt u d t₀) (k : Fin 3) {a : ℝ}
    (hk : ∀ᶠ t in 𝓝 t₀, u t k = a) : d k = 0 :=
  (hasDerivAt_coord h k).unique ((hasDerivAt_const t₀ a).congr_of_eventuallyEq hk)

theorem hasTangency_overArc : HasTangency overArc (ContinuousMap.const ℝ 0) :=
  fun u t₀ s d hu hmem _ => ⟨d 0, d 2, eq_smul_direction_add (by simp)
    (by simpa using coord_eq_zero hu 1 (a := 0) (hmem.mono fun t ⟨w, hw⟩ => by
      rw [← hw]; simp [overArc]))⟩

theorem hasTangency_underArc : HasTangency underArc (ContinuousMap.const ℝ (π / 2)) :=
  fun u t₀ s d hu hmem _ => ⟨d 1, d 2, eq_smul_direction_add
    (by simpa using coord_eq_zero hu 0 (a := 0) (hmem.mono fun t ⟨w, hw⟩ => by
      rw [← hw]; simp [underArc]))
    (by simp)⟩

lemma deriv_smoothingWidth_one : deriv smoothingWidth 1 = 1 := by
  refine ((hasDerivAt_id (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with w hw
  rw [smoothingWidth, bend_eq_zero (by nlinarith), mul_zero, add_zero,
    Real.sqrt_sq (by linarith), id]

lemma deriv_smoothingWidth_neg_one : deriv smoothingWidth (-1) = -1 := by
  refine ((hasDerivAt_id (-1 : ℝ)).neg.congr_of_eventuallyEq ?_).deriv
  filter_upwards [gt_mem_nhds (show (-1 : ℝ) < -(1 / 2) by norm_num)] with w hw
  rw [smoothingWidth, bend_eq_zero (by nlinarith), mul_zero, add_zero, ← neg_sq,
    Real.sqrt_sq (by linarith)]
  rfl

/-- The direction of an arc of the A-smoothing. -/
def smoothingAngle (σ : ℝ) : C(ℝ, ℝ) :=
  ⟨fun s => π / 4 - Real.arctan (σ * deriv smoothingWidth (2 * s - 1)), by
    have := contDiff_smoothingWidth.continuous_deriv (by simp)
    fun_prop⟩

lemma smoothingAngle_zero (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    smoothingAngle σ 0 = if σ = 1 then π / 2 else 0 := by
  have h : (2 : ℝ) * 0 - 1 = -1 := by norm_num
  rcases hσ with rfl | rfl <;>
    norm_num [smoothingAngle, h, deriv_smoothingWidth_neg_one, Real.arctan_neg, Real.arctan_one]
  all_goals ring

lemma smoothingAngle_one (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    smoothingAngle σ 1 = if σ = 1 then 0 else π / 2 := by
  have h : (2 : ℝ) * 1 - 1 = 1 := by norm_num
  rcases hσ with rfl | rfl <;>
    norm_num [smoothingAngle, h, deriv_smoothingWidth_one, Real.arctan_neg, Real.arctan_one]
  all_goals ring

theorem hasTangency_smoothingArc (σ : ℝ) : HasTangency (smoothingArc σ) (smoothingAngle σ) := by
  intro u t₀ s d hu hmem hs
  set w₀ := 2 * s - 1 with hw₀
  set k := σ * deriv smoothingWidth w₀
  have hsum : u t₀ 0 + u t₀ 1 = w₀ := by rw [hs]; simp [smoothingArc, hw₀]; ring
  have hrel : ∀ᶠ t in 𝓝 t₀, u t 0 - u t 1 = σ * smoothingWidth (u t 0 + u t 1) :=
    hmem.mono fun t ⟨v, hv⟩ => by
      rw [← hv]
      simp only [smoothingArc, ContinuousMap.coe_mk, modelPoint_zero, modelPoint_one]
      ring_nf
  have hW : HasDerivAt smoothingWidth (deriv smoothingWidth w₀) (u t₀ 0 + u t₀ 1) :=
    hsum.symm ▸ ((contDiff_smoothingWidth.differentiable (by simp)) w₀).hasDerivAt
  have hd : d 0 - d 1 = σ * (deriv smoothingWidth w₀ * (d 0 + d 1)) :=
    ((hasDerivAt_coord hu 0).sub (hasDerivAt_coord hu 1)).unique
      (((HasDerivAt.comp (h₂ := smoothingWidth) t₀ hW
        ((hasDerivAt_coord hu 0).add (hasDerivAt_coord hu 1))).const_mul σ
        ).congr_of_eventuallyEq (hrel.mono fun t ht => ht))
  have hsq : Real.sqrt (1 + k ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hang : smoothingAngle σ s = π / 4 - Real.arctan k := rfl
  refine ⟨(d 0 + d 1) * Real.sqrt (1 + k ^ 2) * (Real.sqrt 2 / 2), d 2,
    eq_smul_direction_add ?_ ?_⟩
  · rw [hang, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_arctan,
      Real.sin_arctan]
    field_simp
    linear_combination 2 * hd - (d 0 + d 1) * (1 + k) * h2
  · rw [hang, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_arctan,
      Real.sin_arctan]
    field_simp
    linear_combination -2 * hd - (d 0 + d 1) * (1 - k) * h2

lemma flipSecond_flipSecond (p : E3) : flipSecond (flipSecond p) = p :=
  ((eq_modelPoint_iff (p := p)).2 ⟨rfl, (neg_neg _).symm, rfl⟩).symm

/-- The reflected arc has the opposite direction. -/
theorem HasTangency.flipSecond {α : C(ℝ, E3)} {ϑ : C(ℝ, ℝ)} (h : HasTangency α ϑ) :
    HasTangency (Skein.flipSecond.comp α) (-ϑ : C(ℝ, ℝ)) := by
  intro u t₀ s d hu hmem hs
  let r : E3 → E3 := fun p => p - (2 * p 1) • EuclideanSpace.single 1 (1 : ℝ)
  have hr : ∀ p, r p = Skein.flipSecond p := fun p => by
    refine (eq_modelPoint_iff (p := r p)).2 ⟨?_, ?_, ?_⟩ <;> simp [r]; ring
  have hd : HasDerivAt (fun t => r (u t)) (r d) t₀ :=
    hu.sub (((hasDerivAt_coord hu 1).const_mul 2).smul_const _)
  obtain ⟨c, e, he⟩ := h (fun t => r (u t)) t₀ s (r d) hd
    (hmem.mono fun t ⟨w, hw⟩ => ⟨w, by rw [hr, ← hw]; exact (flipSecond_flipSecond _).symm⟩)
    (by rw [hr, hs]; exact flipSecond_flipSecond _)
  have h0 := congrArg (fun p : E3 => p 0) he
  have h1 := congrArg (fun p : E3 => p 1) he
  simp [r, direction, vertical] at h0 h1
  exact ⟨c, d 2, eq_smul_direction_add (by simpa using h0) (by
    rw [ContinuousMap.neg_apply, Real.sin_neg]; linarith)⟩

/-- The round circle of the trivial knot. -/
def circlePoint : C(ℝ, E3) :=
  ⟨fun θ => modelPoint (Real.cos θ / 2) (Real.sin θ / 2) 0, by fun_prop⟩

lemma range_circlePoint : range circlePoint = unknotModel := by
  refine subset_antisymm ?_ fun p ⟨h, h2⟩ => ?_
  · rintro _ ⟨θ, rfl⟩
    refine ⟨?_, rfl⟩
    show (Real.cos θ / 2) ^ 2 + (Real.sin θ / 2) ^ 2 = 1 / 4
    linarith [Real.sin_sq_add_cos_sq θ]
  · let z : ℂ := ⟨2 * p 0, 2 * p 1⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, show 2 * p 0 * (2 * p 0) + 2 * p 1 * (2 * p 1) = 1 by
        linarith, Real.sqrt_one]
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
    exact ⟨z.arg, (eq_modelPoint_iff (p := p).2
      ⟨by rw [Complex.cos_arg hz0, hz]; simp [z],
        by rw [Complex.sin_arg, hz]; simp [z], h2⟩).symm⟩

theorem hasTangency_circlePoint :
    HasTangency circlePoint (⟨fun θ => θ + π / 2, by fun_prop⟩ : C(ℝ, ℝ)) := by
  intro u t₀ s d hu hmem hs
  have h2 : d 2 = 0 := coord_eq_zero hu 2 (a := 0) (hmem.mono fun t ⟨w, hw⟩ => by
    rw [← hw]; simp [circlePoint])
  have hrel : ∀ᶠ t in 𝓝 t₀, u t 0 * u t 0 + u t 1 * u t 1 = 1 / 4 :=
    hmem.mono fun t ⟨w, hw⟩ => by
      rw [← hw]
      simp [circlePoint]
      linarith [Real.sin_sq_add_cos_sq w]
  have hd := (((hasDerivAt_coord hu 0).mul (hasDerivAt_coord hu 0)).add
    ((hasDerivAt_coord hu 1).mul (hasDerivAt_coord hu 1))).unique
      ((hasDerivAt_const t₀ (1 / 4 : ℝ)).congr_of_eventuallyEq hrel)
  rw [hs] at hd
  simp [circlePoint] at hd
  refine ⟨-Real.sin s * d 0 + Real.cos s * d 1, d 2, eq_smul_direction_add ?_ ?_⟩
  · show d 0 = _ * Real.cos (s + π / 2)
    rw [Real.cos_add_pi_div_two]
    linear_combination Real.cos s * hd - d 0 * Real.sin_sq_add_cos_sq s
  · show d 1 = _ * Real.sin (s + π / 2)
    rw [Real.sin_add_pi_div_two]
    linear_combination Real.sin s * hd - d 1 * Real.sin_sq_add_cos_sq s

end Canon.Skein.FrameParity

end
