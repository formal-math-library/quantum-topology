/-
Homeomorphisms of the Riemann sphere carrying two standard rows of holes into one.
-/
import Canon.Lemmas.Bordism.StereographicRotation
import Canon.Lemmas.BordismPresentation.GenusZero.AxialMap
import Canon.Lemmas.Topology.PlanarLocalDegree

/-!
# Two rows of holes as blocks of one row

In the standard row with `n + 2` holes the circle of radius `2` about `2 n + 1` surrounds the last
two holes.  Its outside is the standard row with `n + 1` holes, the circle being the last hole,
by an axial homeomorphism of the plane.  Its inside is the standard row with three holes, the
circle being the hole about the origin, by `z ↦ 2 n + 1 - 1 / z` between axial homeomorphisms:
near each hole a twist by a disc automorphism first makes the Möbius map affine on it.

## Main definitions

* `BordismPresentation.ModularFunctor.discShift s`: the disc automorphism `u ↦ (u + s) / (1 + s u)`.
* `BordismPresentation.ModularFunctor.shiftTwist s`: its extension to the plane.

## Main results

* `BordismPresentation.ModularFunctor.exists_outerBlock`.
* `BordismPresentation.ModularFunctor.exists_innerBlock`.
-/

open scoped ComplexConjugate Topology
open Metric Set Filter BordismB Surface

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The automorphism `u ↦ (u + s) / (1 + s u)` of the closed unit disc. -/
def discShift (s : ℝ) (u : ℂ) : ℂ :=
  (u + s) / (1 + s * u)

theorem one_add_mul_ne_zero {s : ℝ} (hs : |s| < 1) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    1 + (s : ℂ) * u ≠ 0 := fun h => by
  have : ‖(s : ℂ) * u‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
  nlinarith [abs_nonneg s, norm_nonneg u]

theorem norm_discShift_le {s : ℝ} (hs : |s| < 1) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖discShift s u‖ ≤ 1 := by
  rw [discShift, norm_div, div_le_one (norm_pos_iff.2 (one_add_mul_ne_zero hs hu)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  have h1 : Complex.normSq u ≤ 1 := by
    rw [← Complex.sq_norm]; nlinarith [norm_nonneg u]
  have h2 : s ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg s]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im] at h1 ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

theorem norm_discShift_eq {s : ℝ} (hs : |s| < 1) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖discShift s u‖ = 1 := by
  rw [discShift, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (one_add_mul_ne_zero hs hu.le)),
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  have h1 : Complex.normSq u = 1 := by rw [← Complex.sq_norm, hu, one_pow]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im] at h1 ⊢
  linear_combination (1 - s * s) * h1

theorem discShift_neg {s : ℝ} (hs : |s| < 1) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    discShift (-s) (discShift s u) = u := by
  have h1 := one_add_mul_ne_zero hs hu
  have h2 := one_add_mul_ne_zero (s := -s) (by rwa [abs_neg]) (norm_discShift_le hs hu)
  simp only [discShift, Complex.ofReal_neg] at h2 ⊢
  rw [div_eq_iff h2]
  linear_combination div_mul_cancel₀ (u + s) h1

theorem sign_im_discShift {s : ℝ} (hs : |s| < 1) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    SignType.sign (discShift s u).im = SignType.sign u.im := by
  have h : (discShift s u).im = (1 - s ^ 2) / Complex.normSq (1 + s * u) * u.im := by
    simp [discShift, Complex.div_im]
    ring
  have h2 : 0 < 1 - s ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg s]
  rw [h, sign_mul, sign_pos (div_pos h2 (Complex.normSq_pos.2 (one_add_mul_ne_zero hs hu))),
    one_mul]

/-- The map which is the disc automorphism with the parameter `s` on the unit disc, keeps the
radius outside and rests from the radius `3 / 2` on. -/
def shiftFun (s : ℝ) (z : ℂ) : ℂ :=
  (max 1 ‖z‖ : ℝ) * discShift (s * Planar.profile 1 (3 / 2) ‖z‖) (z / (max 1 ‖z‖ : ℝ))

theorem profile_mem_Icc (x : ℝ) : Planar.profile 1 (3 / 2) x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem abs_shift_lt {s : ℝ} (hs : |s| < 1) (x : ℝ) :
    |s * Planar.profile 1 (3 / 2) x| < 1 := by
  rw [abs_mul, abs_of_nonneg (profile_mem_Icc x).1]
  exact (mul_le_of_le_one_right (abs_nonneg s) (profile_mem_Icc x).2).trans_lt hs

theorem norm_div_max_le (z : ℂ) : ‖z / ((max 1 ‖z‖ : ℝ) : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
    div_le_one (zero_lt_one.trans_le (le_max_left _ _))]
  exact le_max_right _ _

theorem shiftFun_of_le {s : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1) : shiftFun s z = discShift s z := by
  rw [shiftFun, max_eq_left hz, Planar.profile_eq_one (by norm_num) hz]
  simp

theorem norm_shiftFun {s : ℝ} (hs : |s| < 1) {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖shiftFun s z‖ = ‖z‖ := by
  have h0 : 0 < ‖z‖ := zero_lt_one.trans_le hz
  rw [shiftFun, max_eq_right hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le,
    norm_discShift_eq (abs_shift_lt hs _) ?_, mul_one]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, div_self h0.ne']

theorem shiftFun_of_ge {s : ℝ} {z : ℂ} (hz : 3 / 2 ≤ ‖z‖) : shiftFun s z = z := by
  rw [shiftFun, Planar.profile_eq_zero (by norm_num) hz, max_eq_right (le_trans (by norm_num) hz)]
  simp only [discShift, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, div_one]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (by linarith))

theorem shiftFun_neg {s : ℝ} (hs : |s| < 1) (z : ℂ) : shiftFun (-s) (shiftFun s z) = z := by
  rcases le_total ‖z‖ 1 with h | h
  · rw [shiftFun_of_le h, shiftFun_of_le (norm_discShift_le hs h), discShift_neg hs h]
  · have h0 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    rw [shiftFun, norm_shiftFun hs h, shiftFun, max_eq_right h, neg_mul, mul_div_cancel_left₀ _ h0,
      discShift_neg (abs_shift_lt hs _) (by simpa [max_eq_right h] using norm_div_max_le z)]
    exact mul_div_cancel₀ _ h0

theorem continuous_shiftFun {s : ℝ} (hs : |s| < 1) : Continuous (shiftFun s) := by
  have := Planar.continuous_profile 1 (3 / 2)
  have hm : Continuous fun z : ℂ => ((max 1 ‖z‖ : ℝ) : ℂ) := by fun_prop
  have hu : Continuous fun z : ℂ => z / ((max 1 ‖z‖ : ℝ) : ℂ) :=
    continuous_id.div₀ hm fun z =>
      Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (le_max_left _ _)).ne'
  refine hm.mul ?_
  unfold discShift
  refine Continuous.div₀ (hu.add (by fun_prop)) (continuous_const.add (Continuous.mul
    (by fun_prop) hu)) fun z => one_add_mul_ne_zero (abs_shift_lt hs _) (norm_div_max_le z)

/-- The extension of the disc automorphism to a homeomorphism of the plane. -/
def shiftTwist (s : ℝ) (hs : |s| < 1) : ℂ ≃ₜ ℂ where
  toFun := shiftFun s
  invFun := shiftFun (-s)
  left_inv := shiftFun_neg hs
  right_inv z := by simpa using shiftFun_neg (s := -s) (by rwa [abs_neg]) z
  continuous_toFun := continuous_shiftFun hs
  continuous_invFun := continuous_shiftFun (by rwa [abs_neg])

theorem isAxial_shiftTwist {s : ℝ} (hs : |s| < 1) : IsAxial (shiftTwist s hs) := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have h : IsOrientationPreservingAt (shiftTwist s hs) 3 := by
      refine (isOrientationPreservingAt_id 3).congr ?_
      filter_upwards [ball_mem_nhds (3 : ℂ) one_pos] with w hw
      show w = shiftFun s w
      refine (shiftFun_of_ge ?_).symm
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hw
      have := norm_sub_norm_le (3 : ℂ) w
      rw [Complex.norm_ofNat] at this
      linarith
    exact LocalDegree.isOrientationPreservingAt_of_isPreconnected
      (by rw [Complex.finrank_real_complex]) isOpen_univ
      (shiftTwist s hs).continuous.continuousOn (shiftTwist s hs).injective.injOn
      isPreconnected_univ Subset.rfl (mem_univ _) (mem_univ z) h
  · have hm : 0 < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
    show SignType.sign (shiftFun s z).im = _
    rw [shiftFun, Complex.im_ofReal_mul, sign_mul, sign_pos hm, one_mul,
      sign_im_discShift (abs_shift_lt hs _) (norm_div_max_le z), Complex.div_ofReal_im,
      div_eq_mul_inv, sign_mul, sign_pos (inv_pos.2 hm), mul_one]
  · show shiftFun s (conj z) = conj (shiftFun s z)
    simp [shiftFun, discShift]

/-- **The outside of the circle about the last two holes is the row with one hole fewer.** -/
theorem exists_outerBlock (n : ℕ) : ∃ T : ℂ ≃ₜ ℂ, IsAxial T ∧
    (∀ i < n, ∀ z : ℂ, ‖z - 2 * i‖ ≤ 1 / 2 → T z = z) ∧
    ∀ z : ℂ, ‖z - 2 * n‖ ≤ 1 / 2 → T z = 2 * n + 1 + 4 * (z - 2 * n) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  let c' : Fin (n + 1) → ℝ := fun i => if (i : ℕ) = n then 2 * n + 1 else 2 * i
  let ρ' : Fin (n + 1) → ℝ := fun i => if (i : ℕ) = n then 2 else 1 / 2
  have hle : ∀ i : Fin (n + 1), ((i : ℕ) : ℝ) ≤ n := fun i => by
    exact_mod_cast Nat.lt_succ_iff.1 i.2
  have hlt : ∀ {i j : Fin (n + 1)}, i < j → ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := fun h => by
    exact_mod_cast h
  have h : IsRow 0 (2 * n + 5) (fun i : Fin (n + 1) => (2 * i : ℝ)) fun _ => 1 / 2 :=
    ⟨by linarith, fun _ => by norm_num,
      fun i => by linarith [((i : ℕ).cast_nonneg : (0 : ℝ) ≤ (i : ℕ))],
      fun i => by linarith [hle i], fun i j hij => by linarith [hlt hij]⟩
  have h' : IsRow 0 (2 * n + 5) c' ρ' := by
    refine ⟨by linarith, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · simp only [ρ']; split_ifs <;> norm_num
    · simp only [c', ρ']
      split_ifs <;> linarith [((i : ℕ).cast_nonneg : (0 : ℝ) ≤ (i : ℕ))]
    · simp only [c', ρ']; split_ifs <;> linarith [hle i]
    · have hi : (i : ℕ) ≠ n := fun e => absurd (Fin.lt_def.1 hij) (by omega)
      have := hlt hij
      simp only [c', ρ', if_neg hi]
      split_ifs with hj
      · rw [hj] at this
        linarith
      · linarith
  obtain ⟨T, hT, -, hh⟩ := exists_axial_map h h'
  refine ⟨T, hT, fun i hi z hz => ?_, fun z hz => ?_⟩
  · rw [hh ⟨i, Nat.lt_succ_of_lt hi⟩ z (by simpa using hz)]
    simp [c', ρ', hi.ne]
  · rw [hh (Fin.last n) z (by simpa using hz)]
    simp [c', ρ']
    norm_num

/-- **The inside of the circle about the last two holes is the row with three holes**, the circle
being its first hole. -/
theorem exists_innerBlock (n : ℕ) : ∃ Φ : OnePoint ℂ ≃ₜ OnePoint ℂ,
    (∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 2 → Φ z = (2 * n + 1 - 1 / z : ℂ)) ∧
    Φ ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty ∧
    (∀ z : ℂ, ‖z - 2‖ ≤ 1 / 2 ∨ ‖z - 4‖ ≤ 1 / 2 → Φ z = (z + (2 * n - 2) : ℂ)) ∧
    (∀ z w : ℂ, Φ z = w → SignType.sign w.im = SignType.sign z.im) ∧
    (∃ x : ℝ, Φ OnePoint.infty = ((x : ℂ) : OnePoint ℂ)) ∧
    ∃ (z₀ : ℂ) (g : ℂ → ℂ), IsOrientationPreservingAt g z₀ ∧
      ∀ᶠ z : ℂ in 𝓝 z₀, Φ z = (g z : OnePoint ℂ) := by
  set c : ℝ := 2 * n + 1 with hc
  -- the twist about a hole
  have twist : ∀ (a : ℝ) (s : ℝ), |s| < 1 → ∃ U : ℂ ≃ₜ ℂ, IsAxial U ∧
      (∀ z : ℂ, 3 / 4 ≤ ‖z - a‖ → U z = z) ∧
      ∀ z : ℂ, ‖z - a‖ ≤ 1 / 2 → U z = a + discShift s (2 * (z - a)) / 2 ∧ ‖U z - a‖ ≤ 1 / 2 := by
    intro a s hs
    let L := axialAffine (1 / 2) a (by norm_num)
    have hL : ∀ z, L.symm z = 2 * (z - a) := fun z => by
      rw [Homeomorph.symm_apply_eq, axialAffine_apply]
      push_cast
      ring
    refine ⟨L.symm.trans ((shiftTwist s hs).trans L),
      (isAxial_axialAffine _).symm.trans ((isAxial_shiftTwist hs).trans (isAxial_axialAffine _)),
      fun z hz => ?_, fun z hz => ?_⟩
    · show L (shiftFun s (L.symm z)) = z
      rw [hL, shiftFun_of_ge (by rw [norm_mul, Complex.norm_ofNat]; linarith), ← hL,
        Homeomorph.apply_symm_apply]
    · have h1 : ‖2 * (z - a)‖ ≤ 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
      have e : (L.symm.trans ((shiftTwist s hs).trans L)) z =
          a + discShift s (2 * (z - a)) / 2 := by
        show L (shiftFun s (L.symm z)) = _
        rw [hL, shiftFun_of_le h1, axialAffine_apply]
        push_cast
        ring
      refine ⟨e, ?_⟩
      rw [e, add_sub_cancel_left, norm_div, Complex.norm_ofNat]
      linarith [norm_discShift_le hs h1]
  obtain ⟨U₂, hU₂, hU₂0, hU₂1⟩ := twist 2 (-1 / 4) (by norm_num [abs_lt])
  obtain ⟨U₄, hU₄, hU₄0, hU₄1⟩ := twist 4 (-1 / 8) (by norm_num [abs_lt])
  have far : ∀ {a b : ℝ} {z : ℂ}, ‖z - a‖ ≤ 1 / 2 → 5 / 4 ≤ |b - a| → 3 / 4 ≤ ‖z - b‖ := by
    intro a b z hz hab
    have := norm_sub_le_norm_sub_add_norm_sub (b : ℂ) z a
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev (b : ℂ) z] at this
    linarith
  set U := U₂.trans U₄ with hU
  have hU0 : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → U z = z := fun z hz => by
    have h0 : ‖z - (0 : ℝ)‖ ≤ 1 / 2 := by simpa using hz
    rw [hU, Homeomorph.trans_apply, hU₂0 z (far h0 (by norm_num)),
      hU₄0 z (far h0 (by norm_num))]
  have hU2 : ∀ z : ℂ, ‖z - 2‖ ≤ 1 / 2 → U z = 2 + discShift (-1 / 4) (2 * (z - 2)) / 2 := by
    intro z hz
    obtain ⟨e, he⟩ := hU₂1 z (by simpa using hz)
    rw [hU, Homeomorph.trans_apply, hU₄0 _ (far he (by norm_num)), e]
    simp
  have hU4 : ∀ z : ℂ, ‖z - 4‖ ≤ 1 / 2 → U z = 4 + discShift (-1 / 8) (2 * (z - 4)) / 2 := by
    intro z hz
    obtain ⟨e, -⟩ := hU₄1 z (by simpa using hz)
    rw [hU, Homeomorph.trans_apply, hU₂0 z (far (a := 4) (by simpa using hz) (by norm_num)), e]
    simp
  -- the row in the inside and the standard one
  have hrow : IsRow c 2 ![c - 8 / 15, c - 16 / 63] ![2 / 15, 2 / 63] := by
    refine ⟨two_pos, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩ <;> fin_cases i
    all_goals try fin_cases j
    all_goals first
      | exact absurd hij (by decide)
      | (norm_num; done)
      | (simp; linarith)
  have hrow' : IsRow c 2 ![(2 * n : ℝ), 2 * n + 2] ![(1 : ℝ) / 2, 1 / 2] := by
    refine ⟨two_pos, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩ <;> fin_cases i
    all_goals try fin_cases j
    all_goals first
      | exact absurd hij (by decide)
      | (norm_num [hc]; done)
      | (simp [hc]; linarith)
  obtain ⟨T, hT, hTout, hThole⟩ := exists_axial_map hrow hrow'
  let J : OnePoint ℂ ≃ₜ OnePoint ℂ := (StereoSphere.model.trans
    ((StereoSphere.negate.trans StereoSphere.invert).trans StereoSphere.model.symm)).trans
      (Homeomorph.addLeft (c : ℂ)).onePointCongr
  have hJ : ∀ z : ℂ, z ≠ 0 → J z = ((c : ℂ) - 1 / z : ℂ) := fun z hz => by
    show (Homeomorph.addLeft (c : ℂ)).onePointCongr (StereoSphere.model.symm
      (StereoSphere.invert (StereoSphere.negate (StereoSphere.model z)))) = _
    rw [StereoSphere.negate_model, StereoSphere.invert_model (neg_ne_zero.2 hz),
      Homeomorph.symm_apply_apply, Homeomorph.onePointCongr_apply, OnePoint.map_some]
    exact congrArg _ (show (c : ℂ) + (-z)⁻¹ = c - 1 / z by rw [inv_neg, one_div]; ring)
  let Φ : OnePoint ℂ ≃ₜ OnePoint ℂ := U.onePointCongr.trans (J.trans T.onePointCongr)
  have hΦ : ∀ z : ℂ, U z ≠ 0 → Φ z = (T (c - 1 / U z) : OnePoint ℂ) := fun z hz => by
    show T.onePointCongr (J (U z : OnePoint ℂ)) = _
    rw [hJ _ hz]
    rfl
  refine ⟨Φ, fun z hz0 hz => ?_, ?_, fun z hz => ?_, fun z w h => ?_, ?_, 6,
    fun z => T (c - 1 / z), ?_, ?_⟩
  · rw [hΦ z (by rw [hU0 z hz]; exact hz0), hU0 z hz, hTout _ ?_]
    · refine congrArg _ ?_
      rw [hc]
      push_cast
      ring
    · rw [show (c : ℂ) - 1 / z - (c : ℝ) = -(1 / z) by ring, norm_neg, norm_div, norm_one,
        le_div_iff₀ (norm_pos_iff.2 hz0)]
      linarith
  · show T.onePointCongr (J (U 0 : OnePoint ℂ)) = _
    rw [hU0 0 (by simp)]
    show T.onePointCongr ((Homeomorph.addLeft (c : ℂ)).onePointCongr (StereoSphere.model.symm
      (StereoSphere.invert (StereoSphere.negate (StereoSphere.model ((0 : ℂ) : OnePoint ℂ)))))) = _
    rw [StereoSphere.negate_model, neg_zero, StereoSphere.invert_model_zero,
      Homeomorph.symm_apply_apply]
    rfl
  · rcases hz with hz | hz
    · set u : ℂ := 2 * (z - 2) with hu
      have h1 : ‖u‖ ≤ 1 := by rw [hu, norm_mul, Complex.norm_ofNat]; linarith
      have h4 : (4 : ℂ) - u ≠ 0 := fun e => by
        rw [← sub_eq_zero.1 e, Complex.norm_ofNat] at h1
        norm_num at h1
      have e : U z = 15 / 2 / (4 - u) := by
        rw [hU2 z hz, ← hu, discShift, eq_div_iff h4]
        push_cast
        rw [show 1 + (-1 / 4 : ℂ) * u = (4 - u) / 4 by ring]
        field_simp
        ring
      rw [hΦ z (by rw [e]; exact div_ne_zero (by norm_num) h4), e,
        show (c : ℂ) - 1 / (15 / 2 / (4 - u)) = ((c - 8 / 15 : ℝ) : ℂ) + (2 / 15 : ℝ) * u by
          rw [one_div_div]; push_cast; ring]
      refine congrArg _ ((hThole 0 _ ?_).trans ?_)
      · simp only [Matrix.cons_val_zero, add_sub_cancel_left, norm_mul, Complex.norm_real]
        rw [Real.norm_of_nonneg (by norm_num)]
        linarith
      · simp only [Matrix.cons_val_zero, add_sub_cancel_left, hu]
        push_cast
        ring
    · set u : ℂ := 2 * (z - 4) with hu
      have h1 : ‖u‖ ≤ 1 := by rw [hu, norm_mul, Complex.norm_ofNat]; linarith
      have h8 : (8 : ℂ) - u ≠ 0 := fun e => by
        rw [← sub_eq_zero.1 e, Complex.norm_ofNat] at h1
        norm_num at h1
      have e : U z = 63 / 2 / (8 - u) := by
        rw [hU4 z hz, ← hu, discShift, eq_div_iff h8]
        push_cast
        rw [show 1 + (-1 / 8 : ℂ) * u = (8 - u) / 8 by ring]
        field_simp
        ring
      rw [hΦ z (by rw [e]; exact div_ne_zero (by norm_num) h8), e,
        show (c : ℂ) - 1 / (63 / 2 / (8 - u)) = ((c - 16 / 63 : ℝ) : ℂ) + (2 / 63 : ℝ) * u by
          rw [one_div_div]; push_cast; ring]
      refine congrArg _ ((hThole 1 _ ?_).trans ?_)
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, add_sub_cancel_left, norm_mul,
          Complex.norm_real]
        rw [Real.norm_of_nonneg (by norm_num)]
        linarith
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, add_sub_cancel_left, hu]
        push_cast
        ring
  · have hz : U z ≠ 0 := fun e => by
      have : Φ z = OnePoint.infty := by
        show T.onePointCongr (J (U z : OnePoint ℂ)) = _
        rw [e]
        show T.onePointCongr ((Homeomorph.addLeft (c : ℂ)).onePointCongr
          (StereoSphere.model.symm (StereoSphere.invert (StereoSphere.negate
            (StereoSphere.model ((0 : ℂ) : OnePoint ℂ)))))) = _
        rw [StereoSphere.negate_model, neg_zero, StereoSphere.invert_model_zero,
          Homeomorph.symm_apply_apply]
        rfl
      exact OnePoint.coe_ne_infty w (h.symm.trans this)
    rw [hΦ z hz, OnePoint.coe_eq_coe] at h
    rw [← h, hT.sign_im, show ((c : ℂ) - 1 / U z).im = (U z).im / Complex.normSq (U z) by
        simp [Complex.inv_im, neg_div], div_eq_mul_inv, sign_mul,
      sign_pos (inv_pos.2 (Complex.normSq_pos.2 hz)), mul_one, (hU₂.trans hU₄).sign_im]
  · refine ⟨(T c).re, ?_⟩
    show T.onePointCongr ((Homeomorph.addLeft (c : ℂ)).onePointCongr (StereoSphere.model.symm
      (StereoSphere.invert (StereoSphere.negate (StereoSphere.model OnePoint.infty))))) = _
    rw [StereoSphere.negate_model_infty, StereoSphere.invert_model_infty,
      Homeomorph.symm_apply_apply]
    show ((T ((c : ℂ) + 0) : ℂ) : OnePoint ℂ) = _
    rw [add_zero]
    refine congrArg _ ?_
    refine Complex.ext rfl ?_
    have := hT.sign_im (c : ℂ)
    simp only [Complex.ofReal_im, sign_zero] at this
    rw [sign_eq_zero_iff.1 this, Complex.ofReal_im]
  · refine (hT.orientation _).comp (Complex.isOrientationPreservingAt_of_hasDerivAt
      (c := 1 / (6 : ℂ) ^ 2) ?_ (by norm_num) ?_)
    · simpa [one_div] using ((hasDerivAt_inv (by norm_num : (6 : ℂ) ≠ 0)).const_sub (c : ℂ))
    · filter_upwards [isOpen_ne.mem_nhds (show (6 : ℂ) ≠ 0 by norm_num)] with y hy
      exact continuousAt_const.sub (continuousAt_const.div₀ continuousAt_id hy)
  · filter_upwards [closedBall_mem_nhds (6 : ℂ) (one_pos)] with z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h6 : ∀ a : ℝ, a ≤ 4 → 0 ≤ a → 3 / 4 ≤ ‖z - a‖ := fun a ha _ => by
      have := norm_sub_le_norm_sub_add_norm_sub (6 : ℂ) z a
      rw [norm_sub_rev (6 : ℂ) z, show (6 : ℂ) - a = ((6 - a : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
      linarith
    have e : U z = z := by
      rw [hU, Homeomorph.trans_apply, hU₂0 z (h6 2 (by norm_num) (by norm_num)),
        hU₄0 z (h6 4 le_rfl (by norm_num))]
    have hz0 : z ≠ 0 := fun e0 => by
      rw [e0] at hz
      norm_num at hz
    rw [hΦ z (by rwa [e]), e]

end BordismPresentation.ModularFunctor

end
