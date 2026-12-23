/-
Homeomorphisms of the sphere which keep both halves and are the identity near marks of the
equator are isotopic to the identity.
-/
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.Topology.SphereMappingClass.Extension
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Chart

/-!
# Homeomorphisms of the sphere keeping both halves

Let a homeomorphism of the sphere keep both halves about the equator and be the identity near a
nonempty set of points of the equator.  With one of these points at infinity it is a
homeomorphism of the plane with compact support keeping both half-planes.  Moving the line
linearly back makes it the identity on the line, and then each half is shrunk towards a centre off
the line; near the remaining points both motions rest.

## Main results

* `BordismPresentation.ModularFunctor.exists_shrinking`: shrinking a motion of compact support.
* `BordismPresentation.ModularFunctor.exists_isotopy_of_halfPlanes`: the isotopy in the plane.
* `BordismPresentation.ModularFunctor.exists_isotopy_of_halves`: the isotopy on the sphere.
-/

open scoped Manifold Topology unitInterval
open Set Filter Function Metric BordismB MarkedSurface

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- Shrinking a bijection of bounded support towards a centre. -/
theorem exists_shrinking {k : ℂ → ℂ} (hk : Continuous k) (hb : Bijective k) (c : ℂ) {R : ℝ}
    (hR : ∀ z, R ≤ ‖z‖ → k z = z) :
    ∃ J : ℝ × ℂ → ℂ, Continuous J ∧ (∀ z, J (0, z) = z) ∧ (∀ z, J (1, z) = k z) ∧
      (∀ s, Bijective fun z => J (s, z)) ∧
        ∀ s z, k (c + s⁻¹ • (z - c)) = c + s⁻¹ • (z - c) → J (s, z) = z := by
  set D : ℂ → ℂ := fun w => k w - w
  have hD : Continuous D := hk.sub continuous_id
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hD.continuousOn
  have hMD : ∀ w, ‖D w‖ ≤ max M 0 := fun w => by
    rcases le_or_gt R ‖w‖ with h | h
    · simp [D, hR w h]
    · exact (hM w (mem_closedBall_zero_iff.2 h.le)).trans (le_max_left _ _)
  refine ⟨fun p => p.2 + p.1 • D (c + p.1⁻¹ • (p.2 - c)), continuous_snd.add ?_, fun z => by simp,
    fun z => by simp [D], fun s => ?_, fun s z h =>
      show z + s • D _ = z by rw [show D _ = 0 from sub_eq_zero.2 h, smul_zero, add_zero]⟩
  · refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    rcases eq_or_ne t 0 with rfl | ht
    · show Tendsto _ _ (𝓝 ((0 : ℝ) • D (c + (0 : ℝ)⁻¹ • (x - c))))
      rw [zero_smul]
      exact Tendsto.zero_smul_isBoundedUnder_le (continuous_fst.tendsto' _ _ rfl)
        (isBoundedUnder_of ⟨max M 0, fun p => hMD _⟩)
    · have hi : ContinuousAt (fun p : ℝ × ℂ => p.1⁻¹) (t, x) :=
        (continuousAt_inv₀ ht).comp continuousAt_fst
      exact continuousAt_fst.smul (hD.continuousAt.comp
        (continuousAt_const.add (hi.smul (continuousAt_snd.sub continuousAt_const))))
  · rcases eq_or_ne s 0 with rfl | hs
    · exact (congrArg Bijective (funext fun z => show z + (0 : ℝ) • D _ = z by simp)).mpr
        bijective_id
    have he : ∀ z, z + s • D (c + s⁻¹ • (z - c)) = c + s • (k (c + s⁻¹ • (z - c)) - c) :=
      fun z => by
        simp only [D, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hs, one_smul]
        abel
    refine (congrArg Bijective (funext he)).mpr ⟨fun x y h => ?_, fun y => ?_⟩
    · have h2 : s⁻¹ • (x - c) = s⁻¹ • (y - c) :=
        add_left_cancel (hb.1 (sub_left_injective (smul_right_injective ℂ hs (add_left_cancel h))))
      exact sub_left_injective (smul_right_injective ℂ (inv_ne_zero hs) h2)
    · obtain ⟨w, hw⟩ := hb.2 (c + s⁻¹ • (y - c))
      refine ⟨c + s • (w - c), ?_⟩
      simp [hs, hw]

/-- A continuous injection of the line which is the identity far out is increasing and onto. -/
theorem strictMono_of_eq_far {β : ℝ → ℝ} (hc : Continuous β) (hi : Injective β) {R : ℝ}
    (hR : ∀ x, R ≤ |x| → β x = x) : StrictMono β := by
  refine (hc.strictMono_of_inj hi).resolve_right fun h => ?_
  have h' := h (show |R| < |R| + 1 by linarith)
  rw [hR _ ((le_abs_self R).trans (le_abs_self _)),
    hR _ ((show R ≤ |R| + 1 by linarith [le_abs_self R]).trans (le_abs_self _))] at h'
  linarith

/-- Moving along the line linearly, faded out away from it. -/
theorem exists_lineMove {β : ℝ → ℝ} (hc : Continuous β) (hi : Injective β) {R : ℝ}
    (hR : ∀ x, R ≤ |x| → β x = x) :
    ∃ B : ℝ × ℂ → ℂ, Continuous B ∧ (∀ z, B (0, z) = z) ∧
      (∀ x : ℝ, B (1, (x : ℂ)) = (β x : ℂ)) ∧ (∀ s z, (B (s, z)).im = z.im) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, Bijective fun z => B (s, z)) ∧
          ∀ s z, β z.re = z.re ∨ 1 ≤ |z.im| → B (s, z) = z := by
  let t : ℝ → ℝ → ℝ := fun s y => s * max 0 (1 - |y|)
  refine ⟨fun p => p.2 + ((t p.1 p.2.im * (β p.2.re - p.2.re) : ℝ) : ℂ), by fun_prop,
    fun z => by simp [t], fun x => by simp [t], fun s z => by simp, fun s hs => ?_,
    fun s z hz => ?_⟩
  swap
  · rcases hz with hz | hz
    · simp [hz]
    · simp [t, max_eq_left (show 1 - |z.im| ≤ 0 by linarith)]
  have hmono : ∀ y, StrictMono fun x => x + t s y * (β x - x) := fun y x x' hx => by
    have hb := strictMono_of_eq_far hc hi hR hx
    have h0 : 0 ≤ t s y := mul_nonneg hs.1 (le_max_left _ _)
    have h1 : t s y ≤ 1 := by
      refine mul_le_one₀ hs.2 (le_max_left _ _) (max_le zero_le_one ?_)
      linarith [abs_nonneg y]
    dsimp only
    rcases h1.lt_or_eq with h | h
    · nlinarith
    · rw [h]
      linarith
  refine ⟨fun z z' h => ?_, fun w => ?_⟩
  · have him : z.im = z'.im := by simpa using congrArg Complex.im h
    refine Complex.ext ?_ him
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, ← him] at hre
    exact (hmono z.im).injective hre
  · set M := max R |w.re|
    have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_right _ _)
    have hend : ∀ x, M ≤ |x| → x + t s w.im * (β x - x) = x := fun x hx => by
      simp [hR x ((le_max_left _ _).trans hx)]
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (neg_le_self hM)
      (show Continuous fun x => x + t s w.im * (β x - x) by fun_prop).continuousOn
      (show w.re ∈ Icc ((fun x => x + t s w.im * (β x - x)) (-M))
          ((fun x => x + t s w.im * (β x - x)) M) by
        beta_reduce
        rw [hend M (le_abs_self M), hend (-M) (by rw [abs_neg]; exact le_abs_self M)]
        exact abs_le.1 (le_max_right _ _))
    exact ⟨⟨x, w.im⟩, Complex.ext (by simpa using hx) (by simp)⟩

/-- A point near a point of the line comes from a nearby one or from across the line when the
plane is shrunk towards a centre at height one. -/
theorem shrink_near {a z : ℂ} {c : ℂ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hc : c = ε • Complex.I)
    (ha : a.im = 0) {ρ : ℝ} (hρ : ρ ≤ 1 / 2) (hz : dist z a < ρ) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    ε * (c + s⁻¹ • (z - c)).im < 0 ∨
      dist (c + s⁻¹ • (z - c)) a < ρ * (2 * ‖a‖ + 5) := by
  rw [or_iff_not_imp_left]
  intro h
  rw [not_lt] at h
  rw [dist_eq_norm] at hz ⊢
  have hy : |z.im| < ρ := by
    have := (Complex.abs_im_le_norm (z - a)).trans_lt hz
    simpa [ha] using this
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt hz
  have hsl : 1 - ρ ≤ s := by
    have h' : 0 ≤ 1 + s⁻¹ * (ε * z.im - 1) := by
      rcases hε with rfl | rfl <;>
        · simp only [hc, Complex.add_im, Complex.smul_im, Complex.sub_im, Complex.I_im,
            smul_eq_mul] at h
          linarith
    have h'' := mul_nonneg hs.1.le h'
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hs.1.ne'] at h''
    rcases hε with rfl | rfl <;> nlinarith [abs_lt.1 hy]
  have hd : s⁻¹ - 1 ≤ 2 * ρ := by
    have : s⁻¹ * s = 1 := inv_mul_cancel₀ hs.1.ne'
    nlinarith [inv_nonneg.2 hs.1.le]
  have hnc : ‖c‖ = 1 := by rcases hε with rfl | rfl <;> simp [hc]
  have he : c + s⁻¹ • (z - c) - a = (z - a) + (s⁻¹ - 1) • (z - c) := by
    rw [sub_smul, one_smul]
    abel
  have hzc : ‖z - c‖ ≤ ‖a‖ + 2 := by
    have h3 := norm_add_le (z - a) (a - c)
    rw [show z - a + (a - c) = z - c by abel] at h3
    linarith [norm_sub_le a c]
  have hnn : 0 ≤ s⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ hs.1).2 hs.2)
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, Real.norm_of_nonneg hnn]
  nlinarith [mul_le_mul hd hzc (norm_nonneg _) (by linarith)]

/-- **The isotopy in the plane.** -/
theorem exists_isotopy_of_halfPlanes (g : ℂ ≃ₜ ℂ) (hup : ∀ z, 0 ≤ (g z).im ↔ 0 ≤ z.im)
    (hlow : ∀ z, (g z).im ≤ 0 ↔ z.im ≤ 0) {R : ℝ} (hR : ∀ z, R ≤ ‖z‖ → g z = z) {E : Set ℂ}
    (hreal : ∀ a ∈ E, a.im = 0) (hfix : ∀ a ∈ E, g =ᶠ[𝓝 a] id) :
    ∃ (H : I × ℂ → ℂ) (R' : ℝ), Continuous H ∧ (∀ s, Bijective fun z => H (s, z)) ∧
      (∀ z, H (0, z) = z) ∧ (∀ z, H (1, z) = g z) ∧ (∀ s z, R' ≤ ‖z‖ → H (s, z) = z) ∧
        ∀ a ∈ E, ∀ᶠ z in 𝓝 a, ∀ s, H (s, z) = z := by
  have hzero : ∀ z, (g z).im = 0 ↔ z.im = 0 := fun z => by
    rw [le_antisymm_iff, le_antisymm_iff, hup, hlow]
  let β : ℝ → ℝ := fun x => (g.symm x).re
  have hβ : ∀ x : ℝ, g.symm x = (β x : ℂ) := fun x => Complex.ext rfl
    ((hzero _).1 (by simp [g.apply_symm_apply]))
  have hβi : Injective β := fun x y h => Complex.ofReal_injective (g.symm.injective
    ((hβ x).trans ((congrArg Complex.ofReal h).trans (hβ y).symm)))
  have hβR : ∀ x : ℝ, R ≤ |x| → β x = x := fun x hx => by
    have he : g.symm x = (x : ℂ) := g.symm_apply_eq.2 (hR _ (by simpa using hx)).symm
    simp [β, he]
  obtain ⟨B, hBc, hB0, hB1, hBim, hBb, hBfix⟩ :=
    exists_lineMove (show Continuous β by fun_prop) hβi hβR
  let k : ℂ → ℂ := fun z => B (1, g z)
  have hkc : Continuous k := hBc.comp (continuous_const.prodMk g.continuous)
  have hkb : Bijective k := (hBb 1 (right_mem_Icc.2 zero_le_one)).comp g.bijective
  have hkline : ∀ z : ℂ, z.im = 0 → k z = z := fun z hz => by
    have hgz : g z = ((g z).re : ℂ) := Complex.ext rfl ((hzero z).2 hz)
    show B (1, g z) = z
    rw [hgz, hB1]
    exact (hβ _).symm.trans (g.symm_apply_eq.2 hgz.symm)
  have hkim : ∀ z, (k z).im = (g z).im := fun z => hBim 1 (g z)
  set R₁ := |R| + 2
  have hBR : ∀ s z, R₁ ≤ ‖z‖ → B (s, z) = z := fun s z hz => hBfix s z <| by
    rcases le_or_gt 1 |z.im| with h | h
    · exact Or.inr h
    · refine Or.inl (hβR _ ?_)
      linarith [Complex.norm_le_abs_re_add_abs_im z, le_abs_self R, show R₁ = |R| + 2 from rfl]
  have hkR : ∀ z, R₁ ≤ ‖z‖ → k z = z := fun z hz => by
    show B (1, g z) = z
    rw [hR z (by linarith [le_abs_self R, show R₁ = |R| + 2 from rfl]), hBR 1 z hz]
  have hβnear : ∀ a ∈ E, ∀ r, (∀ ⦃w⦄, dist w a < r → g w = id w) → ∀ w, dist w a < r →
      β w.re = w.re := by
    intro a ha r hrg w hw
    have hwa : dist ((w.re : ℝ) : ℂ) a < r := by
      refine lt_of_le_of_lt ?_ hw
      rw [dist_eq_norm, dist_eq_norm, show ((w.re : ℝ) : ℂ) - a = ((w.re - a.re : ℝ) : ℂ) from
        Complex.ext (by simp) (by simp [hreal a ha]), Complex.norm_real, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm (w - a)
    have he : g.symm (w.re : ℂ) = (w.re : ℂ) := g.symm_apply_eq.2 (hrg hwa).symm
    show (g.symm (w.re : ℂ)).re = w.re
    rw [he, Complex.ofReal_re]
  -- one half at a time
  have hpart : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ J : ℝ × ℂ → ℂ, Continuous J ∧ (∀ z, J (0, z) = z) ∧
      (∀ z, J (1, z) = if 0 ≤ ε * z.im then k z else z) ∧ (∀ s, Bijective fun z => J (s, z)) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ z, R₁ + 2 ≤ ‖z‖ → J (s, z) = z) ∧
          ∀ a ∈ E, ∀ᶠ z in 𝓝 a, ∀ s ∈ Icc (0 : ℝ) 1, J (s, z) = z := by
    intro ε hε
    let k' : ℂ → ℂ := fun z => if 0 ≤ ε * z.im then k z else z
    have hsgn : ∀ z, 0 ≤ ε * (k z).im ↔ 0 ≤ ε * z.im := fun z => by
      rcases hε with rfl | rfl <;> simp [hkim, hup, hlow]
    have hc' : Continuous k' := continuous_if_le continuous_const (by fun_prop) hkc.continuousOn
      continuousOn_id fun z hz => hkline z <| by rcases hε with rfl | rfl <;> simpa using hz.symm
    have hb' : Bijective k' := by
      refine ⟨fun x y h => ?_, fun w => ?_⟩
      · simp only [k'] at h
        split_ifs at h with hx hy hy
        · exact hkb.1 h
        · exact absurd (h ▸ (hsgn x).2 hx) hy
        · exact absurd (h ▸ (hsgn y).2 hy) hx
        · exact h
      · by_cases hw : 0 ≤ ε * w.im
        · obtain ⟨z, rfl⟩ := hkb.2 w
          exact ⟨z, if_pos ((hsgn z).1 hw)⟩
        · exact ⟨w, if_neg hw⟩
    have hR' : ∀ z, R₁ ≤ ‖z‖ → k' z = z := fun z hz => by
      simp only [k']
      split_ifs
      exacts [hkR z hz, rfl]
    obtain ⟨J, hJc, hJ0, hJ1, hJb, hJfix⟩ := exists_shrinking hc' hb' (ε • Complex.I) hR'
    have hnc : ‖ε • Complex.I‖ = 1 := by rcases hε with rfl | rfl <;> simp
    refine ⟨J, hJc, hJ0, hJ1, hJb, fun s hs z hz => ?_, fun a ha => ?_⟩
    · rcases hs.1.eq_or_lt with rfl | hs0
      · exact hJ0 z
      refine hJfix s z (hR' _ ?_)
      have h1 := norm_sub_norm_le z (ε • Complex.I)
      have h2 : ‖z - ε • Complex.I‖ ≤ ‖s⁻¹ • (z - ε • Complex.I)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le)]
        exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hs0).2 hs.2)
      have h3 := norm_sub_le (ε • Complex.I + s⁻¹ • (z - ε • Complex.I)) (ε • Complex.I)
      rw [add_sub_cancel_left] at h3
      linarith
    · obtain ⟨r, hr, hrg⟩ := Metric.eventually_nhds_iff.1 (hfix a ha)
      have hk_a : ∀ w, dist w a < r → k' w = w := fun w hw => by
        simp only [k']
        split_ifs
        swap
        · rfl
        show B (1, g w) = w
        rw [hrg hw]
        exact hBfix 1 w (Or.inl (hβnear a ha r hrg w hw))
      set ρ := min (1 / 2) (r / (2 * ‖a‖ + 5))
      filter_upwards [ball_mem_nhds a (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
        (div_pos hr (by positivity : (0 : ℝ) < 2 * ‖a‖ + 5)))] with z hz s hs
      rcases hs.1.eq_or_lt with rfl | hs0
      · exact hJ0 z
      refine hJfix s z ?_
      rcases shrink_near hε rfl (hreal a ha) (min_le_left _ _) hz ⟨hs0, hs.2⟩ with h | h
      · exact if_neg h.not_ge
      · refine hk_a _ (h.trans_le ?_)
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
          (div_mul_cancel₀ r (by positivity))
  obtain ⟨J, hJc, hJ0, hJ1, hJb, hJR, hJfix⟩ := hpart 1 (Or.inl rfl)
  obtain ⟨L, hLc, hL0, hL1, hLb, hLR, hLfix⟩ := hpart (-1) (Or.inr rfl)
  have hhalf : ∀ z, L (1, J (1, z)) = k z := fun z => by
    rw [hJ1, hL1]
    by_cases hz : 0 ≤ z.im
    · rw [if_pos (show 0 ≤ 1 * z.im by simpa using hz)]
      split_ifs with h
      · have h0 : (k z).im = 0 := le_antisymm (by simpa using h) (by rw [hkim]; exact (hup z).2 hz)
        exact hkline _ h0
      · rfl
    · rw [if_neg (show ¬ 0 ≤ 1 * z.im by simpa using hz),
        if_pos (show 0 ≤ -1 * z.im by simpa using le_of_not_ge hz)]
  let H : I × ℂ → ℂ := fun p => if (p.1 : ℝ) ≤ 1 / 2 then L (2 * p.1, J (2 * p.1, p.2))
    else B (2 - 2 * p.1, g p.2)
  refine ⟨H, R₁ + 2, ?_, fun s => ?_, fun z => ?_, fun z => ?_, fun s z hz => ?_, fun a ha => ?_⟩
  · refine continuous_if_le (by fun_prop) continuous_const
      (hLc.comp ((continuous_const.mul (by fun_prop)).prodMk
        (hJc.comp ((continuous_const.mul (by fun_prop)).prodMk continuous_snd)))).continuousOn
      (hBc.comp ((continuous_const.sub (continuous_const.mul (by fun_prop))).prodMk
        (g.continuous.comp continuous_snd))).continuousOn fun p hp => ?_
    simp only [hp]
    norm_num
    exact hhalf p.2
  · simp only [H]
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · simp only [if_pos hs]
      exact (hLb _).comp (hJb _)
    · simp only [if_neg hs]
      exact (hBb _ ⟨by linarith [s.2.2], by linarith [not_le.1 hs]⟩).comp g.bijective
  · simp [H, hJ0, hL0]
  · simp only [H, Set.Icc.coe_one]
    norm_num
    exact hB0 _
  · simp only [H]
    split_ifs with hs
    · have h2 : 2 * (s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [s.2.1], by linarith⟩
      rw [hJR _ h2 z hz, hLR _ h2 z hz]
    · rw [hR z (by linarith [le_abs_self R, show R₁ = |R| + 2 from rfl]),
        hBR _ z (by linarith)]
  · obtain ⟨r, hr, hrg⟩ := Metric.eventually_nhds_iff.1 (hfix a ha)
    filter_upwards [hJfix a ha, hLfix a ha, ball_mem_nhds a hr] with z hJz hLz hz s
    simp only [H]
    split_ifs with hs
    · have h2 : 2 * (s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [s.2.1], by linarith⟩
      rw [hJz _ h2, hLz _ h2]
    · rw [hrg hz]
      exact hBfix _ z (Or.inl (hβnear a ha r hrg z hz))

/-- A family of bijections of the plane which rests far out, on the compactified plane. -/
theorem continuous_extendInfty {T : Type*} [TopologicalSpace T] {H : T × ℂ → ℂ}
    (hH : Continuous H) {R : ℝ} (hR : ∀ s z, R ≤ ‖z‖ → H (s, z) = z) :
    Continuous fun p : T × OnePoint ℂ => OnePoint.map (fun z => H (p.1, z)) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
  induction x using OnePoint.rec with
  | infty =>
    refine continuousAt_snd.congr ?_
    have hopen : IsOpen (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) R)ᶜ :=
      OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hopen.mem_nhds
      OnePoint.infty_notMem_image_coe)] with p hp
    obtain ⟨t, y⟩ := p
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z =>
      have hz : R ≤ ‖z‖ := le_of_lt <| not_le.1 fun h =>
        hp ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩
      exact (congrArg ((↑) : ℂ → OnePoint ℂ) (hR t z hz)).symm
  | coe z =>
    refine ((Topology.IsOpenEmbedding.id.prodMap
      OnePoint.isOpenEmbedding_coe).continuousAt_iff (x := (s, z))).1 ?_
    exact (OnePoint.continuous_coe.comp hH).continuousAt

/-- **Keeping both halves.**  A homeomorphism of the sphere which keeps both halves about the
equator and is the identity near some points of the equator, at least one, is isotopic
to the identity by an isotopy resting near these points. -/
theorem exists_isotopy_of_halves
    (h : (ClosedOrientedManifold.sphere 2).carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier)
    (hup : h '' insert spherePole (spherePoint '' {w | 0 ≤ w.im}) =
      insert spherePole (spherePoint '' {w | 0 ≤ w.im}))
    (hlow : h '' insert spherePole (spherePoint '' {w | w.im ≤ 0}) =
      insert spherePole (spherePoint '' {w | w.im ≤ 0}))
    {E : Set ℝ} (hne : E.Nonempty)
    (hfix : ∀ a ∈ E, h =ᶠ[𝓝 (spherePoint (a : ℂ))] id) :
    ∃ (H : C(I × (ClosedOrientedManifold.sphere 2).carrier,
        (ClosedOrientedManifold.sphere 2).carrier))
      (U : Set (ClosedOrientedManifold.sphere 2).carrier),
      (∀ s, Bijective fun x => H (s, x)) ∧ (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = h x) ∧
        IsOpen U ∧ (∀ a ∈ E, spherePoint (a : ℂ) ∈ U) ∧ ∀ s, ∀ x ∈ U, H (s, x) = x := by
  obtain ⟨a₀, ha₀⟩ := hne
  -- the coordinate in which the first point is at infinity
  let Ψ : OnePoint ℂ ≃ₜ (ClosedOrientedManifold.sphere 2).carrier :=
    (sphereInv.trans (affineHomeomorph (-1 : ℂ) (a₀ : ℂ)
      (neg_ne_zero.2 one_ne_zero)).onePointCongr).trans sphereModel
  have hΨinf : Ψ OnePoint.infty = spherePoint (a₀ : ℂ) := by
    show sphereModel ((affineHomeomorph (-1 : ℂ) (a₀ : ℂ)
      (neg_ne_zero.2 one_ne_zero)).onePointCongr (sphereInv OnePoint.infty)) = _
    rw [sphereInv_infty]
    exact (congrArg (fun w : ℂ => sphereModel (w : OnePoint ℂ))
      (show affineHomeomorph (-1 : ℂ) (a₀ : ℂ) _ 0 = (a₀ : ℂ) by simp)).trans (sphereModel_coe _)
  have hΨ : ∀ (P : ℝ → Prop), P 0 → (∀ t y : ℝ, 0 < t → (P (t * y) ↔ P y)) → ∀ z : ℂ,
      (Ψ z ∈ insert spherePole (spherePoint '' {w | P w.im}) ↔ P z.im) := by
    intro P h0 hscale z
    rcases eq_or_ne z 0 with rfl | hz
    · refine iff_of_true (Or.inl ?_) h0
      show sphereModel ((affineHomeomorph (-1 : ℂ) (a₀ : ℂ)
      (neg_ne_zero.2 one_ne_zero)).onePointCongr (sphereInv ((0 : ℂ) : OnePoint ℂ))) = _
      rw [sphereInv_zero]
      rfl
    have he : Ψ z = spherePoint (-1 * z⁻¹ + a₀) := by
      show sphereModel ((affineHomeomorph (-1 : ℂ) (a₀ : ℂ)
      (neg_ne_zero.2 one_ne_zero)).onePointCongr (sphereInv (z : OnePoint ℂ))) = _
      rw [sphereInv_coe hz]
      exact (congrArg (fun w : ℂ => sphereModel (w : OnePoint ℂ))
        (show affineHomeomorph (-1 : ℂ) (a₀ : ℂ) _ z⁻¹ = -1 * z⁻¹ + a₀ by simp)).trans
          (sphereModel_coe _)
    rw [he, mem_insert_iff, injective_spherePoint.mem_set_image]
    simp only [spherePoint_ne_pole, false_or, mem_ofPred_eq]
    rw [show (-1 * z⁻¹ + (a₀ : ℂ)).im = (Complex.normSq z)⁻¹ * z.im by
      simp [Complex.inv_im]; ring]
    exact hscale _ _ (inv_pos.2 (Complex.normSq_pos.2 hz))
  have hfix₀ : ∀ a ∈ E, h (spherePoint (a : ℂ)) = spherePoint (a : ℂ) := fun a ha =>
    (hfix a ha).self_of_nhds
  obtain ⟨g, hg⟩ := Homeomorph.exists_eq_onePointCongr (Ψ.trans (h.trans Ψ.symm))
    (show Ψ.symm (h (Ψ OnePoint.infty)) = OnePoint.infty by
      rw [hΨinf, hfix₀ a₀ ha₀, ← hΨinf, Ψ.symm_apply_apply])
  have hgz : ∀ z : ℂ, Ψ (g z) = h (Ψ z) := fun z => by
    have := congrArg Ψ (DFunLike.congr_fun hg (z : OnePoint ℂ))
    simpa using this.symm
  have hkeep : ∀ {P : ℝ → Prop}, P 0 → (∀ t y : ℝ, 0 < t → (P (t * y) ↔ P y)) →
      h '' insert spherePole (spherePoint '' {w | P w.im}) =
        insert spherePole (spherePoint '' {w | P w.im}) → ∀ z, P (g z).im ↔ P z.im := by
    intro P h0 hscale hP z
    rw [← hΨ P h0 hscale, ← hΨ P h0 hscale, hgz]
    nth_rw 1 [← hP]
    exact h.injective.mem_set_image
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → g z = z := by
    have he : ∀ᶠ x in 𝓝 (OnePoint.infty : OnePoint ℂ), Ψ.symm (h (Ψ x)) = x := by
      filter_upwards [(Ψ.continuous.tendsto' _ _ hΨinf).eventually (hfix a₀ ha₀)] with x hx
      simp [hx]
    have he' : ∀ᶠ z : ℂ in coclosedCompact ℂ, Ψ.symm (h (Ψ z)) = z :=
      OnePoint.tendsto_coe_infty.eventually he
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at he'
    obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 he'
    refine ⟨R + 1, fun z hz => OnePoint.coe_injective (Ψ.injective ?_)⟩
    have hz' : z ∈ (closedBall (0 : ℂ) R)ᶜ := by
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      linarith
    rw [hgz]
    exact (Ψ.apply_symm_apply _).symm.trans (congrArg Ψ (hR hz'))
  set E' : Set ℂ := {z | ∃ a ∈ E, Ψ z = spherePoint (a : ℂ)}
  have hpos : ∀ t y : ℝ, 0 < t → (0 ≤ t * y ↔ 0 ≤ y) := fun t y ht =>
    mul_nonneg_iff_of_pos_left ht
  have hneg : ∀ t y : ℝ, 0 < t → (t * y ≤ 0 ↔ y ≤ 0) := fun t y ht =>
    ⟨fun h => nonpos_of_mul_nonpos_right h ht,
      fun h => mul_nonpos_of_nonneg_of_nonpos ht.le h⟩
  obtain ⟨H, R', hHc, hHb, hH0, hH1, hHR, hHE⟩ := exists_isotopy_of_halfPlanes g
    (hkeep (P := fun y => 0 ≤ y) le_rfl hpos hup) (hkeep (P := fun y => y ≤ 0) le_rfl hneg hlow)
    hR (E := E')
    (fun z ⟨a, ha, hz⟩ => le_antisymm
      ((hΨ (fun y => y ≤ 0) le_rfl hneg z).1 (hz ▸ Or.inr ⟨_, by simp, rfl⟩))
      ((hΨ (fun y => 0 ≤ y) le_rfl hpos z).1 (hz ▸ Or.inr ⟨_, by simp, rfl⟩)))
    (fun z ⟨a, ha, hz⟩ => by
      filter_upwards [((Ψ.continuous.comp OnePoint.continuous_coe).tendsto' z _ hz).eventually
        (hfix a ha)] with w hw
      exact OnePoint.coe_injective (Ψ.injective ((hgz w).trans hw)))
  let F : I × OnePoint ℂ → OnePoint ℂ := fun p => OnePoint.map (fun z => H (p.1, z)) p.2
  have hF : Continuous F := continuous_extendInfty hHc hHR
  have hFb : ∀ s, Bijective fun x => F (s, x) := fun s =>
    ⟨Option.map_injective (hHb s).1, fun y => by
      induction y using OnePoint.rec with
      | infty => exact ⟨OnePoint.infty, rfl⟩
      | coe w =>
        obtain ⟨z, hz⟩ := (hHb s).2 w
        exact ⟨(z : OnePoint ℂ), congrArg ((↑) : ℂ → OnePoint ℂ) hz⟩⟩
  let G : C(I × (ClosedOrientedManifold.sphere 2).carrier,
      (ClosedOrientedManifold.sphere 2).carrier) :=
    ⟨fun p => Ψ (F (p.1, Ψ.symm p.2)),
      Ψ.continuous.comp (hF.comp (continuous_fst.prodMk (Ψ.symm.continuous.comp continuous_snd)))⟩
  refine ⟨G, interior {x | ∀ s, G (s, x) = x},
    fun s => Ψ.bijective.comp ((hFb s).comp Ψ.symm.bijective), fun x => ?_, fun x => ?_,
    isOpen_interior, fun a ha => ?_, fun s x hx => interior_subset hx s⟩
  · obtain ⟨y, rfl⟩ := Ψ.surjective x
    show Ψ (F (0, Ψ.symm (Ψ y))) = Ψ y
    rw [Ψ.symm_apply_apply]
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg (fun w : ℂ => Ψ (w : OnePoint ℂ)) (hH0 z)
  · obtain ⟨y, rfl⟩ := Ψ.surjective x
    show Ψ (F (1, Ψ.symm (Ψ y))) = h (Ψ y)
    rw [Ψ.symm_apply_apply]
    induction y using OnePoint.rec with
    | infty => exact hΨinf.trans ((hfix₀ a₀ ha₀).symm.trans (congrArg h hΨinf.symm))
    | coe z => exact (congrArg (fun w : ℂ => Ψ (w : OnePoint ℂ)) (hH1 z)).trans (hgz z)
  · rw [mem_interior_iff_mem_nhds]
    obtain ⟨y, hy⟩ := Ψ.surjective (spherePoint (a : ℂ))
    have hcase : ∀ᶠ x in 𝓝 y, ∀ s, F (s, x) = x := by
      induction y using OnePoint.rec with
      | infty =>
        have hopen : IsOpen (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) R')ᶜ :=
          OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
        filter_upwards [hopen.mem_nhds OnePoint.infty_notMem_image_coe] with x hx s
        induction x using OnePoint.rec with
        | infty => rfl
        | coe z => exact congrArg _ (hHR s z (le_of_lt <| not_le.1 fun h =>
            hx ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩))
      | coe z =>
        rw [OnePoint.nhds_coe_eq, eventually_map]
        filter_upwards [hHE z ⟨a, ha, hy⟩] with w hw s
        exact congrArg ((↑) : ℂ → OnePoint ℂ) (hw s)
    filter_upwards [(Ψ.symm.continuous.tendsto' _ _ (hy ▸ Ψ.symm_apply_apply y)).eventually hcase]
      with x hx s
    show Ψ (F (s, Ψ.symm x)) = x
    rw [hx s, Ψ.apply_symm_apply]

end BordismPresentation.ModularFunctor

end
