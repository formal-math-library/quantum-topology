import Canon.VolumeConjecture.HyperbolicKnots.Proofs.LatticeSaddle.CellSum
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.LatticeSaddle.SaddleAbove
import Canon.Lemmas.TwistKnots.SequentialLimit

/-!
# Sums of mixed derivatives with saddles

A sum over lattice points of the mixed derivative in the first two of three variables is a
combination of four integrals, one for each choice of the side on which these variables pass the
real points (`CellSum`).  In each of them the kernel is an exponential, which changes the exponent
by a linear function.  If all four exponents have saddles above the same real points, with equal
values, then the sum grows like the sum of their contributions.

## Main definitions

* `KashaevVolumeConjecture.LatticeSaddle.linePotential`: the exponent on one of the four lines.
* `KashaevVolumeConjecture.LatticeSaddle.lineContribution`: the contribution of its saddle.

## Main results

* `KashaevVolumeConjecture.LatticeSaddle.IsSaddleAbove.eventually_tendsto_line`: one of the four
  integrals.
* `KashaevVolumeConjecture.LatticeSaddle.tendsto_sum_mixedDeriv`: the sum.
-/

noncomputable section

open Set MeasureTheory Filter Topology Complex
open VolumeConjecture.Expansion
open scoped Real
open KashaevVolumeConjecture.TwistKnots

namespace KashaevVolumeConjecture.LatticeSaddle

/-- The kernel with double poles is an exponential in either half-plane. -/
theorem doubleKernel_mul_exp {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {N : ℕ} {z : ℂ}
    (hz : ‖cexp (-(2 * π * I * N * (σ * z)))‖ < 1) :
    doubleKernel N z * cexp (2 * π * I * N * (σ * z)) =
      ((1 + cexp (-(2 * π * I * N * (σ * z)))) ^ 2)⁻¹ := by
  have h0 : 1 + cexp (-(2 * π * I * N * (σ * z))) ≠ 0 := fun h => by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hz
    exact lt_irrefl _ hz
  rw [doubleKernel, rootExp]
  rcases hσ with rfl | rfl
  · simp only [ofReal_one, one_mul, exp_neg] at h0 ⊢
    have h1 := exp_ne_zero (2 * π * I * N * z)
    generalize cexp (2 * π * I * N * z) = r at *
    have h2 : 1 + r⁻¹ = (1 + r) / r := by field_simp; ring
    have h3 : 1 + r ≠ 0 := fun h => h0 (by rw [h2, h, zero_div])
    rw [h2]
    field_simp
  · simp only [ofReal_neg, ofReal_one, neg_one_mul, mul_neg, neg_neg, exp_neg] at h0 ⊢
    have h1 := exp_ne_zero (2 * π * I * N * z)
    field_simp

/-- The kernel is close to an exponential away from the real points. -/
theorem tendsto_doubleKernel {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {v : ℕ → ℂ} {x : ℂ}
    (hv : Tendsto v atTop (𝓝 x)) (hx : σ * x.im < 0) :
    Tendsto (fun N : ℕ => doubleKernel N (v N) * cexp (2 * π * I * N * (σ * v N))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ => cexp (-(2 * π * I * N * (σ * v N)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) * (2 * π * (σ * (v N).im))) atTop atBot :=
      tendsto_natCast_atTop_atTop.atTop_mul_neg (by have := Real.pi_pos; nlinarith)
        (((continuous_im.tendsto x).comp hv).const_mul σ |>.const_mul (2 * π))
    refine (Real.tendsto_exp_atBot.comp h2).congr fun N => ?_
    rw [Function.comp_apply, norm_exp]
    congr 1
    simp
    ring
  have h3 : Tendsto (fun N : ℕ => ((1 + cexp (-(2 * π * I * N * (σ * v N)))) ^ 2)⁻¹) atTop
      (𝓝 1) := by
    have h4 := ((h1.const_add 1).pow 2).inv₀ (by simp)
    simpa using h4
  refine h3.congr' ?_
  filter_upwards [h1.norm.eventually_lt_const (by simp : ‖(0 : ℂ)‖ < 1)] with N hN
  rw [doubleKernel_mul_exp hσ hN]

/-- The exponent on one of the four lines. -/
def linePotential (f : (Fin 3 → ℂ) → ℂ) (σ τ : ℝ) (z : Fin 3 → ℂ) : ℂ :=
  f z - 2 * π * I * (σ * z 0 + τ * z 1)

/-- The contribution of a saddle on one of the four lines: the limit of the integrand there times a
Gaussian integral. -/
def lineContribution (f A : (Fin 3 → ℂ) → ℂ) (σ τ : ℝ) (p : Fin 3 → ℂ) : ℂ :=
  A p * ∫ u : Fin 3 → ℝ, cexp (saddleForm (linePotential f σ τ) p (realVec u))

/-- The side of the real points on which the line runs. -/
def lineSide (σ τ : ℝ) : Set (Fin 3 → ℂ) := {z | σ * (z 0).im < 0 ∧ τ * (z 1).im < 0}

variable {f A : (Fin 3 → ℂ) → ℂ} {U : Set (Fin 3 → ℂ)} {F : ℕ → (Fin 3 → ℂ) → ℂ} {σ τ : ℝ}

/-- The side of the two lines is open. -/
theorem isOpen_lineSide (σ τ : ℝ) : IsOpen (lineSide σ τ) :=
  (isOpen_lt (f := fun z : Fin 3 → ℂ => σ * (z 0).im) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun z : Fin 3 → ℂ => τ * (z 1).im) (by fun_prop) continuous_const)

/-- With the product of the two kernels the functions converge after division by the exponential of
the changed potential. -/
theorem tendsto_kernelProduct (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (hU : IsOpen U)
    (hA : ContinuousOn A U)
    (hlim : TendstoLocallyUniformlyOn (fun N z => F N z * cexp (-(N * f z))) A atTop U) :
    TendstoLocallyUniformlyOn (fun N z => F N z * (doubleKernel N (z 0) * doubleKernel N (z 1)) *
      cexp (-(N * linePotential f σ τ z))) A atTop (U ∩ lineSide σ τ) := by
  refine tendstoLocallyUniformlyOn_of_forall_seq (hA.mono inter_subset_left) fun x hx v hv => ?_
  have h1 := hlim.tendsto_comp (hA x hx.1) hx.1 (tendsto_nhdsWithin_iff.2 ⟨hv, ?_⟩)
  · have h2 := tendsto_doubleKernel hσ (((continuous_apply 0).tendsto x).comp hv) hx.2.1
    have h3 := tendsto_doubleKernel hτ (((continuous_apply 1).tendsto x).comp hv) hx.2.2
    have h4 := h1.mul (h2.mul h3)
    rw [mul_one, mul_one] at h4
    refine h4.congr fun N => ?_
    simp only [Function.comp_apply]
    rw [show -(N * linePotential f σ τ (v N)) = -(N * f (v N)) + (2 * π * I * N * (σ * v N 0) +
      2 * π * I * N * (τ * v N 1)) by rw [linePotential]; ring, exp_add, exp_add]
    ring
  · exact hv.eventually (hU.mem_nhds hx.1)

/-- The functions with the product of the two kernels are holomorphic beside the lines. -/
theorem differentiableOn_kernelProduct (σ τ : ℝ) {N : ℕ} (hN : 0 < N) {F : (Fin 3 → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F U) :
    DifferentiableOn ℂ (fun z => F z * (doubleKernel N (z 0) * doubleKernel N (z 1)))
      (U ∩ lineSide σ τ) := by
  have hK : ∀ z : ℂ, z.im ≠ 0 → DifferentiableAt ℂ (doubleKernel N) z := fun z hz =>
    ((differentiable_rootExp N) z).div ((((differentiable_rootExp N) z).const_add 1).pow 2)
      (pow_ne_zero 2 (one_add_rootExp_ne_zero hN (.inl hz)))
  refine (hF.mono inter_subset_left).mul fun z hz =>
    (DifferentiableAt.mul ?_ ?_).differentiableWithinAt
  · exact (hK (z 0) fun h => by simpa [h] using hz.2.1).comp z (f := fun z : Fin 3 → ℂ => z 0)
      (by fun_prop)
  · exact (hK (z 1) fun h => by simpa [h] using hz.2.2).comp z (f := fun z : Fin 3 → ℂ => z 1)
      (by fun_prop)

variable {B D : Set (Fin 3 → ℝ)} {y₁ x₀ : Fin 3 → ℝ} {c : ℝ}

/-- The growth of the integral on one of the four lines. -/
theorem IsSaddleAbove.eventually_tendsto_line
    (h : IsSaddleAbove (linePotential f σ τ) U B D 0 y₁ x₀ c)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (h0 : σ * y₁ 0 < 0) (h1 : τ * y₁ 1 < 0)
    {E : ℕ → Set (Fin 3 → ℝ)} (hE : ∀ᶠ N in atTop, MeasurableSet (E N) ∧ D ⊆ E N ∧ E N ⊆ B)
    (hF : ∀ᶠ N in atTop, DifferentiableOn ℂ (F N) U)
    (hA : ContinuousOn A U)
    (hlim : TendstoLocallyUniformlyOn (fun N z => F N z * cexp (-(N * f z))) A atTop U) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Tendsto (fun N : ℕ => ((√N ^ 3 : ℝ) : ℂ) *
        (∫ x in E N, F N (complexPoint x ![-(σ * ε), -(τ * ε), 0]) *
          (doubleKernel N (x 0 - σ * ε * I) * doubleKernel N (x 1 - τ * ε * I))) /
        cexp (N * linePotential f σ τ (complexPoint x₀ y₁))) atTop
      (𝓝 (lineContribution f A σ τ (complexPoint x₀ y₁))) := by
  have ht : Tendsto (fun ε : ℝ => ![-(σ * ε), -(τ * ε), 0]) (𝓝[>] 0) (𝓝 0) := by
    refine (Continuous.tendsto' ?_ 0 0 ?_).mono_left nhdsWithin_le_nhds
    · fun_prop
    · ext i; fin_cases i <;> simp
  filter_upwards [ht.eventually h.eventually_base, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hs := hε (lineSide σ τ) (isOpen_lineSide σ τ) fun x s hs => ?_
  · have h2 := hs.tendsto_of_subset hE ((hF.and (eventually_gt_atTop 0)).mono fun N hN =>
      differentiableOn_kernelProduct σ τ hN.2 hN.1) (tendsto_kernelProduct hσ hτ h.isOpen hA hlim)
    have e0 : ∀ x : Fin 3 → ℝ, complexPoint x ![-(σ * ε), -(τ * ε), 0] 0 = x 0 - σ * ε * I :=
      fun x => by simp [complexPoint_apply, sub_eq_add_neg]
    have e1 : ∀ x : Fin 3 → ℝ, complexPoint x ![-(σ * ε), -(τ * ε), 0] 1 = x 1 - τ * ε * I :=
      fun x => by simp [complexPoint_apply, sub_eq_add_neg]
    simpa only [e0, e1, lineContribution] using h2
  · have key : ∀ ρ a b : ℝ, ρ * ρ = 1 → 0 < a → ρ * b < 0 →
        ρ * (-(ρ * a) + s * (b - -(ρ * a))) < 0 := fun ρ a b hρ ha hb => by
      rw [show ρ * (-(ρ * a) + s * (b - -(ρ * a))) = -((ρ * ρ) * ((1 - s) * a)) + s * (ρ * b) by
        ring, hρ, one_mul]
      rcases hs.1.eq_or_lt with rfl | h2
      · linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) ha.le, mul_neg_of_pos_of_neg h2 hb]
    have him : ∀ (y : Fin 3 → ℝ) i, (complexPoint x y i).im = y i := fun y i => by
      simp [complexPoint_apply]
    refine ⟨?_, ?_⟩
    · rw [him]
      exact key σ ε (y₁ 0) hσσ hε0 h0
    · rw [him]
      exact key τ ε (y₁ 1) hττ hε0 h1

/-- The number of cubes in a compact set. -/
theorem card_le_of_cell_subset {n N : ℕ} (hN : 0 < N) {S : Finset (Fin n → ℤ)}
    {B : Set (Fin n → ℝ)} (hB : IsCompact B) (hS : ∀ k ∈ S, cell N k ⊆ B) :
    (S.card : ℝ) ≤ volume.real B * N ^ n := by
  have h1 : volume.real (⋃ k ∈ S, cell N k) = S.card / (N : ℝ) ^ n := by
    rw [Measure.real, measure_biUnion_finset₀ (fun k _ l _ hkl => aedisjoint_cell N hkl)
      (fun k _ => (measurableSet_cell N k).nullMeasurableSet), ENNReal.toReal_sum]
    · have h2 := fun k => volume_real_cell (n := n) (N := N) k
      simp only [Measure.real] at h2
      simp [h2, div_eq_mul_inv]
    · exact fun k _ => (isCompact_cell N k).measure_lt_top.ne
  have h2 : volume.real (⋃ k ∈ S, cell N k) ≤ volume.real B :=
    measureReal_mono (iUnion₂_subset hS) hB.measure_lt_top.ne
  rwa [h1, div_le_iff₀ (by positivity)] at h2

/-- An upper bound for the summand from an upper bound for the exponent. -/
theorem exists_norm_mul_exp_le (hU : IsOpen U) (hf : ContinuousOn f U)
    (hF : ∀ᶠ N in atTop, ContinuousOn (F N) U)
    (hlim : TendstoLocallyUniformlyOn (fun N z => F N z * cexp (-(N * f z))) A atTop U)
    {K : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ))} (hK : IsCompact K)
    (hKU : ∀ p ∈ K, complexPoint p.1 p.2 ∈ U) {V : ℝ}
    (hV : ∀ p ∈ K, (f (complexPoint p.1 p.2)).re - 2 * π * |p.2 2| < V) :
    ∃ M, 0 ≤ M ∧ ∃ v < V, ∀ᶠ N : ℕ in atTop, ∀ p ∈ K,
      ‖F N (complexPoint p.1 p.2)‖ * Real.exp (-(2 * π * N * |p.2 2|)) ≤ M * Real.exp (N * v) := by
  have hc : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => complexPoint p.1 p.2 :=
    continuous_complexPoint continuous_fst continuous_snd
  obtain ⟨M, hM0, hM⟩ := exists_norm_le (G := fun N z => F N z * cexp (-(N * f z))) hU
    (hF.mono fun N hN => hN.mul (continuousOn_const.mul hf).neg.cexp) hlim (hK.image hc)
    (image_subset_iff.2 hKU)
  obtain ⟨v, hv, h1⟩ := hK.exists_forall_le'
    (f := fun p => -((f (complexPoint p.1 p.2)).re - 2 * π * |p.2 2|))
    (((continuous_re.comp_continuousOn (hf.comp hc.continuousOn hKU)).sub
      (by fun_prop)).neg) fun p hp => neg_lt_neg (hV p hp)
  refine ⟨M, hM0, -v, neg_lt.1 hv, hM.mono fun N hN p hp => ?_⟩
  have h2 := hN _ (mem_image_of_mem _ hp)
  rw [norm_mul, norm_exp, neg_re, ← ofReal_natCast, re_ofReal_mul, Real.exp_neg,
    mul_inv_le_iff₀ (Real.exp_pos _)] at h2
  calc _ ≤ M * Real.exp (N * (f (complexPoint p.1 p.2)).re) *
        Real.exp (-(2 * π * N * |p.2 2|)) := by gcongr
    _ = M * Real.exp (N * ((f (complexPoint p.1 p.2)).re - 2 * π * |p.2 2|)) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ _ := by
        gcongr
        exact le_neg.1 (h1 p hp)

/-- Open conditions keep room for two small heights. -/
theorem eventually_small_heights {O : Set ((Fin 3 → ℂ) × ℝ)} (hO : IsOpen O)
    {K : Set ((Fin 3 → ℝ) × ℝ)} (hK : IsCompact K)
    (hKO : ∀ p ∈ K, (complexPoint p.1 ![0, 0, p.2], p.2) ∈ O) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p ∈ K, ∀ a b : ℝ, |a| ≤ ε → |b| ≤ ε →
      (complexPoint p.1 ![a, b, p.2], p.2) ∈ O := by
  have hφ : Continuous fun q : (ℝ × ℝ) × (Fin 3 → ℝ) × ℝ =>
      (complexPoint q.2.1 ![q.1.1, q.1.2, q.2.2], q.2.2) :=
    (continuous_complexPoint (by fun_prop) (by fun_prop)).prodMk (by fun_prop)
  have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ p ∈ K, (complexPoint p.1 ![q.1, q.2, p.2], p.2) ∈ O :=
    hK.eventually_forall_of_forall_eventually fun p hp =>
      hφ.continuousAt.eventually_mem (hO.mem_nhds (hKO p hp))
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1 h2
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε p hp a b ha hb
  refine h3 (y := (a, b)) ?_ p hp
  rw [dist_zero_right, Prod.norm_def]
  exact (max_le ha hb).trans_lt hε.2

/-- The points and heights at which the exponent is below a bound. -/
theorem isOpen_re_sub_lt (hU : IsOpen U) (hf : ContinuousOn f U) (V : ℝ) :
    IsOpen {q : (Fin 3 → ℂ) × ℝ | q.1 ∈ U ∧ (f q.1).re - 2 * π * |q.2| < V} := by
  have h1 : ContinuousOn (fun q : (Fin 3 → ℂ) × ℝ => (f q.1).re - 2 * π * |q.2|) (U ×ˢ univ) :=
    ((continuous_re.comp_continuousOn hf).comp continuousOn_fst fun q hq => hq.1).sub (by fun_prop)
  convert h1.isOpen_inter_preimage (hU.prod isOpen_univ) (isOpen_Iio (a := V)) using 1
  ext q
  simp

/-- The integrals over the moved cubes add up to an integral over their union. -/
theorem sum_cellIntegral {N : ℕ} {S : Finset (Fin 3 → ℤ)} {Y : Fin 3 → ℝ} {F : (Fin 3 → ℂ) → ℂ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (hN : 0 < N) (hY : ∀ i, 0 < Y i)
    (hF : DifferentiableOn ℂ F U) (hmem : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ y ∈ Icc (-Y) Y,
      complexPoint x y ∈ U) :
    ∑ k ∈ S, cellIntegral N Y F k σ τ = ∫ x in ⋃ k ∈ S, cell N k,
      F (complexPoint x ![-(σ * Y 0), -(τ * Y 1), 0]) *
        (doubleKernel N (x 0 - σ * Y 0 * I) * doubleKernel N (x 1 - τ * Y 1 * I)) := by
  have hsign : ∀ ρ : ℝ, ρ = 1 ∨ ρ = -1 → ∀ ε > 0, |-(ρ * ε)| ≤ ε ∧ ρ * -(ρ * ε) < 0 := by
    rintro ρ (rfl | rfl) ε hε <;> simp [abs_of_pos hε, hε]
  have h0 := hsign σ hσ (Y 0) (hY 0)
  have h1 := hsign τ hτ (Y 1) (hY 1)
  have hy : ![-(σ * Y 0), -(τ * Y 1), 0] ∈ Icc (-Y) Y := by
    constructor <;> intro i <;> fin_cases i
    exacts [(abs_le.1 h0.1).1, (abs_le.1 h1.1).1, neg_nonpos.2 (hY 2).le, (abs_le.1 h0.1).2,
      (abs_le.1 h1.1).2, (hY 2).le]
  refine sum_setIntegral_cell ?_
  have h2 := (differentiableOn_kernelProduct σ τ hN hF).continuousOn.comp
    (continuous_complexPoint (n := 3) continuous_id (continuous_const
      (y := ![-(σ * Y 0), -(τ * Y 1), 0]))).continuousOn (s := ⋃ k ∈ S, cell N k) fun x hx => by
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
        exact ⟨hmem k hk x hxk _ hy, by simpa [complexPoint_apply] using h0.2,
          by simpa [complexPoint_apply] using h1.2⟩
  refine h2.congr fun x _ => ?_
  simp [complexPoint_apply, sub_eq_add_neg]

/-- The sum over the cubes is a combination of four integrals up to a smaller exponential. -/
theorem exists_norm_sum_mixedDeriv_sub_le {S : ℕ → Finset (Fin 3 → ℤ)} {Y : Fin 3 → ℝ} {V : ℝ}
    (hY : ∀ i, 0 < Y i) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hF : ∀ᶠ N in atTop, DifferentiableOn ℂ (F N) U)
    (hlim : TendstoLocallyUniformlyOn (fun N z => F N z * cexp (-(N * f z))) A atTop U)
    (hB : IsCompact B)
    (hS : ∀ᶠ N in atTop, ∀ k, (k ∈ S N → cell N k ⊆ B) ∧ ((cell N k ∩ D).Nonempty → k ∈ S N))
    (hmem : ∀ x ∈ B, ∀ y ∈ Icc (-Y) Y, complexPoint x y ∈ U)
    (hside : ∀ x ∈ B, x ∉ interior D → ∀ y ∈ Icc (-Y) Y,
      (f (complexPoint x y)).re - 2 * π * |y 2| < V)
    (hline : ∀ x ∈ B, ∀ y ∈ Icc (-Y) Y, |y 2| = Y 2 →
      (f (complexPoint x y)).re - 2 * π * |y 2| < V) :
    ∃ C, ∃ v < V, ∀ᶠ N : ℕ in atTop,
      ‖(∑ k ∈ S N, mixedDeriv (F N) (complexPoint (cellCenter N k) 0)) -
        (2 * π * I * N ^ 2) ^ 2 * N * ∑ k ∈ S N, ∑ σ ∈ ({1, -1} : Finset ℝ),
          ∑ τ ∈ ({1, -1} : Finset ℝ), σ * τ * cellIntegral N Y (F N) k σ τ‖ ≤
        C * N ^ 6 * Real.exp (N * v) := by
  have hK : IsCompact (((B \ interior D) ×ˢ Icc (-Y) Y) ∪
      B ×ˢ (Icc (-Y) Y ∩ {y : Fin 3 → ℝ | |y 2| = Y 2})) :=
    ((hB.diff isOpen_interior).prod isCompact_Icc).union (hB.prod (isCompact_Icc.inter_right
      (isClosed_eq (by fun_prop) continuous_const)))
  obtain ⟨M, hM0, v, hv, hM⟩ := exists_norm_mul_exp_le hU hf (hF.mono fun N hN => hN.continuousOn)
    hlim hK (V := V) (by
      rintro p (hp | hp)
      exacts [hmem _ hp.1.1 _ hp.2, hmem _ hp.1 _ hp.2.1]) (by
      rintro p (hp | hp)
      exacts [hside _ hp.1.1 hp.1.2 _ hp.2, hline _ hp.1 _ hp.2.1 hp.2.2])
  refine ⟨volume.real B * (4000 * ∑ j, Y j) * M, v, hv, ?_⟩
  have hYN : ∀ᶠ N : ℕ in atTop, ∀ j, 1 ≤ 2 * N * Y j := eventually_all.2 fun j =>
    ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_mul_const
      (hY j)).eventually_ge_atTop 1
  have hyY : ∀ y : Fin 3 → ℝ, (∀ i, |y i| ≤ Y i) → y ∈ Icc (-Y) Y := fun y hy =>
    ⟨fun i => (abs_le.1 (hy i)).1, fun i => (abs_le.1 (hy i)).2⟩
  filter_upwards [hF, hM, hS, hYN, eventually_gt_atTop 0] with N hFN hMN hSN hYN hN
  refine (norm_sum_mixedDeriv_sub_le (B := M * Real.exp (N * v)) hU hFN hN hYN (S N)
    (fun k hk x hx y hy => hmem x ((hSN k).1 hk hx) y (hyY y hy)) (fun j x hx y hy _ => ?_)
    fun k hk x hx y hy hy2 => ?_).trans ?_
  · obtain ⟨⟨k, hk, hxk⟩, k', hk', hxk'⟩ := hx.exists_notMem
    have hxD : x ∉ interior D := fun hi => hk' ((hSN k').2 ⟨x, hxk', interior_subset hi⟩)
    exact hMN (x, y) (.inl ⟨⟨(hSN k).1 hk hxk, hxD⟩, hyY y hy⟩)
  · have h3 := hMN (x, y) (.inr ⟨(hSN k).1 hk hx, hyY y hy, hy2⟩)
    rwa [hy2] at h3
  · have hcard := card_le_of_cell_subset hN hB fun k hk => (hSN k).1 hk
    have hYs : 0 ≤ ∑ j, Y j := Finset.sum_nonneg fun j _ => (hY j).le
    calc _ ≤ volume.real B * N ^ 3 * (4000 * N ^ 3 * (∑ j, Y j) * (M * Real.exp (N * v))) := by
          gcongr
      _ = _ := by ring

/-- **The growth of a sum of mixed derivatives** over the cubes in a compact set `B`: the four
exponents have saddles above the same part `D` of `B` with the value `V`.  Outside `D` and at the
height `T` of the third variable the exponent is smaller than the real part of `V`. -/
theorem tendsto_sum_mixedDeriv {V : ℂ} {y x : ℝ → ℝ → Fin 3 → ℝ} {c : ℝ → ℝ → ℝ}
    {S : ℕ → Finset (Fin 3 → ℤ)} {T : ℝ} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hF : ∀ᶠ N in atTop, DifferentiableOn ℂ (F N) U)
    (hlim : TendstoLocallyUniformlyOn (fun N z => F N z * cexp (-(N * f z))) A atTop U)
    (hB : IsCompact B) (h : ∀ σ ∈ ({1, -1} : Finset ℝ), ∀ τ ∈ ({1, -1} : Finset ℝ),
      IsSaddleAbove (linePotential f σ τ) U B D 0 (y σ τ) (x σ τ) (c σ τ) ∧
        σ * y σ τ 0 < 0 ∧ τ * y σ τ 1 < 0 ∧
        ∀ N : ℕ, cexp (N * linePotential f σ τ (complexPoint (x σ τ) (y σ τ))) = cexp (N * V))
    (hS : ∀ᶠ N in atTop, ∀ k, (k ∈ S N → cell N k ⊆ B) ∧ ((cell N k ∩ D).Nonempty → k ∈ S N))
    (hT : 0 < T) (hTU : ∀ x ∈ B, ∀ t ∈ Icc (-T) T, complexPoint x ![0, 0, t] ∈ U)
    (hside : ∀ x ∈ B, x ∉ interior D → ∀ t ∈ Icc (-T) T,
      (f (complexPoint x ![0, 0, t])).re - 2 * π * |t| < V.re)
    (hline : ∀ x ∈ B, ∀ t : ℝ, |t| = T → (f (complexPoint x ![0, 0, t])).re - 2 * π * |t| < V.re) :
    Tendsto (fun N : ℕ => ((√N ^ 3 : ℝ) : ℂ) *
        (∑ k ∈ S N, mixedDeriv (F N) (complexPoint (cellCenter N k) 0)) /
        ((2 * π * I * N ^ 2) ^ 2 * N * cexp (N * V))) atTop
      (𝓝 (∑ σ ∈ ({1, -1} : Finset ℝ), ∑ τ ∈ ({1, -1} : Finset ℝ),
        σ * τ * lineContribution f A σ τ (complexPoint (x σ τ) (y σ τ)))) := by
  have hsign : ∀ σ ∈ ({1, -1} : Finset ℝ), σ = 1 ∨ σ = -1 := fun σ hσ => by simpa using hσ
  have hA : ContinuousOn A U := hlim.continuousOn (hF.mono fun N hN =>
    hN.continuousOn.mul (continuousOn_const.mul hf).neg.cexp).frequently
  have hE : ∀ᶠ N in atTop, MeasurableSet (⋃ k ∈ S N, cell N k) ∧ D ⊆ ⋃ k ∈ S N, cell N k ∧
      ⋃ k ∈ S N, cell N k ⊆ B := by
    filter_upwards [hS, eventually_gt_atTop 0] with N hN hN0
    refine ⟨(isCompact_biUnion_cell N (S N)).measurableSet, fun z hz => ?_,
      iUnion₂_subset fun k hk => (hN k).1 hk⟩
    obtain ⟨k, hk⟩ := exists_mem_cell hN0 z
    exact mem_biUnion ((hN k).2 ⟨z, hk, hz⟩) hk
  -- the heights of the first two variables
  have hlines := (Finset.eventually_all ({1, -1} : Finset ℝ)).2 fun σ hσ =>
    (Finset.eventually_all ({1, -1} : Finset ℝ)).2 fun τ hτ =>
      (h σ hσ τ hτ).1.eventually_tendsto_line (hsign σ hσ) (hsign τ hτ) (h σ hσ τ hτ).2.1
        (h σ hσ τ hτ).2.2.1 hE hF hA hlim
  have hclosed : IsClosed {t : ℝ | |t| = T} := isClosed_eq continuous_abs continuous_const
  have hbase := eventually_small_heights (hU.prod isOpen_univ) (hB.prod (isCompact_Icc
    (a := -T) (b := T))) fun p hp => ⟨hTU p.1 hp.1 p.2 hp.2, mem_univ _⟩
  have hside' := eventually_small_heights (isOpen_re_sub_lt hU hf V.re)
    ((hB.diff isOpen_interior).prod (isCompact_Icc (a := -T) (b := T))) fun p hp =>
      ⟨hTU p.1 hp.1.1 p.2 hp.2, hside p.1 hp.1.1 hp.1.2 p.2 hp.2⟩
  have hline' := eventually_small_heights (isOpen_re_sub_lt hU hf V.re)
    (hB.prod (isCompact_Icc.of_isClosed_subset hclosed fun t ht => abs_le.1 (le_of_eq ht)))
      fun p hp => ⟨hTU p.1 hp.1 p.2 (abs_le.1 (le_of_eq hp.2)), hline p.1 hp.1 p.2 hp.2⟩
  obtain ⟨ε, hε, hlinesε, hbaseε, hsideε, hlineε⟩ :=
    (eventually_mem_nhdsWithin.and (hlines.and (hbase.and (hside'.and hline')))).exists
  replace hε : 0 < ε := hε
  set Y : Fin 3 → ℝ := ![ε, ε, T]
  have hY : ∀ i, 0 < Y i := fun i => by fin_cases i <;> simp [Y, hε, hT]
  have ey : ∀ y : Fin 3 → ℝ, ![y 0, y 1, y 2] = y := fun y => by ext i; fin_cases i <;> rfl
  have hYle : ∀ y ∈ Icc (-Y) Y, |y 0| ≤ ε ∧ |y 1| ≤ ε ∧ y 2 ∈ Icc (-T) T := fun y hy =>
    ⟨abs_le.2 ⟨hy.1 0, hy.2 0⟩, abs_le.2 ⟨hy.1 1, hy.2 1⟩, hy.1 2, hy.2 2⟩
  have hmem : ∀ x ∈ B, ∀ y ∈ Icc (-Y) Y, complexPoint x y ∈ U := fun x hx y hy => by
    obtain ⟨h0, h1, h2⟩ := hYle y hy
    simpa only [ey] using (hbaseε (x, y 2) ⟨hx, h2⟩ (y 0) (y 1) h0 h1).1
  -- the sum as four integrals
  obtain ⟨C, v, hv, hsum⟩ := exists_norm_sum_mixedDeriv_sub_le hY hU hf hF hlim hB hS hmem
    (fun x hx hxD y hy => by
      obtain ⟨h0, h1, h2⟩ := hYle y hy
      simpa only [ey] using (hsideε (x, y 2) ⟨⟨hx, hxD⟩, h2⟩ (y 0) (y 1) h0 h1).2)
    (fun x hx y hy hy2 => by
      obtain ⟨h0, h1, h2⟩ := hYle y hy
      simpa only [ey] using (hlineε (x, y 2) ⟨hx, hy2⟩ (y 0) (y 1) h0 h1).2)
  have hmain : Tendsto (fun N : ℕ => ((√N ^ 3 : ℝ) : ℂ) * (∑ k ∈ S N, ∑ σ ∈ ({1, -1} : Finset ℝ),
      ∑ τ ∈ ({1, -1} : Finset ℝ), σ * τ * cellIntegral N Y (F N) k σ τ) / cexp (N * V)) atTop
      (𝓝 (∑ σ ∈ ({1, -1} : Finset ℝ), ∑ τ ∈ ({1, -1} : Finset ℝ),
        σ * τ * lineContribution f A σ τ (complexPoint (x σ τ) (y σ τ)))) := by
    refine (tendsto_finsetSum ({1, -1} : Finset ℝ) fun σ hσ =>
      tendsto_finsetSum ({1, -1} : Finset ℝ) fun τ hτ =>
        (hlinesε σ hσ τ hτ).const_mul ((σ : ℂ) * τ)).congr' ?_
    filter_upwards [hF, hS, eventually_gt_atTop 0] with N hFN hSN hN
    have h2 : ∑ k ∈ S N, ∑ σ ∈ ({1, -1} : Finset ℝ), ∑ τ ∈ ({1, -1} : Finset ℝ),
        σ * τ * cellIntegral N Y (F N) k σ τ = ∑ σ ∈ ({1, -1} : Finset ℝ),
          ∑ τ ∈ ({1, -1} : Finset ℝ), (σ : ℂ) * τ * ∑ k ∈ S N, cellIntegral N Y (F N) k σ τ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ => (Finset.mul_sum _ _ _).symm
    rw [h2, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [sum_cellIntegral (hsign σ hσ) (hsign τ hτ) hN hY hFN fun k hk x hx =>
      hmem x ((hSN k).1 hk hx), (h σ hσ τ hτ).2.2.2 N]
    simp only [Y, Matrix.cons_val]
    ring
  have herr : Tendsto (fun N : ℕ => ((√N ^ 3 : ℝ) : ℂ) *
      ((∑ k ∈ S N, mixedDeriv (F N) (complexPoint (cellCenter N k) 0)) -
        (2 * π * I * N ^ 2) ^ 2 * N * ∑ k ∈ S N, ∑ σ ∈ ({1, -1} : Finset ℝ),
          ∑ τ ∈ ({1, -1} : Finset ℝ), σ * τ * cellIntegral N Y (F N) k σ τ) /
        ((2 * π * I * N ^ 2) ^ 2 * N * cexp (N * V))) atTop (𝓝 0) := by
    have h3 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (V.re - v) (sub_pos.2 hv)).comp
      tendsto_natCast_atTop_atTop).const_mul |C|
    rw [mul_zero] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hsum, eventually_gt_atTop 0] with N hsumN hN
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
    have h4 : ‖(2 * π * I * N ^ 2) ^ 2 * (N : ℂ)‖ = 4 * π ^ 2 * N ^ 5 := by
      simp [abs_of_pos Real.pi_pos]
      ring
    have h5 : ‖((√N ^ 3 : ℝ) : ℂ)‖ ≤ N * N := by
      rw [norm_real, Real.norm_of_nonneg (by positivity), pow_succ', Real.sq_sqrt (by positivity)]
      gcongr
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have h6 : (1 : ℝ) ≤ 4 * π ^ 2 := by nlinarith [Real.two_le_pi]
    rw [norm_div, norm_mul, norm_mul ((2 * π * I * N ^ 2) ^ 2 * (N : ℂ)), norm_exp, h4,
      ← ofReal_natCast, re_ofReal_mul, div_le_iff₀ (by positivity)]
    calc _ ≤ (N * N : ℝ) * (|C| * N ^ 6 * Real.exp (N * v)) :=
          mul_le_mul h5 (hsumN.trans (by gcongr; exact le_abs_self C)) (norm_nonneg _)
            (by positivity)
      _ = |C| * (N ^ 3 * Real.exp (-(V.re - v) * N)) * (1 * N ^ 5 * Real.exp (N * V.re)) := by
          rw [show (N : ℝ) * v = -(V.re - v) * N + N * V.re by ring, Real.exp_add]
          ring
      _ ≤ _ := by
          rw [Function.comp_apply, ← Real.rpow_natCast (N : ℝ) 3]
          norm_num only [Nat.cast_ofNat]
          gcongr
  have hadd := hmain.add herr
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hc : (2 * π * I * N ^ 2) ^ 2 * (N : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, hN.ne', I_ne_zero]
  have he := exp_ne_zero (N * V)
  generalize (2 * π * I * N ^ 2) ^ 2 * (N : ℂ) = C at hc ⊢
  generalize cexp (N * V) = e at he ⊢
  field_simp
  ring

end KashaevVolumeConjecture.LatticeSaddle

end
