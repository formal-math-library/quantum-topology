import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.DilogContinuation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.SumExpansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Expansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.UpperRate

/-!
# The expansion of a q-Pochhammer sum continued across the facets

A symbol to a negative power continues across the facet where its index is negative: its power of
`contDilog` is entire there and vanishes at the negative indices.  The continued summand grows at
most like `exp (N upperRate)`, so bounds of the continued rate on a region that may reach beyond
the facets give the expansion at a saddle of the potential, on a contour of affine height.

## Main definitions

* `DilogData.continuation`: the continued summand, without the prefactor.
* `DilogData.contDomain`: where it is holomorphic.

## Main results

* `DilogData.continuation_eq_exp`: on the domain it is the exponential of the exponent.
* `DilogData.eventually_norm_continuation_le`: its growth.
* `DilogData.exists_hasExpansion_continuation`: the expansion.
-/

noncomputable section

open Complex Finset Canon Canon.QuantumDilog Filter Topology Asymptotics
open Canon.FiveTwo (strip isOpen_strip logTerm)
open scoped Real Matrix

namespace VolumeConjecture.Expansion

/-- The real part of the classical dilogarithm, continued to `-1/2 < Re t < 1`. -/
def dilogRate (t : ℂ) : ℝ := termHeight t.re t.im + π * (t.re - 1 / 2) * t.im

/-- The rate is continuous. -/
theorem continuousOn_dilogRate :
    ContinuousOn dilogRate {t : ℂ | -(1 / 2) < t.re ∧ t.re < 1} :=
  (continuousOn_termHeight.comp (f := fun t : ℂ => (t.re, t.im)) (by fun_prop)
    fun t ht => ⟨⟨ht.1, by linarith [ht.2]⟩, Set.mem_univ _⟩).add (by fun_prop)

/-- On the strip it is the real part of the normalised dilogarithm. -/
theorem re_dilog_eq_dilogRate {t : ℂ} (h₀ : 0 < t.re) (h₁ : t.re < 1) :
    (dilog t).re = dilogRate t + (dilog (1 / 2)).re := by
  have h := re_dilog_sub_half h₀ h₁ t.im
  rw [re_add_im, sub_re] at h
  rw [dilogRate]
  linarith

/-- Left of the strip it is the value at `t + 1` with the modulus of `1 + exp (2 π i N t)`. -/
theorem re_dilog_add_one_eq_dilogRate {t : ℂ} (h₀ : -(1 / 2) < t.re) (h₁ : t.re < 0) :
    (dilog (t + 1)).re + max 0 (-(2 * π * t.im)) = dilogRate t + (dilog (1 / 2)).re := by
  have h := re_dilog_eq_dilogRate (t := t + 1) (by simp; linarith) (by simp; linarith)
  have e := termHeight_neg_left (a := -t.re) ⟨by linarith, by linarith⟩ t.im
  have e' := termHeight_one_sub (a := -t.re) ⟨by linarith, by linarith⟩ t.im
  rw [neg_neg] at e
  rw [sub_neg_eq_add, add_comm] at e'
  simp only [dilogRate, add_re, one_re, add_im, one_im, add_zero] at h ⊢
  rcases le_total 0 t.im with hb | hb
  · rw [abs_of_nonneg hb] at e
    rw [max_eq_left (by nlinarith [Real.pi_pos])]
    linarith
  · rw [abs_of_nonpos hb] at e
    rw [max_eq_right (by nlinarith [Real.pi_pos])]
    linarith

namespace DilogData

variable {n : ℕ} (D : DilogData n)

/-- The continued summand, without the prefactor. -/
def continuation (N : ℕ) (z : Fin n → ℂ) : ℂ :=
  exp (2 * π * I / N * D.phase N fun i => N * z i - 1 / 2) *
    ∏ j, (contDilog N ((D.term j).arg z + (D.term j).shift / N) *
      exp (-(N * dilog (1 / 2)))) ^ (-(D.term j).sign)

/-- The strip of a symbol, longer to the left if the power is not positive. -/
def contStrip (j : Fin D.numTerms) : Set ℂ :=
  {t | (if 0 < (D.term j).sign then 0 else -(1 / 2) : ℝ) < t.re ∧ t.re < 1}

/-- The domain of the continued summand. -/
def contDomain : Set (Fin n → ℂ) := {z | ∀ j, (D.term j).arg z ∈ D.contStrip j}

theorem isOpen_contStrip (j : Fin D.numTerms) : IsOpen (D.contStrip j) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem isOpen_contDomain : IsOpen D.contDomain := by
  simp only [contDomain, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    (D.isOpen_contStrip j).preimage (D.term j).differentiable_arg.continuous

theorem contDomain_subset_upper :
    D.contDomain ⊆ {z | ∀ j, ((D.term j).arg z).re ∈ Set.Ioo (-(1 / 2) : ℝ) (3 / 2)} :=
  fun z hz j => by
    obtain ⟨h1, h2⟩ := hz j
    constructor <;> [split at h1; skip] <;> linarith

/-- Where all displaced arguments lie in the strip, the continued summand is the exponential of
the exponent. -/
theorem continuation_eq_exp {N : ℕ} (hN : 0 < N) {z : Fin n → ℂ}
    (hz : ∀ j, (D.term j).arg z + (D.term j).shift / N ∈ strip) :
    D.continuation N z = exp (D.exponent N z) := by
  rw [continuation, prod_congr rfl fun j _ => by
    rw [contDilog_of_re_pos hN (hz j).1 (hz j).2, ← exp_add, ← exp_int_mul],
    ← exp_sum, ← exp_add, exponent, add_comm]
  congr 2
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by push_cast; ring

/-- The continued summand is eventually holomorphic inside a compact subset of the domain. -/
theorem eventually_differentiableOn_continuation {U Z : Set (Fin n → ℂ)} (hZ : IsCompact Z)
    (hZU : Z ⊆ D.contDomain) (hU : U ⊆ Z) :
    ∀ᶠ N : ℕ in atTop, DifferentiableOn ℂ (D.continuation N) U := by
  filter_upwards [eventually_all.2 fun j => eventually_add_div_mem (D.isOpen_contStrip j)
    (hZ.image (D.term j).differentiable_arg.continuous)
    (Set.image_subset_iff.2 fun z hz => hZU hz j) (D.term j).shift, eventually_ge_atTop 2]
    with N hmem hN
  refine DifferentiableOn.fun_mul (Differentiable.differentiableOn (by unfold phase; fun_prop)) ?_
  have hfac : ∀ j, DifferentiableOn ℂ (fun z =>
      (contDilog N ((D.term j).arg z + (D.term j).shift / N) *
        exp (-(N * dilog (1 / 2)))) ^ (-(D.term j).sign)) U := fun j => by
    have hd : DifferentiableOn ℂ (fun z => contDilog N ((D.term j).arg z + (D.term j).shift / N) *
        exp (-(N * dilog (1 / 2)))) U :=
      ((differentiableOn_contDilog hN).comp
        ((D.term j).differentiable_arg.add_const _).differentiableOn
        fun z hz => (hmem j _ ⟨z, hU hz, rfl⟩).2).mul_const _
    refine DifferentiableOn.zpow hd ?_
    rcases lt_or_ge 0 (D.term j).sign with hs | hs
    · refine Or.inl fun z hz => mul_ne_zero ?_ (exp_ne_zero _)
      obtain ⟨h1, h2⟩ := hmem j _ ⟨z, hU hz, rfl⟩
      rw [if_pos hs] at h1
      rw [contDilog_of_re_pos (by omega) h1 h2]
      exact exp_ne_zero _
    · exact Or.inr (by omega)
  exact fun z hz => (HasFDerivWithinAt.finsetProd fun j _ =>
    (hfac j z hz).hasFDerivWithinAt).differentiableWithinAt

/-- The growth of one factor. -/
theorem eventually_norm_factor_le (j : Fin D.numTerms) {Z : Set (Fin n → ℂ)} (hZ : IsCompact Z)
    (hZU : Z ⊆ D.contDomain) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Z,
      ‖(contDilog N ((D.term j).arg z + (D.term j).shift / N) *
        exp (-(N * dilog (1 / 2)))) ^ (-(D.term j).sign)‖ ≤
        Real.exp (N * (-((D.term j).sign : ℝ) * dilogRate ((D.term j).arg z) + ε)) := by
  have hZ' := hZ.image (D.term j).differentiable_arg.continuous
  have hsub : (D.term j).arg '' Z ⊆ D.contStrip j := Set.image_subset_iff.2 fun z hz => hZU hz j
  have hhalf : ∀ N : ℕ, ‖exp (-(N * dilog (1 / 2)))‖ =
      Real.exp (-(N * (dilog (1 / 2)).re)) := fun N => by simp [norm_exp]
  rcases le_or_gt (D.term j).sign 0 with hs | hs
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hs)
    have hk' : -((D.term j).sign : ℝ) = k := by exact_mod_cast hk
    rw [contStrip, if_neg (not_lt.2 hs)] at hsub
    filter_upwards [eventually_norm_contDilog_le (l := -(1 / 2)) (by norm_num) hZ' hsub
      (E := fun t => dilogRate t + (dilog (1 / 2)).re)
      (continuousOn_dilogRate.add continuousOn_const)
      (fun t h₀ h₁ => (re_dilog_eq_dilogRate h₀ h₁).le)
      (fun t h₀ h₁ => (re_dilog_add_one_eq_dilogRate h₀ h₁).le) (D.term j).shift
      (show 0 < ε / (k + 1) by positivity)] with N hN z hz
    rw [hk, zpow_natCast, norm_pow, norm_mul, hhalf]
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (hN _ ⟨z, hz, rfl⟩) (Real.exp_pos _).le) k).trans ?_
    rw [← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp, hk']
    have : (k : ℝ) * (ε / (k + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) N)]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hs.le
    have hk' : ((D.term j).sign : ℝ) = k := by exact_mod_cast hk
    rw [contStrip, if_pos hs] at hsub
    obtain ⟨δ, hδ, hδsub⟩ := hZ'.exists_cthickening_subset_open isOpen_strip hsub
    obtain ⟨a, B, ha, hab⟩ := exists_substrip hδsub hZ'.cthickening
    obtain ⟨C, hC⟩ := norm_qdilog_sub_le ha B
    obtain ⟨η, hη, hηE⟩ := Metric.uniformContinuousOn_iff.1
      (hZ'.cthickening.uniformContinuousOn_of_continuous
        (continuous_re.comp_continuousOn (differentiableOn_dilog.continuousOn.mono hδsub)))
      (ε / (2 * (k + 1))) (by positivity)
    have hlim := fun x : ℝ => (tendsto_const_nhds (x := x)).div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [(hlim ‖(D.term j).shift‖).eventually_lt_const (lt_min hδ hη),
      (hlim |C|).eventually_le_const (show 0 < ε / (2 * (k + 1)) by positivity),
      eventually_ge_atTop 2] with N hsh hCN hN z hz
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (by omega)
    set t := (D.term j).arg z
    set w := t + (D.term j).shift / N with hw
    have hd : dist w t < min δ η := by simpa [w, dist_eq_norm] using hsh
    have hwZ : w ∈ Metric.cthickening δ ((D.term j).arg '' Z) :=
      Metric.mem_cthickening_of_dist_le w t δ _ ⟨z, hz, rfl⟩ (hd.le.trans (min_le_left _ _))
    obtain ⟨h1, h2, h3⟩ := hab w hwZ
    have hq := (abs_re_le_norm _).trans (hC N hN w h1 h2 h3)
    have hr := hηE w hwZ t (Metric.self_subset_cthickening _ ⟨z, hz, rfl⟩)
      (hd.trans_le (min_le_right _ _))
    have ht : t ∈ strip := hsub ⟨z, hz, rfl⟩
    rw [Real.dist_eq] at hr
    simp only [Function.comp_apply, re_dilog_eq_dilogRate ht.1 ht.2] at hr
    rw [hk, zpow_neg, zpow_natCast, contDilog_of_re_pos (by omega) (ha.trans_le h1) (by linarith),
      ← exp_add, ← exp_nat_mul, ← exp_neg, norm_exp, Real.exp_le_exp, Int.cast_natCast]
    rw [sub_re, show ((N : ℂ) * dilog w).re = N * (dilog w).re by simp] at hq
    have hCN' : C / N ≤ N * (ε / (2 * (k + 1))) :=
      ((div_le_div_of_nonneg_right (le_abs_self C) hN'.le).trans hCN).trans
        (le_mul_of_one_le_left (by positivity) hN1)
    have hq' : (qdilog N w).re - N * (dilog (1 / 2)).re ≥
        N * (dilogRate t - 2 * (ε / (2 * (k + 1)))) := by
      nlinarith [(abs_le.1 hq).1, mul_lt_mul_of_pos_left (abs_lt.1 hr).1 hN']
    have hkε : (k : ℝ) * (2 * (ε / (2 * (k + 1)))) ≤ ε := by
      rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    simp only [neg_re, natCast_re, natCast_im, mul_re, zero_mul, sub_zero, add_re]
    nlinarith [mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hkε hN'.le]

/-- The continued rate by terms. -/
theorem upperRate_eq (z : Fin n → ℂ) :
    D.upperRate z = ∑ j, -((D.term j).sign : ℝ) * dilogRate ((D.term j).arg z) +
      (2 * π * I * (∑ i, ∑ j, (D.quad i j : ℂ) * z i * z j +
        ∑ i, (D.linN i : ℂ) * z i)).re := by
  have harg : ∀ j, ((D.term j).arg z).re = (D.term j).realArg (fun i => (z i).re) ∧
      ((D.term j).arg z).im = (D.term j).dir fun i => (z i).im := fun j => by
    have h := (D.term j).arg_complexPoint (fun i => (z i).re) fun i => (z i).im
    rw [show complexPoint (fun i => (z i).re) (fun i => (z i).im) = z from
      funext fun i => by simp [re_add_im]] at h
    constructor <;> simp [h]
  simp only [upperRate, slope, dilogRate, mul_add, sum_add_distrib, ← (harg _).1, ← (harg _).2]
  simp [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im]
  ring_nf
  simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul]
  ring_nf

/-- **The growth of the continued summand.** -/
theorem eventually_norm_continuation_le {Z : Set (Fin n → ℂ)} (hZU : Z ⊆ D.contDomain)
    (hZ : IsCompact Z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Z,
      ‖D.continuation N z‖ ≤ Real.exp (N * (D.upperRate z + ε)) := by
  set e := ε / (2 * (D.numTerms + 1)) with he
  have he0 : 0 < e := by positivity
  obtain ⟨P, hP⟩ := hZ.exists_bound_of_continuousOn (f := fun z => D.phaseCoeff 0 z)
    (by unfold phaseCoeff; fun_prop)
  filter_upwards [eventually_all.2 fun j => D.eventually_norm_factor_le j hZ hZU he0,
    eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((|P| + ‖D.phaseCoeff 1 0‖) / (ε / 2))]
    with N hN hN1 hNP z hz
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN1
  rw [continuation, norm_mul, norm_prod, norm_exp, D.two_pi_I_div_mul_phase hN1 z]
  refine (mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _)
    fun j _ => hN j z hz) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, ← mul_sum, D.upperRate_eq,
    sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, add_re, add_re,
    show ∀ w : ℂ, ((N : ℂ) * w).re = N * w.re from fun w => by simp]
  have h1 := (re_le_norm _).trans ((hP z hz).trans (le_abs_self P))
  have h2 : (D.phaseCoeff 1 0 / (N : ℂ)).re ≤ ‖D.phaseCoeff 1 0‖ := by
    refine (re_le_norm _).trans ?_
    rw [norm_div, Complex.norm_natCast]
    exact div_le_self (norm_nonneg _) (Nat.one_le_cast.2 hN1)
  rw [div_le_iff₀ (by positivity)] at hNP
  have h3 : (D.numTerms : ℝ) * e ≤ ε / 2 := by
    rw [he, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hN'.le]

/-- **The expansion of the continued sum at a saddle.** The contour is the plane of heights
`v + A (x - x₀)`; `u` differs negligibly from the prefactor times the continued sum over the
lattice points of `K`. -/
theorem exists_hasExpansion_continuation {x₀ v : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {K : Set (Fin n → ℝ)} {Y : Fin n → ℝ} {c : ℝ} {T : ℕ → Finset (Fin n → ℤ)} {u : ℕ → ℂ}
    (hK : IsCompact K) (hY : ∀ j, 0 < Y j)
    (hinner : ∀ x ∈ K, ∀ j, ((D.term j).realArg x : ℂ) ∈ D.contStrip j)
    (hz₀ : complexPoint x₀ v ∈ D.domain) (hgrad : ∀ i, D.gradient (complexPoint x₀ v) i = 0)
    (hint : x₀ ∈ interior K)
    (hfront : ∀ x ∈ frontier K,
      D.upperRate (complexPoint x 0) < (D.potential (complexPoint x₀ v)).re)
    (hline : ∀ x ∈ K, ∀ j y, |y| = Y j →
      D.upperRate (complexPoint x (Pi.single j y)) - 2 * π * Y j <
        (D.potential (complexPoint x₀ v)).re)
    (hside : ∀ x ∈ frontier K, ∀ j y, |y| ≤ Y j →
      D.upperRate (complexPoint x (Pi.single j y)) - 2 * π * |y| <
        (D.potential (complexPoint x₀ v)).re)
    (hseg : ∀ x ∈ frontier K, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      D.upperRate (complexPoint x (s • (v + A *ᵥ (x - x₀)))) <
        (D.potential (complexPoint x₀ v)).re)
    (hlt : ∀ x ∈ K, x ≠ x₀ → D.upperRate (complexPoint x (v + A *ᵥ (x - x₀))) <
      (D.potential (complexPoint x₀ v)).re)
    (hc : 0 < c) (hnear : ∀ᶠ x in 𝓝 x₀, D.upperRate (complexPoint x (v + A *ᵥ (x - x₀))) ≤
      (D.potential (complexPoint x₀ v)).re - c * ‖x - x₀‖ ^ 2)
    (hdet : (1 + Complex.I • A.map Complex.ofReal).det ≠ 0) (hσ : D.signSum + n = 3)
    (hT : ∀ᶠ N in atTop, ∀ k, k ∈ T N ↔ cellCenter N k ∈ K)
    (hu : IsNegligible fun N => (u N -
      D.prefactor N * ∑ k ∈ T N, D.continuation N (complexPoint (cellCenter N k) 0)) /
        exp (N * D.rate (complexPoint x₀ v))) :
    ∃ a : ℕ → ℂ, a 0 ≠ 0 ∧ HasExpansion (fun N : ℕ => u N /
      (exp (N * D.rate (complexPoint x₀ v)) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) a := by
  set z₀ := complexPoint x₀ v with hz₀def
  set yv : (Fin n → ℝ) → Fin n → ℝ := fun x => v + A *ᵥ (x - x₀)
  have hmem : ∀ x ∈ K, ∀ w, complexPoint x w ∈ D.contDomain := fun x hx w j => by
    obtain ⟨h1, h2⟩ := hinner x hx j
    rw [ofReal_re] at h1 h2
    simpa [contStrip, DilogTerm.arg_complexPoint] using And.intro h1 h2
  set L : Set (Fin n → ℂ) := (⋃ j : Fin n, (fun q : (Fin n → ℝ) × ℝ =>
      complexPoint q.1 (Pi.single j q.2)) '' K ×ˢ Set.Icc (-Y j) (Y j)) ∪
    (fun q : (Fin n → ℝ) × ℝ => complexPoint q.1 (q.2 • yv q.1)) '' K ×ˢ Set.Icc (0 : ℝ) 1
  have hyv : Continuous yv :=
    continuous_const.add (Continuous.matrix_mulVec continuous_const (by fun_prop))
  have hL : IsCompact L := (isCompact_iUnion fun j => (hK.prod isCompact_Icc).image
    (continuous_complexPoint continuous_fst ((continuous_single j).comp continuous_snd))).union
    ((hK.prod isCompact_Icc).image
      (continuous_complexPoint continuous_fst
        (continuous_snd.smul (hyv.comp continuous_fst))))
  have hLU : L ⊆ D.contDomain := by
    rintro z (hz | ⟨q, hq, rfl⟩)
    · obtain ⟨j, q, hq, rfl⟩ := Set.mem_iUnion.1 hz
      exact hmem _ hq.1 _
    · exact hmem _ hq.1 _
  obtain ⟨δ, hδ, hδU⟩ := hL.exists_cthickening_subset_open D.isOpen_contDomain hLU
  set U := Metric.thickening δ L
  have hUU : U ⊆ D.contDomain := (Metric.thickening_subset_cthickening _ _).trans hδU
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 D.isOpen_domain z₀ hz₀
  set V := Metric.ball z₀ (r / 2)
  have hVD : V ⊆ D.domain := (Metric.ball_subset_ball (by linarith)).trans hrD
  have hcl : Metric.closedBall z₀ (r / 2) ⊆ D.domain :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrD
  have hVo : z₀ ∈ V := Metric.mem_ball_self (half_pos hr)
  have hhV := D.eventually_differentiableOn_exponent (isCompact_closedBall z₀ (r / 2)) hcl
    (Metric.ball_subset_closedBall : V ⊆ _)
  have hfg : ∀ᶠ z in 𝓝 z₀, ∀ q, HasDerivAt (fun t : ℂ => D.potential (z + t • q))
      (∑ i, D.gradient z i * q i) 0 := by
    filter_upwards [D.isOpen_domain.mem_nhds hz₀] with z hz q
    simpa [lineDeriv_eq_sum] using D.hasDerivAt_potential_line (z := z) (q := q) (t := 0)
      (by simpa using hz)
  have hf : DifferentiableOn ℂ D.potential V := D.differentiableOn_potential.mono hVD
  have hcrit := fderiv_eq_zero_of_gradient Metric.isOpen_ball hVo hf hfg.self_of_nhds
    (funext hgrad)
  have hnear' : ∀ᶠ x in 𝓝 x₀, (D.potential (complexPoint x (yv x))).re ≤
      (D.potential z₀).re - c * ‖x - x₀‖ ^ 2 := by
    have ht : Tendsto (fun x => complexPoint x (yv x)) (𝓝 x₀) (𝓝 z₀) :=
      (continuous_complexPoint continuous_id hyv).tendsto' x₀ z₀ (by simp [yv, z₀])
    filter_upwards [hnear, ht.eventually (D.isOpen_domain.mem_nhds hz₀)] with x hx hxD
    exact (D.upperRate_eq_re_potential hxD).symm.trans_le hx
  obtain ⟨γ, hγ0, hγ⟩ := exists_affine_lattice_expansion_of_bound (A := A)
    (F := D.continuation) (E := D.upperRate) (Metric.isOpen_thickening : IsOpen U)
    (D.eventually_differentiableOn_continuation hL.cthickening hδU
      (Metric.thickening_subset_cthickening _ _))
    (D.continuousOn_upperRate.mono (hUU.trans D.contDomain_subset_upper))
    (fun Z hZU hZ ε hε => D.eventually_norm_continuation_le (hZU.trans hUU) hZ hε)
    Metric.isOpen_ball hVo hf (fun i => (D.differentiableOn_expCoeff i).mono hVD) hhV
    (D.hasExponentExpansion_exponent.mono hVD)
    (by
      filter_upwards [D.eventually_arg_add_mem (isCompact_closedBall z₀ (r / 2)) hcl,
        eventually_gt_atTop 0] with N hN hN0 z hz
      exact D.continuation_eq_exp hN0 (hN z (Metric.ball_subset_closedBall hz)))
    hK hY
    (fun x hx j y hy => Metric.self_subset_thickening hδ L
      (Or.inl (Set.mem_iUnion.2 ⟨j, (x, y), ⟨hx, abs_le.1 hy⟩, rfl⟩)))
    (fun x hx s hs => Metric.self_subset_thickening hδ L (Or.inr ⟨(x, s), ⟨hx, hs⟩, rfl⟩))
    hcrit hint hfront hline hside hseg hlt hc hnear' hT
  set M := 1 + Complex.I • A.map Complex.ofReal with hM
  have hS0 : {x : Fin n → ℝ | z₀ + M *ᵥ realVec x ∈ V ∧
      (D.potential (z₀ + M *ᵥ realVec x)).re ≤ (D.potential z₀).re - c * ‖x‖ ^ 2} ∈ 𝓝 0 := by
    have hcont : Continuous fun x : Fin n → ℝ => z₀ + M *ᵥ realVec x :=
      continuous_const.add (Continuous.matrix_mulVec continuous_const
        (continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)))
    filter_upwards [((by fun_prop : Continuous fun x : Fin n → ℝ => x₀ + x).tendsto' 0 x₀
      (add_zero _)).eventually hnear', (hcont.tendsto' 0 z₀ (by simp [realVec,
        Matrix.mulVec, dotProduct, funext_iff])).eventually (Metric.isOpen_ball.mem_nhds hVo)]
      with x hx hxV
    refine ⟨hxV, ?_⟩
    simp only [yv, add_sub_cancel_left] at hx
    rwa [← add_mulVec_realVec, ← hz₀def, ← hM] at hx
  have hne : γ 0 ≠ 0 := by
    rw [hγ0]
    exact mul_ne_zero hdet (mul_ne_zero (exp_ne_zero _)
      (integral_exp_saddleForm_mulVec_ne_zero Metric.isOpen_ball hVo hf hcrit hS0 hc M
        (fun x hx => hx.2) hfg fun q i => D.hasDerivAt_gradient hz₀ q i))
  obtain ⟨b, hb0, hb⟩ := D.exists_hasExpansion_prefactor
  have hσ' : (D.signSum : ℝ) / 2 + (n : ℝ) / 2 = 3 / 2 := by
    have : (D.signSum : ℝ) + n = 3 := by exact_mod_cast hσ
    linarith
  have hu' : IsNegligible fun N => (u N - exp (N * -(D.signSum * (π * I / 8))) *
      (D.prefactor N / (exp (N * -(D.signSum * (π * I / 8))) *
        ((Real.sqrt N : ℝ) : ℂ) ^ D.signSum)) * ((N : ℝ) ^ ((D.signSum : ℝ) / 2) : ℝ) *
      ∑ k ∈ T N, D.continuation N (complexPoint (cellCenter N k) 0)) /
        exp (N * (-(D.signSum * (π * I / 8)) + D.potential z₀)) := fun m => by
    refine (hu m).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with N hN0
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    have hpow : (((N : ℝ) ^ ((D.signSum : ℝ) / 2) : ℝ) : ℂ) =
        ((Real.sqrt N : ℝ) : ℂ) ^ D.signSum := by
      rw [← ofReal_zpow, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hN'.le]
      ring_nf
    have hne' : ((Real.sqrt N : ℝ) : ℂ) ^ D.signSum ≠ 0 :=
      zpow_ne_zero _ (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hN'))
    have hne'' := exp_ne_zero ((N : ℂ) * -(D.signSum * (π * I / 8)))
    simp only [rate, sub_eq_neg_add, hpow]
    field_simp
  obtain ⟨a, ha, -, hexpand⟩ := exists_hasExpansion_of_lattice
    (q := -(D.signSum * (π * I / 8))) (u := u) (z := D.potential z₀)
    (L := fun N => ∑ k ∈ T N, D.continuation N (complexPoint (cellCenter N k) 0)) hne
    (by simpa only [← sum_div] using hγ) hb hb0 hσ' hu'
  refine ⟨a, ha, ?_⟩
  simpa only [rate, sub_eq_neg_add] using hexpand

end DilogData

end VolumeConjecture.Expansion

end
