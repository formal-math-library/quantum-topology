import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Dominated
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The algebra of expansions in inverse powers of `N`

A sequence has the expansion `a` if for every `n` its difference with `∑ i < n, a i N⁻ⁱ` is
`O(N⁻ⁿ)`.  Such sequences are closed under sums, products and composition with analytic
functions, such as the exponential; a superpolynomially small term changes no coefficient, and an
expansion with `a 0 ≠ 0` has the normal form `a 0 (1 + ∑ κ i ħⁱ)`, `ħ = 2π i/N`.

## Main results

* `VolumeConjecture.Expansion.HasExpansion.mul`: the product.
* `VolumeConjecture.Expansion.HasExpansion.exists_comp`: composition with analytic functions.
* `VolumeConjecture.Expansion.HasExpansion.exists_exp`: the exponential.
* `VolumeConjecture.Expansion.HasExpansion.exists_normalForm`: the normal form in `ħ`.
* `VolumeConjecture.Expansion.isBigO_normalForm_conj`: the normal form of the conjugate.
* `VolumeConjecture.Expansion.HasExpansion.exists_kashaevForms`: three forms of the expansion
  of `u`, from that of `u N / (exp (N ς) N^(3/2))`.
-/

noncomputable section

open Filter Topology Asymptotics Finset
open scoped Real Nat ComplexConjugate

namespace VolumeConjecture.Expansion

/-- `a` is the expansion of `u` in inverse powers of `N`, to every order. -/
def HasExpansion (u a : ℕ → ℂ) : Prop :=
  ∀ n, (fun N : ℕ => u N - ∑ i ∈ range n, a i * ((N : ℂ)⁻¹) ^ i) =O[atTop]
    fun N : ℕ => ((N : ℂ)⁻¹) ^ n

/-- A sequence that is smaller than every power of `N⁻¹`. -/
def IsNegligible (v : ℕ → ℂ) : Prop :=
  ∀ n, v =O[atTop] fun N : ℕ => ((N : ℂ)⁻¹) ^ n

variable {u v a b : ℕ → ℂ}

/-- `N⁻¹` tends to zero. -/
theorem tendsto_inv_natCast : Tendsto (fun N : ℕ => (N : ℂ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_nhds_zero_nat

/-- `N⁻¹` is eventually non-zero. -/
theorem eventually_inv_natCast_ne_zero : ∀ᶠ N : ℕ in atTop, (N : ℂ)⁻¹ ≠ 0 :=
  (eventually_gt_atTop 0).mono fun _ hN => inv_ne_zero (Nat.cast_ne_zero.2 hN.ne')

/-- A higher power of `N⁻¹` is smaller. -/
theorem isBigO_inv_pow {m n : ℕ} (h : n ≤ m) :
    (fun N : ℕ => ((N : ℂ)⁻¹) ^ m) =O[atTop] fun N : ℕ => ((N : ℂ)⁻¹) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [pow_add, one_mul, mul_comm] using
    (((tendsto_inv_natCast.pow k).isBigO_one ℂ).mul
      (isBigO_refl (fun N : ℕ => ((N : ℂ)⁻¹) ^ n) atTop))

/-- The real and the complex form of the same bound. -/
theorem isBigO_inv_pow_iff {f : ℕ → ℂ} {n : ℕ} :
    (f =O[atTop] fun N : ℕ => ((N : ℂ)⁻¹) ^ n) ↔
      f =O[atTop] fun N : ℕ => ((N : ℝ) ^ n)⁻¹ := by
  rw [← isBigO_norm_right, ← isBigO_norm_right (g' := fun N : ℕ => ((N : ℝ) ^ n)⁻¹)]
  simp

/-- An expansion given with remainders of order `n + 1`. -/
theorem HasExpansion.of_succ (h : ∀ n, (fun N : ℕ => u N - ∑ i ∈ range (n + 1), a i / (N : ℂ) ^ i)
    =O[atTop] fun N : ℕ => ((N : ℝ) ^ (n + 1))⁻¹) : HasExpansion u a := by
  intro n
  have h' := isBigO_inv_pow_iff.2 (h n)
  have e : (fun N : ℕ => a n * ((N : ℂ)⁻¹) ^ n) =O[atTop] fun N : ℕ => ((N : ℂ)⁻¹) ^ n :=
    (isBigO_refl _ _).const_mul_left _
  refine ((h'.trans (isBigO_inv_pow n.le_succ)).add e).congr_left fun N => ?_
  rw [sum_range_succ]
  simp only [div_eq_mul_inv, inv_pow]
  ring

/-- A negligible term changes no coefficient. -/
theorem HasExpansion.add_negligible (h : HasExpansion u a) (hv : IsNegligible v) :
    HasExpansion (fun N => u N + v N) a := fun n =>
  ((h n).add (hv n)).congr_left fun N => by ring

/-- Eventually equal sequences have the same expansion. -/
theorem HasExpansion.congr' (h : HasExpansion u a) (e : u =ᶠ[atTop] v) : HasExpansion v a :=
  fun n => (h n).congr' (e.mono fun N hN => by simp only [hN]) EventuallyEq.rfl

/-- A sum. -/
theorem HasExpansion.add (hu : HasExpansion u a) (hv : HasExpansion v b) :
    HasExpansion (fun N => u N + v N) fun i => a i + b i := fun n =>
  ((hu n).add (hv n)).congr_left fun N => by simp only [add_mul, sum_add_distrib]; ring

/-- A constant multiple. -/
theorem HasExpansion.const_mul (c : ℂ) (hu : HasExpansion u a) :
    HasExpansion (fun N => c * u N) fun i => c * a i := fun n =>
  ((hu n).const_mul_left c).congr_left fun N => by
    rw [mul_sub, mul_sum]; exact congrArg _ (sum_congr rfl fun i _ => by ring)

/-- A monomial. -/
theorem hasExpansion_monomial (c : ℂ) (k : ℕ) :
    HasExpansion (fun N => c * ((N : ℂ)⁻¹) ^ k) fun i => if i = k then c else 0 := by
  intro n
  rcases lt_or_ge k n with h | h
  · refine (isBigO_zero _ _).congr_left fun N => ?_
    simp [ite_mul, sum_ite_eq', h]
  · refine (((isBigO_inv_pow h).const_mul_left c)).congr_left fun N => ?_
    simp [ite_mul, sum_ite_eq', not_lt.2 h]

/-- The leading coefficient is the limit. -/
theorem HasExpansion.tendsto (hu : HasExpansion u a) : Tendsto u atTop (𝓝 (a 0)) := by
  have h := (hu 1).trans_tendsto (by simpa using tendsto_inv_natCast)
  simpa using h.add_const (a 0)

/-- A product. -/
theorem HasExpansion.mul (hu : HasExpansion u a) (hv : HasExpansion v b) :
    HasExpansion (fun N => u N * v N)
      fun k => ∑ p ∈ antidiagonal k, a p.1 * b p.2 := by
  intro n
  set ε : ℕ → ℂ := fun N => (N : ℂ)⁻¹
  set s := (range n ×ˢ range n).filter fun p : ℕ × ℕ => p.1 + p.2 < n
  have hlow : ∀ N, ∑ k ∈ range n, (∑ p ∈ antidiagonal k, a p.1 * b p.2) * ε N ^ k =
      ∑ p ∈ s, a p.1 * b p.2 * ε N ^ (p.1 + p.2) := fun N => by
    rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
      (fun p hp => mem_range.2 (mem_filter.1 hp).2)]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_mul]
    refine sum_congr (ext fun p => ?_) fun p hp => ?_
    · simp only [mem_filter, mem_product, mem_range, mem_antidiagonal]
      have := mem_range.1 hk
      omega
    · rw [(mem_filter.1 hp).2]
  have hhigh : (fun N => ∑ p ∈ (range n ×ˢ range n) \ s, a p.1 * b p.2 * ε N ^ (p.1 + p.2))
      =O[atTop] fun N => ε N ^ n := by
    refine IsBigO.fun_sum fun p hp => (isBigO_inv_pow ?_).const_mul_left _
    simp only [s, Finset.mem_sdiff, mem_filter, not_and, not_lt] at hp
    exact hp.2 hp.1
  have hb : (fun N => v N) =O[atTop] fun _ => (1 : ℂ) := hv.tendsto.isBigO_one ℂ
  have ha : (fun N => ∑ i ∈ range n, a i * ε N ^ i) =O[atTop] fun _ => (1 : ℂ) :=
    (tendsto_finsetSum _ fun i _ => (tendsto_inv_natCast.pow i).const_mul (a i)).isBigO_one ℂ
  have h1 := (hu n).mul hb
  have h2 := ha.mul (hv n)
  simp only [mul_one, one_mul] at h1 h2
  refine ((h1.add h2).add hhigh).congr_left fun N => ?_
  have hAB : (∑ i ∈ range n, a i * ε N ^ i) * ∑ j ∈ range n, b j * ε N ^ j =
      (∑ p ∈ (range n ×ˢ range n) \ s, a p.1 * b p.2 * ε N ^ (p.1 + p.2)) +
        ∑ p ∈ s, a p.1 * b p.2 * ε N ^ (p.1 + p.2) := by
    rw [sum_sdiff (filter_subset _ _), sum_mul_sum, sum_product]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [pow_add]; ring
  rw [hlow]
  linear_combination -hAB

/-- The complex conjugate. -/
theorem HasExpansion.conjugate (hu : HasExpansion u a) :
    HasExpansion (fun N => conj (u N)) fun i => conj (a i) := fun n =>
  (isBigO_of_le atTop fun N => by rw [← Complex.norm_conj]; simp [map_sum]).trans (hu n)

/-- A sequence that agrees to every order with analytic functions of `N⁻¹` has an expansion. -/
theorem exists_hasExpansion_of_analytic
    (h : ∀ n : ℕ, ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      (fun N : ℕ => u N - G (N : ℂ)⁻¹) =O[atTop] fun N : ℕ => ((N : ℂ)⁻¹) ^ n) :
    ∃ a, HasExpansion u a := by
  refine exists_coeff_of_forall_order tendsto_inv_natCast eventually_inv_natCast_ne_zero
    fun n => ?_
  obtain ⟨G, ⟨p, hp⟩, hG⟩ := h n
  refine ⟨fun i => p i fun _ => 1, ?_⟩
  have hG' := ((hp.isBigO_sub_partialSum_pow n).comp_tendsto tendsto_inv_natCast).trans
    (isBigO_of_le atTop (g := fun N : ℕ => ((N : ℂ)⁻¹) ^ n) fun N => by simp)
  refine (hG.add hG').congr_left fun N => ?_
  simp only [Function.comp_apply, zero_add, FormalMultilinearSeries.partialSum]
  rw [sub_add_sub_cancel]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm,
    FormalMultilinearSeries.coeff]
  rfl

/-- An analytic function of `N⁻¹` has an expansion. -/
theorem exists_hasExpansion_comp_inv {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) :
    ∃ c, c 0 = G 0 ∧ HasExpansion (fun N : ℕ => G (N : ℂ)⁻¹) c := by
  obtain ⟨c, hc⟩ := exists_hasExpansion_of_analytic (u := fun N : ℕ => G (N : ℂ)⁻¹)
    fun n => ⟨G, hG, by simpa using isBigO_zero _ _⟩
  exact ⟨c, tendsto_nhds_unique hc.tendsto (hG.continuousAt.tendsto.comp tendsto_inv_natCast), hc⟩

/-- An analytic function of a sequence with an expansion has one. -/
theorem HasExpansion.exists_comp (hu : HasExpansion u a) {F : ℂ → ℂ}
    (hF : AnalyticAt ℂ F (a 0)) :
    ∃ c, c 0 = F (a 0) ∧ HasExpansion (fun N => F (u N)) c := by
  obtain ⟨c, hc⟩ := exists_hasExpansion_of_analytic (u := fun N => F (u N)) fun n => by
    have hP : Tendsto (fun N : ℕ => ∑ i ∈ range (n + 1), a i * ((N : ℂ)⁻¹) ^ i) atTop
        (𝓝 (a 0)) :=
      ((by fun_prop : Continuous fun z : ℂ => ∑ i ∈ range (n + 1), a i * z ^ i).tendsto' 0 _
        (by simp [sum_range_succ'])).comp tendsto_inv_natCast
    refine ⟨fun z => F (∑ i ∈ range (n + 1), a i * z ^ i), ?_, ?_⟩
    · exact AnalyticAt.fun_comp (by simpa [sum_range_succ'] using hF) (by fun_prop)
    · exact (hF.hasStrictFDerivAt.isBigO_sub.comp_tendsto (hu.tendsto.prodMk_nhds hP)).trans
        ((hu (n + 1)).trans (isBigO_inv_pow n.le_succ))
  exact ⟨c, tendsto_nhds_unique hc.tendsto (hF.continuousAt.tendsto.comp hu.tendsto), hc⟩

/-- The exponential of a sequence with an expansion has one, with leading coefficient
`exp (a 0)`. -/
theorem HasExpansion.exists_exp (hu : HasExpansion u a) :
    ∃ c, c 0 = Complex.exp (a 0) ∧ HasExpansion (fun N => Complex.exp (u N)) c :=
  hu.exists_comp analyticAt_cexp

/-- A geometrically small sequence is negligible. -/
theorem isNegligible_of_norm_le {δ : ℝ} (hδ : 0 < δ) (C : ℝ) (p : ℕ)
    (h : ∀ᶠ N : ℕ in atTop, ‖v N‖ ≤ C * (N : ℝ) ^ p * Real.exp (-δ * N)) : IsNegligible v := by
  intro n
  rw [isBigO_inv_pow_iff]
  have h0 := ((isLittleO_exp_neg_mul_rpow_atTop hδ (-((p + n : ℕ) : ℝ))).isBigO.comp_tendsto
    tendsto_natCast_atTop_atTop)
  have hp : (fun N : ℕ => C * (N : ℝ) ^ p * Real.exp (-δ * N)) =O[atTop]
      fun N : ℕ => ((N : ℝ) ^ n)⁻¹ := by
    refine ((isBigO_refl (fun N : ℕ => C * (N : ℝ) ^ p) atTop).mul h0).trans ?_
    refine IsBigO.of_bound |C| ((eventually_gt_atTop 0).mono fun N hN => ?_)
    have : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [Function.comp_apply, Real.rpow_neg this.le, Real.rpow_natCast, pow_add]
    simp only [norm_mul, norm_inv, norm_pow, Real.norm_eq_abs, Nat.abs_cast]
    exact le_of_eq (by field_simp)
  exact (IsBigO.of_bound 1 (h.mono fun N hN => by
    rw [one_mul]; exact hN.trans (le_abs_self _))).trans hp

/-- The normal form in `ħ = 2π i/N`. -/
theorem HasExpansion.exists_normalForm (hu : HasExpansion u a) (h0 : a 0 ≠ 0) :
    ∃ κ : ℕ → ℂ, ∀ d : ℕ,
      (fun N : ℕ => u N / a 0 - (1 + ∑ i ∈ Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹ := by
  refine ⟨fun i => a i / (a 0 * (2 * π * Complex.I) ^ i), fun d => ?_⟩
  refine isBigO_inv_pow_iff.1 (((hu (d + 1)).const_mul_left (a 0)⁻¹).congr_left fun N => ?_)
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos d), ← Finset.Ico_add_one_right_eq_Icc,
    pow_zero, mul_one, mul_sub, mul_add, inv_mul_cancel₀ h0, mul_sum, ← div_eq_inv_mul, zero_add]
  refine congrArg _ (congrArg _ (sum_congr rfl fun i _ => ?_))
  have : (2 * π * Complex.I : ℂ) ^ i ≠ 0 := pow_ne_zero _ Complex.two_pi_I_ne_zero
  rw [div_eq_mul_inv (2 * (π : ℂ) * Complex.I) (N : ℂ), mul_pow]
  generalize (N : ℂ)⁻¹ ^ i = w
  field_simp

/-- The conjugate of an expansion in normal form is in normal form. -/
theorem isBigO_normalForm_conj {f κ : ℕ → ℂ} {d : ℕ}
    (h : (fun N : ℕ => f N - (1 + ∑ i ∈ Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
      =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹) :
    (fun N : ℕ => conj (f N) -
        (1 + ∑ i ∈ Icc 1 d, (-1) ^ i * conj (κ i) * (2 * π * Complex.I / N) ^ i))
      =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹ := by
  rw [← isBigO_norm_left] at h ⊢
  refine h.congr_left fun N => ?_
  rw [← Complex.norm_conj]
  simp only [map_sub, map_add, map_one, map_sum, map_mul, map_pow, map_div₀, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, map_natCast, mul_neg, neg_div]
  refine congrArg _ (congrArg _ (congrArg _ (sum_congr rfl fun i _ => ?_)))
  rw [neg_pow (2 * (π : ℂ) * Complex.I / N)]
  ring

/-- If `u N / (exp (N ς) N^(3/2))` has an expansion with leading coefficient `w ≠ 0`, then `u` is
`exp (N ς) N^(3/2) w (1 + ∑ κ i ħⁱ)` to every order: relatively, with the remainder measured in
powers of `N⁻¹` or of `ħ`, and absolutely, with the remainder measured in
`|exp (N ς)| N^(3/2) N^(-d-1)`. -/
theorem HasExpansion.exists_kashaevForms {ς : ℂ}
    (hu : HasExpansion (fun N => u N / (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) a)
    (h0 : a 0 ≠ 0) :
    ∃ (w : ℂ) (κ : ℕ → ℂ), w ≠ 0 ∧ ∀ d : ℕ,
      ((fun N : ℕ => u N / (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
          (1 + ∑ i ∈ Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹) ∧
      ((fun N : ℕ => u N / (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
          (1 + ∑ i ∈ Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
        =O[atTop] fun N : ℕ => (2 * π * Complex.I / N) ^ (d + 1)) ∧
      (fun N : ℕ => u N - Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w *
          (1 + ∑ i ∈ Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
        =O[atTop] fun N : ℕ =>
          ‖Complex.exp (N * ς)‖ * (N : ℝ) ^ (3 / 2 : ℝ) * ((N : ℝ) ^ (d + 1))⁻¹ := by
  obtain ⟨κ, hκ⟩ := hu.exists_normalForm h0
  refine ⟨a 0, κ, h0, fun d => ?_⟩
  have h1 := hκ d
  simp only [div_div] at h1
  refine ⟨h1, ?_, ?_⟩
  · refine (isBigO_inv_pow_iff.2 h1).trans ((isBigO_self_const_mul
      (pow_ne_zero (d + 1) Complex.two_pi_I_ne_zero) _ atTop).congr_right fun N => ?_)
    rw [← mul_pow, div_eq_mul_inv]
  · refine (((isBigO_refl (fun N : ℕ => Complex.exp (N * ς) *
      ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ)) atTop).norm_right.mul h1).const_mul_left (a 0)).congr'
        ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hp : (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 hN) _).ne'
      have he := Complex.exp_ne_zero (N * ς)
      field_simp
    · filter_upwards with N
      simp [Real.rpow_nonneg, abs_of_nonneg]

end VolumeConjecture.Expansion

end
