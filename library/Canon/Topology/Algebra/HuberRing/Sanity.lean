import Canon.Topology.Algebra.HuberRing
import Canon.Lemmas.HuberRing.InfiniteAdic
import Canon.Lemmas.HuberRing.SecondColumn
import Canon.Lemmas.Padic.DualNumber
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.MvPowerSeries.Restricted
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Topology.Algebra.Nonarchimedean.Bases
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Basic

open Filter Topology

noncomputable section

namespace HuberRingSanity

section Adic

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

theorem isAdic_exists_pow_le {I J : Ideal A} (hI : IsAdic I) (hJ : IsAdic J) :
    ∃ n : ℕ, I ^ n ≤ J ∧ J ^ n ≤ I := by
  have hI' := isAdic_iff.mp hI
  have hJ' := isAdic_iff.mp hJ
  obtain ⟨a, ha⟩ := hI'.2 J (by simpa using (hJ'.1 1).mem_nhds (J ^ 1).zero_mem)
  obtain ⟨b, hb⟩ := hJ'.2 I (by simpa using (hI'.1 1).mem_nhds (I ^ 1).zero_mem)
  exact ⟨max a b, fun x hx => ha (Ideal.pow_le_pow_right (le_max_left a b) hx),
    fun x hx => hb (Ideal.pow_le_pow_right (le_max_right a b) hx)⟩

theorem isAdic_of_pow_le {I J : Ideal A} {n : ℕ} (hI : IsAdic I) (hIJ : I ^ n ≤ J)
    (hJI : J ^ n ≤ I) : IsAdic J := by
  obtain ⟨hopen, hbasis⟩ := isAdic_iff.mp hI
  refine isAdic_iff.mpr ⟨fun k => ?_, fun s hs => ?_⟩
  · have hle : I ^ (n * k) ≤ J ^ k := by rw [pow_mul]; exact Ideal.pow_right_mono hIJ k
    exact Submodule.isOpen_mono hle (hopen (n * k))
  · obtain ⟨m, hm⟩ := hbasis s hs
    have hle : J ^ (n * m) ≤ I ^ m := by rw [pow_mul]; exact Ideal.pow_right_mono hJI m
    exact ⟨n * m, fun x hx => hm (hle hx)⟩

end Adic

section Discrete

variable {A : Type*} [CommRing A] [TopologicalSpace A] [DiscreteTopology A]

theorem isBounded_of_discreteTopology (S : Set A) : TopologicalRing.IsBounded S := by
  intro U hU
  refine ⟨{0}, (isOpen_discrete _).mem_nhds (Set.mem_singleton 0), fun v hv s _ => ?_⟩
  rw [Set.mem_singleton_iff.mp hv, zero_mul]
  exact mem_of_mem_nhds hU

theorem isAdicRing_of_discreteTopology : IsAdicRing A :=
  ⟨⟨⊥, is_bot_adic_iff.mpr inferInstance⟩⟩

theorem isHuberRing_of_discreteTopology : IsHuberRing A :=
  ⟨⊤, isOpen_discrete _, ⊥, Submodule.fg_bot, is_bot_adic_iff.mpr inferInstance⟩

theorem isRingOfIntegralElements_top_of_discreteTopology :
    (⊤ : Subring A).IsRingOfIntegralElements :=
  ⟨isOpen_discrete _,
    isIntegrallyClosedIn_iff.mpr ⟨fun _ _ h => Subtype.ext h,
      fun {x} _ => ⟨⟨x, Subring.mem_top x⟩, rfl⟩⟩,
    fun _ _ => isBounded_of_discreteTopology _⟩

theorem isUniformHuberRing_of_discreteTopology : IsUniformHuberRing A := by
  have : IsHuberRing A := isHuberRing_of_discreteTopology
  exact ⟨isBounded_of_discreteTopology _⟩

theorem nonempty_huberPair_of_discreteTopology : Nonempty (HuberPair A) :=
  ⟨⟨isHuberRing_of_discreteTopology, ⊤, isRingOfIntegralElements_top_of_discreteTopology⟩⟩

theorem not_isPseudoUniformizer_zero {B : Type*} [CommRing B] [TopologicalSpace B] [Nontrivial B] :
    ¬ IsPseudoUniformizer (0 : B) :=
  fun h => not_isUnit_zero h.1

end Discrete

section Gaussian

local instance gaussTop : TopologicalSpace GaussianInt := ⊥

local instance gaussDiscrete : DiscreteTopology GaussianInt := ⟨rfl⟩

def gaussI : GaussianInt := ⟨0, 1⟩

theorem not_isRingOfIntegralElements_bot_gaussianInt :
    ¬ (⊥ : Subring GaussianInt).IsRingOfIntegralElements := by
  rintro ⟨-, hic, -⟩
  have hsq : gaussI ^ 2 = algebraMap (⊥ : Subring GaussianInt) GaussianInt (-1) := by
    rw [map_neg, map_one]
    decide
  have hint : IsIntegral (⊥ : Subring GaussianInt) gaussI := by
    refine IsIntegral.of_pow two_pos ?_
    rw [hsq]
    exact isIntegral_algebraMap
  obtain ⟨y, hy⟩ := (isIntegrallyClosedIn_iff.mp hic).2 hint
  obtain ⟨n, hn⟩ := Subring.mem_bot.mp y.2
  have hy' : (y : GaussianInt) = gaussI := hy
  have him := congrArg Zsqrtd.im (hn.trans hy')
  rw [Zsqrtd.im_intCast] at him
  exact absurd him (by decide)

theorem huberPair_plus_ne_bot_gaussianInt (P : HuberPair GaussianInt) : P.plus ≠ ⊥ := by
  let : TopologicalSpace GaussianInt := gaussTop
  exact fun h => not_isRingOfIntegralElements_bot_gaussianInt (h ▸ P.isRingOfIntegralElements)

end Gaussian

section Real

theorem not_isAdicRing_real : ¬ IsAdicRing ℝ := by
  rintro ⟨I, hI⟩
  obtain ⟨hopen, hbasis⟩ := isAdic_iff.mp hI
  obtain ⟨n, hn⟩ := hbasis (Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
  have h1 : IsOpen (I : Set ℝ) := by simpa using hopen 1
  obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.mp h1 0 I.zero_mem
  have hmem : δ / 2 ∈ I := hδI (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith)
  have hpow : (δ / 2) ^ n * (2 / (δ / 2) ^ n) ∈ I ^ n :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hmem n)
  have hne : (δ / 2) ^ n ≠ 0 := by positivity
  have h2 := hn hpow
  rw [mul_div_cancel₀ _ hne, mem_ball_zero_iff, Real.norm_eq_abs] at h2
  norm_num at h2

theorem not_isHuberRing_real : ¬ IsHuberRing ℝ := by
  rintro ⟨A₀, hA₀, I, -, hI⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hA₀ 0 A₀.zero_mem
  have hall : ∀ x : ℝ, x ∈ A₀ := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (|x| / ε)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg x) hε.le) hn
    have hx : x / n ∈ A₀ := hball (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
      rwa [div_lt_iff₀ hε, mul_comm] at hn)
    have h := A₀.mul_mem (natCast_mem A₀ n) hx
    rwa [mul_div_cancel₀ x hn0.ne'] at h
  obtain ⟨hopen, hbasis⟩ := isAdic_iff.mp hI
  have hU : {y : A₀ | ‖(y : ℝ)‖ < 1} ∈ 𝓝 (0 : A₀) :=
    (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).mem_nhds
      (by simp)
  obtain ⟨n, hn⟩ := hbasis _ hU
  have h1 : IsOpen (I : Set A₀) := by simpa using hopen 1
  obtain ⟨W, hW, hWI⟩ := isOpen_induced_iff.mp h1
  have h0W : (0 : ℝ) ∈ W := by
    have h0 : (0 : A₀) ∈ Subtype.val ⁻¹' W := by rw [hWI]; exact I.zero_mem
    exact h0
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp hW 0 h0W
  have hyI : (⟨δ / 2, hall _⟩ : A₀) ∈ I := by
    have hy : (⟨δ / 2, hall _⟩ : A₀) ∈ Subtype.val ⁻¹' W := hδW (by
      show δ / 2 ∈ Metric.ball (0 : ℝ) δ
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith)
    rwa [hWI] at hy
  have hne : (δ / 2) ^ n ≠ 0 := by positivity
  have hmem : (⟨δ / 2, hall _⟩ : A₀) ^ n * ⟨2 / (δ / 2) ^ n, hall _⟩ ∈ I ^ n :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hyI n)
  have h2 := hn hmem
  change ‖(δ / 2) ^ n * (2 / (δ / 2) ^ n)‖ < 1 at h2
  rw [mul_div_cancel₀ _ hne, Real.norm_eq_abs] at h2
  norm_num at h2

end Real

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

lemma p_ne_zero : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero

lemma padic_isBounded_of_norm_le_one {S : Set ℚ_[p]} (hS : ∀ s ∈ S, ‖s‖ ≤ 1) :
    TopologicalRing.IsBounded S := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun v hv s hs => hball ?_⟩
  rw [mem_ball_zero_iff] at hv ⊢
  rw [norm_mul]
  calc ‖v‖ * ‖s‖ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left (hS s hs) (norm_nonneg v)
    _ < ε := by rwa [mul_one]

lemma padic_not_isPowerBounded {x : ℚ_[p]} (hx : 1 < ‖x‖) : ¬ IsPowerBounded x := by
  intro h
  obtain ⟨V, hV, hVS⟩ := h (Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨m, hm⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).eventually hV).exists
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((p : ℝ) ^ m) hx
  have h' := hVS ((p : ℚ_[p]) ^ m) hm (x ^ n) ⟨n, rfl⟩
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    positivity
  rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_pow, Padic.norm_p, inv_pow,
    inv_mul_lt_iff₀ hp0, mul_one] at h'
  exact lt_asymm hn h'

theorem padic_isPowerBounded_iff (x : ℚ_[p]) : IsPowerBounded x ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h => not_lt.mp fun hx => padic_not_isPowerBounded hx h, fun hx => ?_⟩
  apply padic_isBounded_of_norm_le_one
  rintro _ ⟨n, rfl⟩
  show ‖x ^ n‖ ≤ 1
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg x) hx

theorem powerBounded_padic : powerBounded ℚ_[p] = (PadicInt.subring p : Set ℚ_[p]) := by
  ext x
  exact padic_isPowerBounded_iff x

theorem not_isPowerBounded_inv_p_padic : ¬ IsPowerBounded (p : ℚ_[p])⁻¹ := by
  apply padic_not_isPowerBounded
  rw [norm_inv, Padic.norm_p, inv_inv]
  exact_mod_cast hp.out.one_lt

theorem isBounded_padicInt : TopologicalRing.IsBounded (PadicInt.subring p : Set ℚ_[p]) :=
  padic_isBounded_of_norm_le_one fun _ hs => hs

theorem not_isBounded_univ_padic : ¬ TopologicalRing.IsBounded (Set.univ : Set ℚ_[p]) := by
  intro h
  apply not_isPowerBounded_inv_p_padic (p := p)
  intro U hU
  obtain ⟨V, hV, hVS⟩ := h U hU
  exact ⟨V, hV, fun v hv s _ => hVS v hv s trivial⟩

def pInt (p : ℕ) [Fact p.Prime] : PadicInt.subring p := ⟨p, Padic.norm_p_lt_one.le⟩

lemma mem_span_pInt_pow_iff (n : ℕ) (x : PadicInt.subring p) :
    x ∈ Ideal.span {pInt p} ^ n ↔ ‖(x : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) a.2
  · intro hx
    have hpn : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n p_ne_zero
    refine ⟨⟨(x : ℚ_[p]) / (p : ℚ_[p]) ^ n, ?_⟩, ?_⟩
    · show ‖(x : ℚ_[p]) / (p : ℚ_[p]) ^ n‖ ≤ 1
      rw [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.mpr p_ne_zero) n)]
      exact hx
    · apply Subtype.ext
      rw [Subring.coe_mul, Subring.coe_pow]
      exact div_mul_cancel₀ _ hpn

theorem isHuberRing_padic : IsHuberRing ℚ_[p] := by
  refine ⟨PadicInt.subring p, ?_, Ideal.span {pInt p},
    Submodule.fg_span_singleton _, ?_⟩
  · show IsOpen {x : ℚ_[p] | ‖x‖ ≤ 1}
    simpa only [Metric.closedBall, dist_eq_norm_sub, sub_zero] using
      IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero
  · refine isAdic_iff.mpr ⟨fun n => ?_, fun s hs => ?_⟩
    · have hset : ((Ideal.span {pInt p} ^ n : Ideal (PadicInt.subring p)) :
            Set (PadicInt.subring p)) =
          Subtype.val ⁻¹' Metric.closedBall (0 : ℚ_[p]) (‖(p : ℚ_[p])‖ ^ n) := by
        ext x
        rw [SetLike.mem_coe, mem_span_pInt_pow_iff, Set.mem_preimage, mem_closedBall_zero_iff]
      rw [hset]
      exact (IsUltrametricDist.isOpen_closedBall _
        (pow_ne_zero n (norm_ne_zero_iff.mpr p_ne_zero))).preimage continuous_subtype_val
    · obtain ⟨u, hu, hus⟩ := (mem_nhds_induced Subtype.val _ s).mp hs
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
      refine ⟨n, fun x hx => hus (hball ?_)⟩
      show dist (x : ℚ_[p]) 0 < ε
      rw [dist_zero_right]
      exact ((mem_span_pInt_pow_iff n x).mp hx).trans_lt hn

theorem isAdicRing_padicInt : IsAdicRing ℤ_[p] := by
  have hset : ∀ n : ℕ, ((Ideal.span {(p : ℤ_[p])} ^ n : Ideal ℤ_[p]) : Set ℤ_[p]) =
      Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) := by
    intro n
    ext x
    rw [SetLike.mem_coe, Ideal.span_singleton_pow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
      mem_closedBall_zero_iff]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine ⟨Ideal.span {(p : ℤ_[p])}, isAdic_iff.mpr ⟨fun n => ?_, fun s hs => ?_⟩⟩
  · rw [hset]
    exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos hp0 _).ne'
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hlt
    refine ⟨n, ?_⟩
    rw [hset]
    refine (Metric.closedBall_subset_ball ?_).trans hball
    rwa [zpow_neg, zpow_natCast, ← inv_pow]

theorem isPseudoUniformizer_p_padic : IsPseudoUniformizer (p : ℚ_[p]) :=
  ⟨isUnit_iff_ne_zero.mpr p_ne_zero,
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one⟩

theorem not_isPseudoUniformizer_one_padic : ¬ IsPseudoUniformizer (1 : ℚ_[p]) := by
  rintro ⟨-, h⟩
  have h' : Tendsto (fun _ : ℕ => (1 : ℚ_[p])) atTop (𝓝 0) :=
    Tendsto.congr (fun n => one_pow n) h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')

theorem isTateRing_padic : IsTateRing ℚ_[p] := by
  have : IsHuberRing ℚ_[p] := isHuberRing_padic
  exact ⟨p, isPseudoUniformizer_p_padic⟩

lemma padicInt_not_isUnit_of_isTopologicallyNilpotent {x : ℤ_[p]}
    (hx : IsTopologicallyNilpotent x) : ¬ IsUnit x := by
  intro hu
  have h1 : ‖x‖ = 1 := PadicInt.isUnit_iff.mp hu
  have h2 : Tendsto (fun n : ℕ => ‖x ^ n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hx
  simp only [norm_pow, h1, one_pow] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

theorem not_isTateRing_padicInt : ¬ IsTateRing ℤ_[p] := by
  rintro ⟨ϖ, hu, hn⟩
  exact padicInt_not_isUnit_of_isTopologicallyNilpotent hn hu

/-- In `ℤ_p` the element `p` is non-zero and topologically nilpotent. -/
theorem isTopologicallyNilpotent_p_padicInt :
    (p : ℤ_[p]) ≠ 0 ∧ IsTopologicallyNilpotent (p : ℤ_[p]) :=
  ⟨by exact_mod_cast hp.out.ne_zero,
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))⟩

/-- Yet `p` is not a pseudo-uniformizer of `ℤ_p`: it is not a unit there. A non-zero topologically
nilpotent element need not be a pseudo-uniformizer. -/
theorem not_isPseudoUniformizer_p_padicInt : ¬ IsPseudoUniformizer (p : ℤ_[p]) := fun h =>
  padicInt_not_isUnit_of_isTopologicallyNilpotent h.2 h.1

/-- A pseudo-uniformizer is inverted in the ring: in `ℚ_p` the inverse of `p` exists, and its
powers do not tend to `0` (it is a unit that is not a pseudo-uniformizer). -/
theorem not_isPseudoUniformizer_inv_p_padic : ¬ IsPseudoUniformizer (p : ℚ_[p])⁻¹ := by
  rintro ⟨-, h⟩
  have h1 : Tendsto (fun n : ℕ => ‖((p : ℚ_[p])⁻¹) ^ n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp h
  have hge : ∀ n : ℕ, (1 : ℝ) ≤ ‖((p : ℚ_[p])⁻¹) ^ n‖ := fun n => by
    rw [norm_pow, norm_inv, Padic.norm_p, inv_inv]
    exact one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le)
  exact absurd (ge_of_tendsto' h1 hge) (by norm_num)

theorem isAnalyticHuberRing_of_isTateRing {A : Type*} [CommRing A] [TopologicalSpace A]
    [h : IsTateRing A] : IsAnalyticHuberRing A := by
  obtain ⟨ϖ, hu, hn⟩ := h.exists_isPseudoUniformizer
  exact ⟨Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span hn) hu⟩

theorem not_isAnalyticHuberRing_padicInt : ¬ IsAnalyticHuberRing ℤ_[p] := by
  rintro ⟨h⟩
  have hle : Ideal.span {x : ℤ_[p] | IsTopologicallyNilpotent x} ≤
      IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [Ideal.span_le]
    intro x hx
    exact (IsLocalRing.mem_maximalIdeal x).mpr
      (padicInt_not_isUnit_of_isTopologicallyNilpotent hx)
  rw [h, top_le_iff] at hle
  exact Ideal.IsMaximal.ne_top inferInstance hle

theorem isUniformHuberRing_padic : IsUniformHuberRing ℚ_[p] := by
  have : IsHuberRing ℚ_[p] := isHuberRing_padic
  exact ⟨by rw [powerBounded_padic]; exact isBounded_padicInt⟩

theorem not_isRingOfIntegralElements_top_padic :
    ¬ (⊤ : Subring ℚ_[p]).IsRingOfIntegralElements := by
  rintro ⟨-, -, h⟩
  exact not_isPowerBounded_inv_p_padic (h (Subring.mem_top (p : ℚ_[p])⁻¹))

theorem huberPair_plus_ne_top_padic (P : HuberPair ℚ_[p]) : P.plus ≠ ⊤ :=
  fun h => not_isRingOfIntegralElements_top_padic (h ▸ P.isRingOfIntegralElements)

end Padic

theorem isAdicRing_padicInt_three : IsAdicRing ℤ_[3] := isAdicRing_padicInt

theorem isHuberRing_padic_three : IsHuberRing ℚ_[3] := isHuberRing_padic

theorem isTateRing_padic_three : IsTateRing ℚ_[3] := isTateRing_padic

theorem isAnalyticHuberRing_padic_three : IsAnalyticHuberRing ℚ_[3] :=
  @isAnalyticHuberRing_of_isTateRing ℚ_[3] _ _ isTateRing_padic

theorem isUniformHuberRing_padic_three : IsUniformHuberRing ℚ_[3] := isUniformHuberRing_padic


section Models

theorem isAdic_span_p_padicInt (p : ℕ) [hp : Fact p.Prime] :
    IsAdic (Ideal.span {(p : ℤ_[p])}) := by
  have hset : ∀ n : ℕ, ((Ideal.span {(p : ℤ_[p])} ^ n : Ideal ℤ_[p]) : Set ℤ_[p]) =
      Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) := by
    intro n
    ext x
    rw [SetLike.mem_coe, Ideal.span_singleton_pow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
      mem_closedBall_zero_iff]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine isAdic_iff.mpr ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [hset]
    exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos hp0 _).ne'
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hlt
    refine ⟨n, ?_⟩
    rw [hset]
    refine (Metric.closedBall_subset_ball ?_).trans hball
    rwa [zpow_neg, zpow_natCast, ← inv_pow]

theorem isAdic_span_two_padicInt : IsAdic (Ideal.span {(2 : ℤ_[2])}) := by
  have h := isAdic_span_p_padicInt 2
  rwa [Nat.cast_ofNat] at h

theorem isAdicRing_padicInt_two : IsAdicRing ℤ_[2] :=
  ⟨⟨_, isAdic_span_two_padicInt⟩⟩

theorem isAdic_iff_padicInt_two (J : Ideal ℤ_[2]) :
    IsAdic J ↔ ∃ n : ℕ, Ideal.span {(2 : ℤ_[2])} ^ n ≤ J ∧ J ^ n ≤ Ideal.span {(2 : ℤ_[2])} :=
  ⟨fun hJ => isAdic_exists_pow_le isAdic_span_two_padicInt hJ,
    fun ⟨_, h1, h2⟩ => isAdic_of_pow_le isAdic_span_two_padicInt h1 h2⟩

theorem not_isAdic_bot_padicInt_two : ¬ IsAdic (⊥ : Ideal ℤ_[2]) := by
  intro h
  obtain ⟨n, hn, -⟩ := (isAdic_iff_padicInt_two ⊥).mp h
  have hmem : (2 : ℤ_[2]) ^ n ∈ (⊥ : Ideal ℤ_[2]) := by
    apply hn
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_bot] at hmem
  exact pow_ne_zero n two_ne_zero hmem

theorem isOpen_padicInt_subring (p : ℕ) [Fact p.Prime] :
    IsOpen (PadicInt.subring p : Set ℚ_[p]) := by
  show IsOpen {x : ℚ_[p] | ‖x‖ ≤ 1}
  simpa only [Metric.closedBall, dist_eq_norm_sub, sub_zero] using
    IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero

theorem isAdic_span_pInt (p : ℕ) [Fact p.Prime] : IsAdic (Ideal.span {pInt p}) := by
  refine isAdic_iff.mpr ⟨fun n => ?_, fun s hs => ?_⟩
  · have hset : ((Ideal.span {pInt p} ^ n : Ideal (PadicInt.subring p)) :
          Set (PadicInt.subring p)) =
        Subtype.val ⁻¹' Metric.closedBall (0 : ℚ_[p]) (‖(p : ℚ_[p])‖ ^ n) := by
      ext x
      rw [SetLike.mem_coe, mem_span_pInt_pow_iff, Set.mem_preimage, mem_closedBall_zero_iff]
    rw [hset]
    exact (IsUltrametricDist.isOpen_closedBall _
      (pow_ne_zero n (norm_ne_zero_iff.mpr p_ne_zero))).preimage continuous_subtype_val
  · obtain ⟨u, hu, hus⟩ := (mem_nhds_induced Subtype.val _ s).mp hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
    refine ⟨n, fun x hx => hus (hball ?_)⟩
    show dist (x : ℚ_[p]) 0 < ε
    rw [dist_zero_right]
    exact ((mem_span_pInt_pow_iff n x).mp hx).trans_lt hn

theorem isRingOfDefinition_padicInt_subring (p : ℕ) [Fact p.Prime] :
    (PadicInt.subring p).IsRingOfDefinition :=
  ⟨isOpen_padicInt_subring p, _, Submodule.fg_span_singleton _, isAdic_span_pInt p⟩

theorem isOpen_isBounded_of_isRingOfDefinition {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] {A₀ : Subring A} (h : A₀.IsRingOfDefinition) :
    IsOpen (A₀ : Set A) ∧ TopologicalRing.IsBounded (A₀ : Set A) := by
  obtain ⟨hA₀, I, -, hI⟩ := h
  refine ⟨hA₀, fun U hU => ?_⟩
  obtain ⟨hopen, hbasis⟩ := isAdic_iff.mp hI
  have hU' : Subtype.val ⁻¹' U ∈ 𝓝 (0 : A₀) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨n, hn⟩ := hbasis _ hU'
  refine ⟨Subtype.val '' ((I ^ n : Ideal A₀) : Set A₀),
    (hA₀.isOpenMap_subtype_val _ (hopen n)).mem_nhds ⟨0, (I ^ n).zero_mem, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩ s hs
  exact hn (Ideal.mul_mem_right ⟨s, hs⟩ _ hv)

theorem subring_eq_padicInt_of_isOpen_of_isBounded {p : ℕ} [Fact p.Prime] {A₀ : Subring ℚ_[p]}
    (ho : IsOpen (A₀ : Set ℚ_[p])) (hb : TopologicalRing.IsBounded (A₀ : Set ℚ_[p])) :
    A₀ = PadicInt.subring p := by
  ext x
  constructor
  · intro hx
    have hpb : IsPowerBounded x := by
      intro U hU
      obtain ⟨V, hV, hVS⟩ := hb U hU
      refine ⟨V, hV, fun v hv s hs => ?_⟩
      obtain ⟨n, rfl⟩ := hs
      exact hVS v hv _ (A₀.pow_mem hx n)
    exact (padic_isPowerBounded_iff x).mp hpb
  · intro hx
    have hx' : ‖x‖ ≤ 1 := hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 A₀.zero_mem
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec k (⟨x, hx'⟩ : ℤ_[p]))
    have hmem : x - ((PadicInt.appr (⟨x, hx'⟩ : ℤ_[p]) k : ℕ) : ℚ_[p]) ∈ A₀ := by
      apply hball
      rw [mem_ball_zero_iff]
      have hxc : x - ((PadicInt.appr (⟨x, hx'⟩ : ℤ_[p]) k : ℕ) : ℚ_[p]) =
          ((c * (p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) := by
        rw [hc]
        rfl
      rw [hxc, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) c.2).trans_lt hk
    have h := A₀.add_mem hmem (natCast_mem A₀ (PadicInt.appr (⟨x, hx'⟩ : ℤ_[p]) k))
    rwa [sub_add_cancel] at h

theorem isHuberRing_padic_two : IsHuberRing ℚ_[2] :=
  { exists_isRingOfDefinition := ⟨_, isRingOfDefinition_padicInt_subring 2⟩ }

theorem isRingOfDefinition_iff_padic_two (A₀ : Subring ℚ_[2]) :
    A₀.IsRingOfDefinition ↔
      IsOpen (A₀ : Set ℚ_[2]) ∧ TopologicalRing.IsBounded (A₀ : Set ℚ_[2]) := by
  refine ⟨isOpen_isBounded_of_isRingOfDefinition, fun ⟨ho, hb⟩ => ?_⟩
  rw [subring_eq_padicInt_of_isOpen_of_isBounded ho hb]
  exact isRingOfDefinition_padicInt_subring 2

theorem not_isRingOfDefinition_top_padic_two : ¬ (⊤ : Subring ℚ_[2]).IsRingOfDefinition := by
  intro h
  have hb := ((isRingOfDefinition_iff_padic_two ⊤).mp h).2
  rw [Subring.coe_top] at hb
  exact not_isBounded_univ_padic hb

theorem isTateRing_padic_two : IsTateRing ℚ_[2] :=
  { toIsHuberRing := isHuberRing_padic_two
    exists_isPseudoUniformizer := ⟨_, isPseudoUniformizer_p_padic (p := 2)⟩ }

theorem exists_pow_two_isAdic_padic_two (A₀ : Subring ℚ_[2]) (hA₀ : A₀.IsRingOfDefinition) :
    ∃ (n : ℕ) (h : (2 : ℚ_[2]) ^ n ∈ A₀), IsAdic (Ideal.span {(⟨2 ^ n, h⟩ : A₀)}) ∧
      ∀ x : ℚ_[2], ∃ m : ℕ, ((2 : ℚ_[2]) ^ n) ^ m * x ∈ A₀ := by
  obtain ⟨ho, hb⟩ := isOpen_isBounded_of_isRingOfDefinition hA₀
  obtain rfl := subring_eq_padicInt_of_isOpen_of_isBounded ho hb
  have h2 : (2 : ℚ_[2]) ^ 1 ∈ PadicInt.subring 2 := by
    rw [pow_one]
    exact (pInt 2).2
  refine ⟨1, h2, ?_, fun x => ?_⟩
  · have he : (⟨2 ^ 1, h2⟩ : PadicInt.subring 2) = pInt 2 :=
      Subtype.ext (by simp [pInt])
    rw [he]
    exact isAdic_span_pInt 2
  · have ht : Tendsto (fun m : ℕ => ((2 : ℚ_[2]) ^ 1) ^ m * x) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (Padic.norm_p_lt_one (p := 2))).mul_const x
      simpa using h
    exact (ht.eventually ((isOpen_padicInt_subring 2).mem_nhds
      (PadicInt.subring 2).zero_mem)).exists

theorem not_isTateRing_padicInt_two : ¬ IsTateRing ℤ_[2] :=
  not_isTateRing_padicInt

theorem isUniformHuberRing_padic_two : IsUniformHuberRing ℚ_[2] :=
  { toIsHuberRing := isHuberRing_padic_two
    isBounded_powerBounded := by
      rw [powerBounded_padic]
      exact isBounded_padicInt }

theorem exists_isRingOfDefinition_powerBounded_padic_two :
    ∃ A₀ : Subring ℚ_[2], (A₀ : Set ℚ_[2]) = powerBounded ℚ_[2] ∧ A₀.IsRingOfDefinition :=
  ⟨PadicInt.subring 2, powerBounded_padic.symm, isRingOfDefinition_padicInt_subring 2⟩

theorem powerBounded_padic_two_ne_univ : powerBounded ℚ_[2] ≠ Set.univ := by
  intro h
  apply not_isPowerBounded_inv_p_padic (p := 2)
  show _ ∈ powerBounded ℚ_[2]
  rw [h]
  trivial

theorem isRingOfIntegralElements_padicInt_subring_two :
    (PadicInt.subring 2).IsRingOfIntegralElements := by
  refine ⟨isOpen_padicInt_subring 2,
    (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := ℤ_[2]) ℚ_[2]).mp inferInstance, ?_⟩
  rw [powerBounded_padic]

def huberPair_padic_two : HuberPair ℚ_[2] where
  isHuberRing := isHuberRing_padic_two
  plus := PadicInt.subring 2
  isRingOfIntegralElements := isRingOfIntegralElements_padicInt_subring_two

theorem isTopologicallyNilpotent_mem_plus {A : Type*} [CommRing A] [TopologicalSpace A]
    (P : HuberPair A) {f : A} (hf : IsTopologicallyNilpotent f) : f ∈ P.plus := by
  obtain ⟨hopen, hic, -⟩ := P.isRingOfIntegralElements
  obtain ⟨n, hn⟩ :=
    (hf.eventually_mem (hopen.mem_nhds P.plus.zero_mem)).exists_forall_of_atTop
  have hfn : f ^ (n + 1) ∈ P.plus := hn (n + 1) (Nat.le_succ n)
  have hint : IsIntegral P.plus f := by
    refine IsIntegral.of_pow (Nat.succ_pos n) ?_
    have he : f ^ (n + 1) = algebraMap P.plus A ⟨_, hfn⟩ := rfl
    rw [he]
    exact isIntegral_algebraMap
  obtain ⟨y, hy⟩ := (isIntegrallyClosedIn_iff.mp hic).2 hint
  rw [← hy]
  exact y.2

theorem isTopologicallyNilpotent_mem_huberPair_padic_two {f : ℚ_[2]}
    (hf : IsTopologicallyNilpotent f) : f ∈ huberPair_padic_two.plus :=
  isTopologicallyNilpotent_mem_plus _ hf

theorem huberPair_padic_two_plus_ne_top : huberPair_padic_two.plus ≠ ⊤ :=
  huberPair_plus_ne_top_padic _

def kedlayaRel : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3 - 1

abbrev KedlayaRing : Type := MvPolynomial (Fin 4) ℤ ⧸ Ideal.span {kedlayaRel}

def kedlayaWt (d : Fin 4 →₀ ℕ) : ℤ := (d 2 : ℤ) + d 3 - d 0 - d 1

theorem kedlayaWt_add (d e : Fin 4 →₀ ℕ) : kedlayaWt (d + e) = kedlayaWt d + kedlayaWt e := by
  simp only [kedlayaWt, Finsupp.add_apply, Nat.cast_add]
  ring

def kedlayaMon (d : Fin 4 →₀ ℕ) : KedlayaRing :=
  Ideal.Quotient.mk _ (MvPolynomial.monomial d 1)

theorem kedlayaMon_add (d e : Fin 4 →₀ ℕ) :
    kedlayaMon (d + e) = kedlayaMon d * kedlayaMon e := by
  simp only [kedlayaMon, ← map_mul, MvPolynomial.monomial_mul, mul_one]

def kedlayaF (n : ℤ) : AddSubgroup KedlayaRing :=
  AddSubgroup.closure (kedlayaMon '' {d | n ≤ kedlayaWt d})

theorem kedlayaMon_mem {n : ℤ} {d : Fin 4 →₀ ℕ} (h : n ≤ kedlayaWt d) :
    kedlayaMon d ∈ kedlayaF n :=
  AddSubgroup.subset_closure ⟨d, h, rfl⟩

theorem kedlayaF_anti {m n : ℤ} (h : m ≤ n) : kedlayaF n ≤ kedlayaF m :=
  AddSubgroup.closure_mono (Set.image_mono fun _ hd => le_trans h hd)

theorem kedlayaF_mul {m n : ℤ} {u v : KedlayaRing} (hu : u ∈ kedlayaF m)
    (hv : v ∈ kedlayaF n) : u * v ∈ kedlayaF (m + n) := by
  induction hu using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨d, hd, rfl⟩ := hu
    induction hv using AddSubgroup.closure_induction with
    | mem v hv =>
      obtain ⟨e, he, rfl⟩ := hv
      rw [← kedlayaMon_add]
      exact kedlayaMon_mem (by rw [kedlayaWt_add]; exact add_le_add hd he)
    | zero => rw [mul_zero]; exact zero_mem _
    | add v w _ _ hv hw => rw [mul_add]; exact add_mem hv hw
    | neg v _ hv =>
      convert neg_mem hv using 1
      ring
  | zero => rw [zero_mul]; exact zero_mem _
  | add u w _ _ hu hw => rw [add_mul]; exact add_mem hu hw
  | neg u _ hu =>
    convert neg_mem hu using 1
    ring

theorem kedlayaMon_zero : kedlayaMon 0 = 1 := by
  simp [kedlayaMon]

theorem one_mem_kedlayaF_zero : (1 : KedlayaRing) ∈ kedlayaF 0 := by
  rw [← kedlayaMon_zero]
  exact kedlayaMon_mem (by simp [kedlayaWt])

theorem kedlayaWt_single (i : Fin 4) : -1 ≤ kedlayaWt (Finsupp.single i 1) := by
  fin_cases i <;> simp [kedlayaWt]

theorem kedlaya_exists_mem (z : KedlayaRing) : ∃ N : ℕ, z ∈ kedlayaF (-N) := by
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction φ using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    have hC : Ideal.Quotient.mk (Ideal.span {kedlayaRel}) (MvPolynomial.C a) =
        a • (1 : KedlayaRing) := by
      rw [zsmul_one]
      exact eq_intCast ((Ideal.Quotient.mk (Ideal.span {kedlayaRel})).comp
        (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 4) ℤ)) a
    rw [hC]
    exact zsmul_mem (by simpa using one_mem_kedlayaF_zero) a
  | add p q hp hq =>
    obtain ⟨M, hM⟩ := hp
    obtain ⟨N, hN⟩ := hq
    refine ⟨max M N, ?_⟩
    rw [map_add]
    exact add_mem (kedlayaF_anti (by simp) hM) (kedlayaF_anti (by simp) hN)
  | mul_X p i hp =>
    obtain ⟨N, hN⟩ := hp
    refine ⟨N + 1, ?_⟩
    rw [map_mul]
    have hX := kedlayaF_mul hN (kedlayaMon_mem (kedlayaWt_single i))
    have he : -(N : ℤ) + -1 = -((N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [he] at hX
    exact hX

theorem kedlayaBasis : RingSubgroupsBasis kedlayaF :=
  RingSubgroupsBasis.of_comm _
    (fun i j => ⟨max i j, le_inf (kedlayaF_anti (le_max_left i j))
      (kedlayaF_anti (le_max_right i j))⟩)
    (fun i => ⟨|i|, by
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact kedlayaF_anti (by linarith [le_abs_self i, abs_nonneg i]) (kedlayaF_mul hu hv)⟩)
    (fun z i => by
      obtain ⟨N, hN⟩ := kedlaya_exists_mem z
      refine ⟨i + N, fun w hw => ?_⟩
      have h := kedlayaF_mul hN hw
      have he : -(N : ℤ) + (i + N) = i := by ring
      rw [he] at h
      exact h)

abbrev kedlayaTop : TopologicalSpace KedlayaRing := kedlayaBasis.topology

def kedlayaA0 : Subring KedlayaRing where
  carrier := kedlayaF 0
  mul_mem' ha hb := by
    have h := kedlayaF_mul ha hb
    rw [add_zero] at h
    exact h
  one_mem' := one_mem_kedlayaF_zero
  add_mem' := add_mem
  zero_mem' := zero_mem _
  neg_mem' := neg_mem

theorem mem_kedlayaA0 (z : KedlayaRing) : z ∈ kedlayaA0 ↔ z ∈ kedlayaF 0 :=
  Iff.rfl

def kedlayaX : kedlayaA0 :=
  ⟨kedlayaMon (Finsupp.single 2 1), kedlayaMon_mem (by simp [kedlayaWt])⟩

def kedlayaY : kedlayaA0 :=
  ⟨kedlayaMon (Finsupp.single 3 1), kedlayaMon_mem (by simp [kedlayaWt])⟩

def kedlayaI : Ideal kedlayaA0 := Ideal.span {kedlayaX, kedlayaY}

def kedlayaIdealF (n : ℕ) : Ideal kedlayaA0 where
  carrier := {z | (z : KedlayaRing) ∈ kedlayaF n}
  add_mem' ha hb := (kedlayaF n).add_mem ha hb
  zero_mem' := (kedlayaF n).zero_mem
  smul_mem' c z hz := by
    have h := kedlayaF_mul (m := 0) c.2 hz
    rw [zero_add] at h
    exact h

theorem kedlayaI_pow_le (n : ℕ) : kedlayaI ^ n ≤ kedlayaIdealF n := by
  induction n with
  | zero =>
    intro z _
    show (z : KedlayaRing) ∈ kedlayaF ((0 : ℕ) : ℤ)
    rw [Nat.cast_zero]
    exact z.2
  | succ n ih =>
    have h1 : kedlayaI ≤ kedlayaIdealF 1 := by
      rw [kedlayaI, Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact kedlayaMon_mem (d := Finsupp.single 2 1) (by simp [kedlayaWt])
      · exact kedlayaMon_mem (d := Finsupp.single 3 1) (by simp [kedlayaWt])
    rw [pow_succ]
    refine Ideal.mul_le.mpr fun r hr s hs => ?_
    show (r : KedlayaRing) * s ∈ kedlayaF ((n + 1 : ℕ) : ℤ)
    push_cast
    exact kedlayaF_mul (ih hr) (h1 hs)

theorem kedlayaMon_eq_of_le {d : Fin 4 →₀ ℕ} (i : Fin 4) (h : 1 ≤ d i) :
    kedlayaMon d = kedlayaMon (Finsupp.single i 1) * kedlayaMon (d - Finsupp.single i 1) := by
  rw [← kedlayaMon_add, add_tsub_cancel_of_le]
  exact Finsupp.single_le_iff.mpr h

theorem kedlayaWt_sub_two {d : Fin 4 →₀ ℕ} (h : 1 ≤ d 2) :
    kedlayaWt (d - Finsupp.single 2 1) = kedlayaWt d - 1 := by
  simp only [kedlayaWt, Finsupp.tsub_apply, Finsupp.single_apply]
  simp
  omega

theorem kedlayaWt_sub_three {d : Fin 4 →₀ ℕ} (h : 1 ≤ d 3) :
    kedlayaWt (d - Finsupp.single 3 1) = kedlayaWt d - 1 := by
  simp only [kedlayaWt, Finsupp.tsub_apply, Finsupp.single_apply]
  simp
  omega

theorem kedlaya_mem_pow (n : ℕ) {z : KedlayaRing} (hz : z ∈ kedlayaF n) :
    ∃ h : z ∈ kedlayaA0, (⟨z, h⟩ : kedlayaA0) ∈ kedlayaI ^ n := by
  induction n generalizing z with
  | zero =>
    refine ⟨(mem_kedlayaA0 z).mpr (by simpa using hz), ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top (R := kedlayaA0) (M := kedlayaA0)
  | succ n ih =>
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨d, hd, rfl⟩ := hz
      have hd' : ((n + 1 : ℕ) : ℤ) ≤ kedlayaWt d := hd
      have h0 : kedlayaMon d ∈ kedlayaA0 :=
        kedlayaF_anti (by omega) (kedlayaMon_mem hd')
      refine ⟨h0, ?_⟩
      have key : 1 ≤ d 2 ∨ 1 ≤ d 3 := by
        unfold kedlayaWt at hd'
        omega
      rcases key with h2 | h3
      · obtain ⟨h0', hI⟩ := ih (kedlayaMon_mem (d := d - Finsupp.single 2 1)
          (by rw [kedlayaWt_sub_two h2]; omega))
        have he : (⟨kedlayaMon d, h0⟩ : kedlayaA0) = kedlayaX * ⟨_, h0'⟩ :=
          Subtype.ext (kedlayaMon_eq_of_le 2 h2)
        rw [he, pow_succ']
        exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hI
      · obtain ⟨h0', hI⟩ := ih (kedlayaMon_mem (d := d - Finsupp.single 3 1)
          (by rw [kedlayaWt_sub_three h3]; omega))
        have he : (⟨kedlayaMon d, h0⟩ : kedlayaA0) = kedlayaY * ⟨_, h0'⟩ :=
          Subtype.ext (kedlayaMon_eq_of_le 3 h3)
        rw [he, pow_succ']
        exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hI
    | zero => exact ⟨zero_mem _, zero_mem _⟩
    | add u v _ _ hu hv =>
      obtain ⟨hu0, hu⟩ := hu
      obtain ⟨hv0, hv⟩ := hv
      exact ⟨add_mem hu0 hv0, add_mem hu hv⟩
    | neg u _ hu =>
      obtain ⟨hu0, hu⟩ := hu
      exact ⟨neg_mem hu0, neg_mem hu⟩

theorem isHuberRing_kedlaya : @IsHuberRing KedlayaRing _ kedlayaTop := by
  let _ : TopologicalSpace KedlayaRing := kedlayaTop
  have _ : IsTopologicalRing KedlayaRing := kedlayaBasis.nonarchimedean.toIsTopologicalRing
  have hopenF : ∀ n : ℤ, IsOpen (kedlayaF n : Set KedlayaRing) :=
    fun n => (kedlayaBasis.openAddSubgroup n).isOpen
  refine ⟨⟨kedlayaA0, hopenF 0, kedlayaI,
    Submodule.fg_span ((Set.finite_singleton _).insert _), ?_⟩⟩
  have hset : ∀ n : ℕ, ((kedlayaI ^ n : Ideal kedlayaA0) : Set kedlayaA0) =
      Subtype.val ⁻¹' (kedlayaF n : Set KedlayaRing) := by
    intro n
    ext z
    refine ⟨fun hz => kedlayaI_pow_le n hz, fun hz => ?_⟩
    obtain ⟨_, h⟩ := kedlaya_mem_pow n hz
    exact h
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [hset]
    exact (hopenF n).preimage continuous_subtype_val
  · obtain ⟨u, hu, hus⟩ := (mem_nhds_induced Subtype.val _ s).mp hs
    obtain ⟨i, -, hi⟩ := kedlayaBasis.hasBasis_nhds_zero.mem_iff.mp hu
    refine ⟨i.toNat, fun z hz => hus (hi ?_)⟩
    rw [SetLike.mem_coe, ← SetLike.mem_coe, hset] at hz
    exact kedlayaF_anti (Int.self_le_toNat i) hz

theorem kedlaya_pow_mem {z : KedlayaRing} (hz : z ∈ kedlayaF 1) (n : ℕ) :
    z ^ n ∈ kedlayaF n := by
  induction n with
  | zero => simpa using one_mem_kedlayaF_zero
  | succ n ih =>
    rw [pow_succ]
    push_cast
    exact kedlayaF_mul ih hz

theorem kedlaya_isTopologicallyNilpotent {z : KedlayaRing} (hz : z ∈ kedlayaF 1) :
    @IsTopologicallyNilpotent KedlayaRing _ kedlayaTop z := by
  let _ : TopologicalSpace KedlayaRing := kedlayaTop
  refine kedlayaBasis.hasBasis_nhds_zero.tendsto_right_iff.mpr fun i _ => ?_
  refine Filter.eventually_atTop.mpr ⟨i.toNat, fun n hn => ?_⟩
  exact kedlayaF_anti ((Int.self_le_toNat i).trans (by exact_mod_cast hn)) (kedlaya_pow_mem hz n)

theorem kedlaya_rel :
    kedlayaMon (Finsupp.single 0 1) * kedlayaMon (Finsupp.single 2 1) +
      kedlayaMon (Finsupp.single 1 1) * kedlayaMon (Finsupp.single 3 1) = 1 := by
  have h : Ideal.Quotient.mk (Ideal.span {kedlayaRel}) kedlayaRel = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  unfold kedlayaRel at h
  exact sub_eq_zero.mp h

theorem isAnalyticHuberRing_kedlaya : @IsAnalyticHuberRing KedlayaRing _ kedlayaTop := by
  let _ : TopologicalSpace KedlayaRing := kedlayaTop
  have _ : IsHuberRing KedlayaRing := isHuberRing_kedlaya
  refine ⟨?_⟩
  rw [Ideal.eq_top_iff_one, ← kedlaya_rel]
  exact add_mem
    (Ideal.mul_mem_left _ _ (Ideal.subset_span
      (kedlaya_isTopologicallyNilpotent (kedlayaMon_mem (by simp [kedlayaWt])))))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span
      (kedlaya_isTopologicallyNilpotent (kedlayaMon_mem (by simp [kedlayaWt])))))

theorem eq_top_of_isOpen_of_isAnalyticHuberRing {A : Type*} [CommRing A] [TopologicalSpace A]
    [h : IsAnalyticHuberRing A] (J : Ideal A) (hJ : IsOpen (J : Set A)) : J = ⊤ := by
  rw [← Ideal.radical_eq_top, eq_top_iff, ← h.span_isTopologicallyNilpotent, Ideal.span_le]
  intro x hx
  obtain ⟨n, hn⟩ := (Filter.Tendsto.eventually_mem hx (hJ.mem_nhds J.zero_mem)).exists
  exact ⟨n, hn⟩

theorem eq_top_of_isOpen_kedlaya (J : Ideal KedlayaRing)
    (hJ : @IsOpen KedlayaRing kedlayaTop (J : Set KedlayaRing)) : J = ⊤ :=
  @eq_top_of_isOpen_of_isAnalyticHuberRing KedlayaRing _ kedlayaTop isAnalyticHuberRing_kedlaya
    J hJ

theorem kedlaya_one_ne_zero : (1 : KedlayaRing) ≠ 0 := by
  intro h
  let ev : MvPolynomial (Fin 4) ℤ →+* ℤ := MvPolynomial.eval ![1, 0, 1, 0]
  have H : ∀ a ∈ Ideal.span {kedlayaRel}, ev a = 0 := fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [ev, kedlayaRel]
  have h' := congrArg (Ideal.Quotient.lift _ ev H) h
  simp at h'

def kedlayaGr : KedlayaRing →+* LaurentPolynomial ℤ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (Int.castRingHom _)
    ![LaurentPolynomial.T (-1), 0, LaurentPolynomial.T 1, 0]) (fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, kedlayaRel, map_sub, map_add, map_mul, map_mul, map_one,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
      show _ * (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 + 0 * 0 - 1) = 0
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, mul_zero,
        add_zero, sub_self, mul_zero])

theorem kedlayaGr_mon_coeff_zero {d : Fin 4 →₀ ℕ} (h : 1 ≤ kedlayaWt d) :
    (kedlayaGr (kedlayaMon d)).coeff 0 = 0 := by
  simp only [kedlayaGr, kedlayaMon, Ideal.Quotient.lift_mk, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_four]
  rcases Nat.eq_zero_or_pos (d 1) with h1 | h1
  · rcases Nat.eq_zero_or_pos (d 3) with h3 | h3
    · unfold kedlayaWt at h
      simp only [Matrix.cons_val, h1, h3, pow_zero, mul_one, LaurentPolynomial.T_pow,
        ← LaurentPolynomial.T_add, LaurentPolynomial.T_apply]
      rw [if_neg]
      omega
    · simp [zero_pow h3.ne']
  · simp [zero_pow h1.ne']

theorem one_not_mem_kedlayaF_one : (1 : KedlayaRing) ∉ kedlayaF 1 := by
  intro h
  have key : ∀ z ∈ kedlayaF 1, (kedlayaGr z).coeff 0 = 0 := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨d, hd, rfl⟩ := hz
      exact kedlayaGr_mon_coeff_zero hd
    | zero => simp
    | add u v _ _ hu hv => simp [hu, hv]
    | neg u _ hu => simp [hu]
  have h1 := key 1 h
  rw [map_one, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply] at h1
  simp at h1

theorem kedlaya_exists_isOpen_ne_univ :
    ∃ U : Set KedlayaRing, @IsOpen KedlayaRing kedlayaTop U ∧ 0 ∈ U ∧ U ≠ Set.univ := by
  let _ : TopologicalSpace KedlayaRing := kedlayaTop
  refine ⟨kedlayaF 1, (kedlayaBasis.openAddSubgroup 1).isOpen, (kedlayaF 1).zero_mem,
    fun h => one_not_mem_kedlayaF_one ?_⟩
  rw [← SetLike.mem_coe, h]
  trivial

def kedlayaLift {S : Type*} [CommRing S] (v : Fin 4 → S) (hv : v 0 * v 2 + v 1 * v 3 = 1) :
    KedlayaRing →+* S :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (Int.castRingHom S) v) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, kedlayaRel, map_sub, map_add, map_mul, map_mul, map_one,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, hv, sub_self, mul_zero])

theorem kedlayaLift_comp {S S' : Type*} [CommRing S] [CommRing S'] (g : S →+* S')
    (v : Fin 4 → S) (w : Fin 4 → S') (hv : v 0 * v 2 + v 1 * v 3 = 1)
    (hw : w 0 * w 2 + w 1 * w 3 = 1) (h : ∀ i, g (v i) = w i) (z : KedlayaRing) :
    g (kedlayaLift v hv z) = kedlayaLift w hw z := by
  have e : g.comp (kedlayaLift v hv) = kedlayaLift w hw :=
    Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext' (RingHom.ext_int _ _)
      fun i => by simp [kedlayaLift, h])
  exact RingHom.congr_fun e z

theorem laurent_eq_C_mul_T_of_isUnit {D : Type*} [CommRing D] [IsDomain D]
    {f : LaurentPolynomial D} (hf : IsUnit f) :
    ∃ (c : D) (k : ℤ), c ≠ 0 ∧ f = LaurentPolynomial.C c * LaurentPolynomial.T k := by
  obtain ⟨g, hg⟩ := hf.exists_right_inv
  obtain ⟨n, f', hf'⟩ := f.exists_T_pow
  obtain ⟨m, g', hg'⟩ := g.exists_T_pow
  have h : f' * g' = Polynomial.X ^ (n + m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hf', hg', Polynomial.toLaurent_X_pow]
    calc f * LaurentPolynomial.T n * (g * LaurentPolynomial.T m)
        = f * g * (LaurentPolynomial.T n * LaurentPolynomial.T m) := by ring
      _ = _ := by rw [hg, one_mul, ← LaurentPolynomial.T_add]; push_cast; rfl
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X _).mp ⟨g', h.symm⟩
  obtain ⟨v, hv⟩ := hi.symm
  obtain ⟨r, hr, hrv⟩ := Polynomial.isUnit_iff.mp v.isUnit
  refine ⟨r, i - n, hr.ne_zero, ?_⟩
  rw [← (LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_inj, ← hf', ← hv, ← hrv, map_mul,
    Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C, mul_assoc, ← LaurentPolynomial.T_add,
    sub_add_cancel, mul_comm]

def kedlayaVA : Fin 4 → LaurentPolynomial ℚ :=
  ![LaurentPolynomial.T 1, LaurentPolynomial.C (1 / 2) * LaurentPolynomial.T 1,
    LaurentPolynomial.T (-1), 0]

theorem kedlayaVA_rel : kedlayaVA 0 * kedlayaVA 2 + kedlayaVA 1 * kedlayaVA 3 = 1 := by
  show LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) +
    LaurentPolynomial.C (1 / 2) * LaurentPolynomial.T 1 * 0 = 1
  rw [mul_zero, add_zero, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

def kedlayaChartA : KedlayaRing →+* LaurentPolynomial ℚ := kedlayaLift kedlayaVA kedlayaVA_rel

theorem kedlayaChartA_mon (d : Fin 4 →₀ ℕ) (h3 : d 3 = 0) :
    kedlayaChartA (kedlayaMon d) = LaurentPolynomial.C ((1 / 2 : ℚ) ^ d 1) *
      LaurentPolynomial.T ((d 0 : ℤ) + d 1 - d 2) := by
  simp only [kedlayaChartA, kedlayaLift, kedlayaMon, Ideal.Quotient.lift_mk,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_four, kedlayaVA,
    Matrix.cons_val, h3, pow_zero, mul_one, mul_pow, LaurentPolynomial.T_pow, ← map_pow]
  rw [show (d 0 : ℤ) + d 1 - d 2 = d 0 * 1 + d 1 * 1 + d 2 * (-1) by ring,
    LaurentPolynomial.T_add, LaurentPolynomial.T_add]
  simp only [mul_one]
  ring

theorem kedlayaChartA_coeff {z : KedlayaRing} (hz : z ∈ kedlayaF 1) (k : ℤ) (hk : 0 ≤ k) :
    (kedlayaChartA z).coeff k = 0 := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨d, hd, rfl⟩ := hz
    rcases Nat.eq_zero_or_pos (d 3) with h3 | h3
    · rw [kedlayaChartA_mon d h3]
      have hne : k ≠ (d 0 : ℤ) + d 1 - d 2 := by
        have hd' : 1 ≤ kedlayaWt d := hd
        unfold kedlayaWt at hd'
        rw [h3] at hd'
        omega
      exact Finsupp.notMem_support_iff.mp fun h =>
        hne (Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T _ _ h))
    · have h0 : kedlayaChartA (kedlayaMon d) = 0 := by
        simp only [kedlayaChartA, kedlayaLift, kedlayaMon, Ideal.Quotient.lift_mk,
          MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, map_one,
          Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_four, kedlayaVA,
          Matrix.cons_val, zero_pow h3.ne', mul_zero]
      rw [h0]
      rfl
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | neg u _ hu => simp [hu]

def kedlayaVP1 : Fin 4 → Polynomial ℤ := ![2, 1, Polynomial.X, 1 - 2 * Polynomial.X]

theorem kedlayaVP1_rel : kedlayaVP1 0 * kedlayaVP1 2 + kedlayaVP1 1 * kedlayaVP1 3 = 1 := by
  simp [kedlayaVP1]

def kedlayaVP2 : Fin 4 → Polynomial ℤ := ![1, Polynomial.X, 1, 0]

theorem kedlayaVP2_rel : kedlayaVP2 0 * kedlayaVP2 2 + kedlayaVP2 1 * kedlayaVP2 3 = 1 := by
  simp [kedlayaVP2]

theorem kedlaya_eval_unit {v : Fin 4 → Polynomial ℤ} (hv : v 0 * v 2 + v 1 * v 3 = 1)
    {u : KedlayaRing} (hu : IsUnit u) :
    Polynomial.eval₂RingHom (Int.castRingHom ℚ) (1 / 2) (kedlayaLift v hv u) = 1 ∨
      Polynomial.eval₂RingHom (Int.castRingHom ℚ) (1 / 2) (kedlayaLift v hv u) = -1 := by
  obtain ⟨r, hr, hrv⟩ := Polynomial.isUnit_iff.mp (hu.map (kedlayaLift v hv))
  rw [← hrv]
  rcases Int.isUnit_iff.mp hr with rfl | rfl <;> simp

theorem kedlaya_not_isUnit_of_mem {u : KedlayaRing} (hu : IsUnit u) : u ∉ kedlayaF 1 := by
  intro h1
  obtain ⟨c, k, hc, hA⟩ := laurent_eq_C_mul_T_of_isUnit (hu.map kedlayaChartA)
  have hk : k < 0 := by
    by_contra hk
    have h := kedlayaChartA_coeff h1 k (not_lt.mp hk)
    rw [hA] at h
    have hmem : k ∈ (LaurentPolynomial.C c * LaurentPolynomial.T k).coeff.support := by
      rw [LaurentPolynomial.support_coeff_C_mul_T_of_ne_zero hc]
      exact Finset.mem_singleton_self k
    exact Finsupp.mem_support_iff.mp hmem h
  let ev : ℚˣ → LaurentPolynomial ℚ →+* ℚ := LaurentPolynomial.eval₂ (RingHom.id ℚ)
  have e1 := kedlayaLift_comp (ev 1) kedlayaVA ![1, 1 / 2, 1, 0] kedlayaVA_rel
    (show (1 : ℚ) * 1 + 1 / 2 * 0 = 1 by norm_num)
    (by intro i; fin_cases i <;> simp [ev, kedlayaVA]) u
  have e1' := kedlayaLift_comp (Polynomial.eval₂RingHom (Int.castRingHom ℚ) (1 / 2)) kedlayaVP2
    ![1, 1 / 2, 1, 0] kedlayaVP2_rel
    (show (1 : ℚ) * 1 + 1 / 2 * 0 = 1 by norm_num)
    (by intro i; fin_cases i <;> simp [kedlayaVP2]) u
  have e2 := kedlayaLift_comp (ev (Units.mk0 2 two_ne_zero)) kedlayaVA ![2, 1, 1 / 2, 0]
    kedlayaVA_rel (show (2 : ℚ) * (1 / 2) + 1 * 0 = 1 by norm_num)
    (by intro i; fin_cases i <;> simp [ev, kedlayaVA]) u
  have e2' := kedlayaLift_comp (Polynomial.eval₂RingHom (Int.castRingHom ℚ) (1 / 2)) kedlayaVP1
    ![2, 1, 1 / 2, 0] kedlayaVP1_rel
    (show (2 : ℚ) * (1 / 2) + 1 * 0 = 1 by norm_num)
    (by intro i; fin_cases i <;> norm_num [kedlayaVP1]) u
  have hA' : kedlayaLift kedlayaVA kedlayaVA_rel u =
      LaurentPolynomial.C c * LaurentPolynomial.T k := hA
  rw [hA'] at e1 e2
  simp only [ev, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.id_apply,
    one_zpow, Units.val_one, mul_one, Units.val_zpow_eq_zpow_val, Units.val_mk0] at e1 e2
  have hc1 := kedlaya_eval_unit kedlayaVP2_rel hu
  have hc2 := kedlaya_eval_unit kedlayaVP1_rel hu
  rw [e1', ← e1] at hc1
  rw [e2', ← e2] at hc2
  have hlt : (2 : ℚ) ^ k < 1 := zpow_lt_one_of_neg₀ (by norm_num) hk
  have hpos : (0 : ℚ) < 2 ^ k := zpow_pos (by norm_num) k
  rcases hc1 with rfl | rfl <;> rcases hc2 with h | h <;> linarith

theorem not_isTateRing_kedlaya : ¬ @IsTateRing KedlayaRing _ kedlayaTop := by
  intro h
  let _ : TopologicalSpace KedlayaRing := kedlayaTop
  obtain ⟨ϖ, hu, hn⟩ := h.exists_isPseudoUniformizer
  obtain ⟨n, hn1⟩ := (hn.eventually_mem
    ((kedlayaBasis.openAddSubgroup 1).isOpen.mem_nhds (kedlayaF 1).zero_mem)).exists
  exact kedlaya_not_isUnit_of_mem (hu.pow n) hn1

theorem isAnalyticHuberRing_and_not_isTateRing_kedlaya :
    @IsAnalyticHuberRing KedlayaRing _ kedlayaTop ∧ ¬ @IsTateRing KedlayaRing _ kedlayaTop :=
  ⟨isAnalyticHuberRing_kedlaya, not_isTateRing_kedlaya⟩

end Models

end HuberRingSanity

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

theorem isRingOfDefinition_subring : (PadicInt.subring p).IsRingOfDefinition := by
  refine ⟨?_, Ideal.span {HuberRingSanity.pInt p}, Submodule.fg_span_singleton _, ?_⟩
  · show IsOpen {x : ℚ_[p] | ‖x‖ ≤ 1}
    simpa only [Metric.closedBall, dist_eq_norm_sub, sub_zero] using
      IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero
  · refine isAdic_iff.mpr ⟨fun n => ?_, fun s hs => ?_⟩
    · have hset : ((Ideal.span {HuberRingSanity.pInt p} ^ n : Ideal (PadicInt.subring p)) :
            Set (PadicInt.subring p)) =
          Subtype.val ⁻¹' Metric.closedBall (0 : ℚ_[p]) (‖(p : ℚ_[p])‖ ^ n) := by
        ext x
        rw [SetLike.mem_coe, HuberRingSanity.mem_span_pInt_pow_iff, Set.mem_preimage,
          mem_closedBall_zero_iff]
      rw [hset]
      exact (IsUltrametricDist.isOpen_closedBall _ (pow_ne_zero n
        (norm_ne_zero_iff.mpr HuberRingSanity.p_ne_zero))).preimage continuous_subtype_val
    · obtain ⟨u, hu, hus⟩ := (mem_nhds_induced Subtype.val _ s).mp hs
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
      refine ⟨n, fun x hx => hus (hball ?_)⟩
      show dist (x : ℚ_[p]) 0 < ε
      rw [dist_zero_right]
      exact ((HuberRingSanity.mem_span_pInt_pow_iff n x).mp hx).trans_lt hn

theorem mem_subring_of_isIntegralElem {S : Subring ℚ_[p]} (hS : S ≤ PadicInt.subring p)
    {a : ℚ_[p]} (ha : S.subtype.IsIntegralElem a) : a ∈ PadicInt.subring p := by
  obtain ⟨f, hf, hfa⟩ := ha
  let e : S →+* ℤ_[p] :=
    { toFun := fun x => ⟨x.1, hS x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hint : IsIntegral ℤ_[p] a := ⟨f.map e, hf.map e, by
    rw [Polynomial.eval₂_map]; exact hfa⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

def huberPair : HuberPair ℚ_[p] where
  isHuberRing := HuberRingSanity.isHuberRing_padic
  plus := PadicInt.subring p
  isRingOfIntegralElements := by
    refine ⟨(isRingOfDefinition_subring p).1, isIntegrallyClosedIn_iff.2
      ⟨Subtype.val_injective, fun {x} hx => ?_⟩, ?_⟩
    · refine ⟨⟨x, mem_subring_of_isIntegralElem p le_rfl ?_⟩, rfl⟩
      obtain ⟨f, hf, hfx⟩ := hx
      exact ⟨f, hf, hfx⟩
    · rw [HuberRingSanity.powerBounded_padic]

end PadicInt

namespace HuberRingSanity

def huberPair_padic_three : HuberPair ℚ_[3] := PadicInt.huberPair 3


end HuberRingSanity

namespace AlgebraHuberRingPrintModels

open Filter Topology

noncomputable section

section Abstract

variable {A : Type*} [CommRing A] (p : A)

theorem le_span_of_complete (hsep : ∀ x : A, (∀ n, p ^ n ∣ x) → x = 0)
    (hcomp : ∀ f : ℕ → A, (∀ n, p ^ n ∣ f (n + 1) - f n) → ∃ L, ∀ n, p ^ n ∣ L - f n)
    (N : Ideal A) {r : ℕ} (g : Fin r → A)
    (hN : ∀ y ∈ N, ∃ c : Fin r → A, ∃ y' ∈ N, y = ∑ i, c i * g i + p * y') :
    N ≤ Ideal.span (Set.range g) := by
  intro x hx
  have hN' : ∀ y : N, ∃ c : Fin r → A, ∃ y' : N, (y : A) = ∑ i, c i * g i + p * y' :=
    fun y => by
      obtain ⟨c, y', hy', h⟩ := hN y y.2
      exact ⟨c, ⟨y', hy'⟩, h⟩
  choose c y' hy using hN'
  let Y : ℕ → N := fun k => Nat.rec ⟨x, hx⟩ (fun _ z => y' z) k
  let C : ℕ → Fin r → A := fun k i => ∑ j ∈ Finset.range k, p ^ j * c (Y j) i
  have hY : ∀ k, x = ∑ i, C k i * g i + p ^ k * (Y k).1 := by
    intro k
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_mul,
        Finset.sum_const_zero, pow_zero, Nat.rec_zero, one_mul, zero_add, C, Y]
    | succ k ih =>
      have hk : (Y (k + 1)).1 = (y' (Y k)).1 := rfl
      rw [ih, hy (Y k), ← hk]
      simp only [C, Finset.sum_range_succ, add_mul, Finset.sum_add_distrib, mul_add,
        Finset.mul_sum]
      ring_nf
  have hstep : ∀ i n, p ^ n ∣ C (n + 1) i - C n i := fun i n =>
    ⟨c (Y n) i, by simp only [Finset.sum_range_succ, add_sub_cancel_left, C]⟩
  choose L hL using fun i => hcomp (fun k => C k i) (hstep i)
  have hz : x - ∑ i, L i * g i = 0 := by
    apply hsep
    intro n
    have : x - ∑ i, L i * g i = ∑ i, (C n i - L i) * g i + p ^ n * (Y n).1 := by
      conv_lhs => rw [hY n]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [this]
    refine dvd_add (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left ?_ _) (dvd_mul_right _ _)
    have := hL i n
    rw [← neg_sub]
    exact (dvd_neg).2 this
  rw [sub_eq_zero] at hz
  rw [hz]
  exact (Ideal.mem_span_range_iff_exists_fun).2 ⟨L, rfl⟩

theorem isNoetherianRing_of_complete (hsep : ∀ x : A, (∀ n, p ^ n ∣ x) → x = 0)
    (hcomp : ∀ f : ℕ → A, (∀ n, p ^ n ∣ f (n + 1) - f n) → ∃ L, ∀ n, p ^ n ∣ L - f n)
    {B : Type*} [CommRing B] [IsNoetherianRing B] (π : A →+* B) (hπ : Function.Surjective π)
    (hker : ∀ a, π a = 0 ↔ p ∣ a) : IsNoetherianRing A := by
  classical
  refine IsNoetherianRing.of_prime fun P hP => ?_
  obtain ⟨T, hT⟩ := (isNoetherianRing_iff_ideal_fg B).1 inferInstance (P.map π)
  have hlift : ∀ t : T, ∃ a ∈ P, π a = t := fun t => by
    have ht : (t : B) ∈ P.map π := hT ▸ Ideal.subset_span t.2
    exact (Ideal.mem_map_iff_of_surjective π hπ).1 ht
  choose a haP ha using hlift
  let e := T.equivFin
  let g : Fin T.card → A := fun i => a (e.symm i)
  have hgP : ∀ i, g i ∈ P := fun i => haP _
  have hdec : ∀ x ∈ P, ∃ c : Fin T.card → A, ∃ y, x = ∑ i, c i * g i + p * y := by
    intro x hx
    have hx' : π x ∈ Ideal.span (Set.range (π ∘ g)) := by
      have hr : Set.range (π ∘ g) = (T : Set B) := by
        ext b
        simp only [Set.mem_range, Function.comp_apply, g, ha, Finset.mem_coe]
        constructor
        · rintro ⟨i, rfl⟩
          exact (e.symm i).2
        · intro hb
          exact ⟨e ⟨b, hb⟩, by simp only [Equiv.symm_apply_apply]⟩
      rw [hr, hT]
      exact Ideal.mem_map_of_mem π hx
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hx'
    choose c' hc' using fun i => hπ (c i)
    have h0 : π (x - ∑ i, c' i * g i) = 0 := by
      simp only [map_sub, ← hc, Function.comp_apply, map_sum, map_mul, hc', sub_self]
    obtain ⟨y, hy⟩ := (hker _).1 h0
    exact ⟨c', y, by rw [← hy]; ring⟩
  by_cases hpP : p ∈ P
  · refine ⟨insert p (Finset.univ.image g), le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro z hz
      simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range] at hz
      rcases hz with rfl | ⟨i, rfl⟩
      · exact hpP
      · exact hgP i
    · intro x hx
      obtain ⟨c, y, rfl⟩ := hdec x hx
      have hsub : Ideal.span (Set.range g) ≤
          Ideal.span (↑(insert p (Finset.univ.image g)) : Set A) :=
        Ideal.span_mono (by
          rintro _ ⟨i, rfl⟩
          rw [Finset.coe_insert]
          exact Set.mem_insert_of_mem _ (by
            simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
              exists_apply_eq_apply]))
      refine add_mem (hsub ((Ideal.mem_span_range_iff_exists_fun).2 ⟨c, rfl⟩)) ?_
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by
        simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.mem_insert_iff, Set.mem_range, true_or]))
  · refine ⟨Finset.univ.image g, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro z hz
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz
      obtain ⟨i, rfl⟩ := hz
      exact hgP i
    · have hle := le_span_of_complete p hsep hcomp P g fun y hy => by
        obtain ⟨c, y', h⟩ := hdec y hy
        refine ⟨c, y', ?_, h⟩
        have hmem : p * y' ∈ P := by
          have : p * y' = y - ∑ i, c i * g i := by rw [h]; ring
          rw [this]
          exact sub_mem hy (sum_mem fun i _ => Ideal.mul_mem_left _ _ (hgP i))
        exact (hP.mem_or_mem hmem).resolve_left hpP
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ, ge_iff_le] using hle

end Abstract

section Restricted

open MvPowerSeries

theorem isRestricted_one_iff {R : Type*} [NormedRing R] {σ : Type*} (f : MvPowerSeries σ R) :
    IsRestricted (fun _ => (1 : ℝ)) f ↔ Tendsto (fun t => coeff t f) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, IsRestricted]
  simp only [one_pow, Finsupp.prod_fun_one, mul_one]

end Restricted

def ofFun {σ R : Type*} [CommRing R] (q : (σ →₀ ℕ) → R) : MvPowerSeries σ R := q

theorem coeff_ofFun {σ R : Type*} [CommRing R] (q : (σ →₀ ℕ) → R) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (ofFun q) = q m := rfl

section PadicInt

variable (p : ℕ) [hp : Fact p.Prime]

theorem padicInt_dvd_iff (x : ℤ_[p]) (k : ℕ) :
    (p : ℤ_[p]) ^ k ∣ x ↔ ‖x‖ ≤ ‖(p : ℤ_[p])‖ ^ k := by
  rw [← norm_pow, PadicInt.norm_p_pow, PadicInt.norm_le_pow_iff_mem_span_pow,
    Ideal.mem_span_singleton]

theorem padicInt_norm_p_pos : 0 < ‖(p : ℤ_[p])‖ := by
  rw [PadicInt.norm_p]
  exact inv_pos.2 (by exact_mod_cast hp.out.pos)

theorem padicInt_norm_p_lt_one : ‖(p : ℤ_[p])‖ < 1 := by
  rw [PadicInt.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

theorem padicInt_eq_zero_of_dvd (a : ℤ_[p]) (h : ∀ k, (p : ℤ_[p]) ^ k ∣ a) : a = 0 := by
  have ht : Tendsto (fun k : ℕ => ‖(p : ℤ_[p])‖ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (padicInt_norm_p_lt_one p)
  exact norm_le_zero_iff.1 (ge_of_tendsto' ht fun k => (padicInt_dvd_iff p a k).1 (h k))

theorem padicInt_complete (a : ℕ → ℤ_[p]) (h : ∀ k, (p : ℤ_[p]) ^ k ∣ a (k + 1) - a k) :
    ∃ L, ∀ k, (p : ℤ_[p]) ^ k ∣ L - a k := by
  set ρ := ‖(p : ℤ_[p])‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρ1 : ρ < 1 := (padicInt_norm_p_lt_one p)
  have hb : ∀ k j, k ≤ j → ‖a j - a k‖ ≤ ρ ^ k := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => simp only [sub_self, norm_zero, pow_nonneg hρ0]
    | succ j hkj ih =>
      have h1 : ‖a (j + 1) - a j‖ ≤ ρ ^ k :=
        ((padicInt_dvd_iff p _ j).1 (h j)).trans (pow_le_pow_of_le_one hρ0 hρ1.le hkj)
      calc ‖a (j + 1) - a k‖ = ‖(a (j + 1) - a j) + (a j - a k)‖ := by ring_nf
        _ ≤ max ‖a (j + 1) - a j‖ ‖a j - a k‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ ρ ^ k := max_le h1 ih
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hρ1
    exact ⟨N, fun j hj => by rw [dist_eq_norm]; exact (hb N j hj).trans_lt hN⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun k => (padicInt_dvd_iff p _ k).2 ?_⟩
  have ht : Tendsto (fun j => ‖a j - a k‖) atTop (𝓝 ‖L - a k‖) :=
    (hL.sub_const (a k)).norm
  exact le_of_tendsto ht (eventually_atTop.2 ⟨k, fun j hj => hb k j hj⟩)

end PadicInt

section IntTate

open MvPowerSeries

variable (p : ℕ) [hp : Fact p.Prime] (n : Type)

abbrev intTate : Subring (MvPowerSeries (n) ℤ_[p]) :=
  IsRestricted.subring (fun _ => (1 : ℝ))

variable {p n}

theorem mem_intTate {f : MvPowerSeries (n) ℤ_[p]} :
    f ∈ intTate p n ↔ Tendsto (fun t => coeff t f) cofinite (𝓝 0) :=
  isRestricted_one_iff f

theorem coe_p_pow_intTate (k : ℕ) :
    (((p : intTate p n) ^ k : intTate p n) : MvPowerSeries (n) ℤ_[p]) =
      C ((p : ℤ_[p]) ^ k) := by
  simp only [SubmonoidClass.coe_pow, SubringClass.coe_natCast, map_pow, map_natCast]

theorem dvd_intTate_iff (k : ℕ) (f : intTate p n) :
    (p : intTate p n) ^ k ∣ f ↔
      ∀ m, (p : ℤ_[p]) ^ k ∣ coeff m (f : MvPowerSeries (n) ℤ_[p]) := by
  constructor
  · rintro ⟨g, rfl⟩ m
    rw [Subring.coe_mul, coe_p_pow_intTate, coeff_C_mul]
    exact dvd_mul_right _ _
  · intro h
    choose q hq using h
    have hG : ofFun q ∈ intTate p n := by
      rw [mem_intTate, tendsto_zero_iff_norm_tendsto_zero]
      have hf := (mem_intTate.1 f.2)
      rw [tendsto_zero_iff_norm_tendsto_zero] at hf
      have hpk : 0 < ‖(p : ℤ_[p]) ^ k‖ := by
        rw [norm_pow]; exact pow_pos (padicInt_norm_p_pos p) k
      have := hf.div_const ‖(p : ℤ_[p]) ^ k‖
      rw [zero_div] at this
      refine this.congr fun m => ?_
      rw [coeff_ofFun, hq m, norm_mul, mul_div_cancel_left₀ _ hpk.ne']
    refine ⟨⟨_, hG⟩, Subtype.ext (ext fun m => ?_)⟩
    rw [Subring.coe_mul, coe_p_pow_intTate, coeff_C_mul, hq m, coeff_ofFun]

theorem intTate_sep (x : intTate p n) (h : ∀ k, (p : intTate p n) ^ k ∣ x) : x = 0 :=
  Subtype.ext (ext fun m =>
    padicInt_eq_zero_of_dvd p _ fun k => (dvd_intTate_iff k x).1 (h k) m)

theorem intTate_complete (f : ℕ → intTate p n)
    (h : ∀ k, (p : intTate p n) ^ k ∣ f (k + 1) - f k) :
    ∃ L, ∀ k, (p : intTate p n) ^ k ∣ L - f k := by
  have h' : ∀ m k, (p : ℤ_[p]) ^ k ∣
      coeff m (f (k + 1) : MvPowerSeries (n) ℤ_[p]) -
        coeff m (f k : MvPowerSeries (n) ℤ_[p]) :=
    fun m k => by
      have := (dvd_intTate_iff k _).1 (h k) m
      rwa [AddSubgroupClass.coe_sub, map_sub] at this
  choose L hL using fun m => padicInt_complete p _ (h' m)
  set ρ := ‖(p : ℤ_[p])‖
  have hLmem : ofFun L ∈ intTate p n := by
    rw [mem_intTate, NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (padicInt_norm_p_lt_one p)
    have hfk := NormedAddGroup.tendsto_nhds_zero.1 (mem_intTate.1 (f k).2) ε hε
    filter_upwards [hfk] with m hm
    have h1 : ‖L m - coeff m (f k : MvPowerSeries (n) ℤ_[p])‖ ≤ ρ ^ k :=
      (padicInt_dvd_iff p _ k).1 (hL m k)
    set c := coeff m (f k : MvPowerSeries (n) ℤ_[p])
    calc ‖coeff m (ofFun L)‖ = ‖(L m - c) + c‖ := by rw [sub_add_cancel, coeff_ofFun]
      _ ≤ max ‖L m - c‖ ‖c‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < ε := max_lt (h1.trans_lt hk) hm
  refine ⟨⟨_, hLmem⟩, fun k => (dvd_intTate_iff k _).2 fun m => ?_⟩
  rw [AddSubgroupClass.coe_sub, map_sub, coeff_ofFun]
  exact hL m k

end IntTate

section Reduction

open MvPowerSeries

variable {p : ℕ} [hp : Fact p.Prime] {n : Type}

theorem toZMod_eq_zero_iff (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

variable (p n) in
def redSeries : intTate p n →+* MvPowerSeries (n) (ZMod p) :=
  (MvPowerSeries.map PadicInt.toZMod).comp (intTate p n).subtype

theorem finite_support_red (f : intTate p n) :
    (Function.support fun m =>
      PadicInt.toZMod (coeff m (f : MvPowerSeries (n) ℤ_[p]))).Finite := by
  have hf := NormedAddGroup.tendsto_nhds_zero.1 (mem_intTate.1 f.2) 1 one_pos
  refine (Filter.eventually_cofinite.1 hf).subset fun m hm h => hm ?_
  exact (toZMod_eq_zero_iff _).2 ((PadicInt.norm_lt_one_iff_dvd _).1 h)

def redPoly (f : intTate p n) : MvPolynomial (n) (ZMod p) :=
  ∑ m ∈ (finite_support_red f).toFinset,
    MvPolynomial.monomial m (PadicInt.toZMod (coeff m (f : MvPowerSeries (n) ℤ_[p])))

theorem redSeries_eq (f : intTate p n) :
    redSeries p n f = MvPolynomial.coeToMvPowerSeries.ringHom (redPoly f) := by
  classical
  ext m
  rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe, redPoly,
    MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Set.Finite.mem_toFinset, Function.mem_support, ne_eq, ite_not]
  show PadicInt.toZMod (coeff m (f : MvPowerSeries (n) ℤ_[p])) = _
  split_ifs with h
  · exact h
  · rfl

variable (p n) in
abbrev polyRange : Subring (MvPowerSeries (n) (ZMod p)) :=
  (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial (n) (ZMod p) →+* _).range

variable (p n) in
def red : intTate p n →+* polyRange p n :=
  (redSeries p n).codRestrict _ fun f => ⟨redPoly f, (redSeries_eq f).symm⟩

theorem red_surjective : Function.Surjective (red p n) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rintro ⟨y, q, hq⟩
  let F := ofFun fun m => (((MvPolynomial.coeff m q).val : ℕ) : ℤ_[p])
  have hF : F ∈ intTate p n := by
    rw [mem_intTate]
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_cofinite.2 ((q.support.finite_toSet).subset fun m hm => ?_)
    simp only [Set.mem_ofPred_eq] at hm
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    intro h0
    apply hm
    rw [coeff_ofFun, h0]
    simp only [ZMod.val_zero, CharP.cast_eq_zero]
  refine ⟨⟨F, hF⟩, Subtype.ext (ext fun m => ?_)⟩
  show coeff m (redSeries p n ⟨F, hF⟩) = coeff m y
  rw [← hq, redSeries, RingHom.comp_apply, coeff_map, Subring.coe_subtype, coeff_ofFun,
    map_natCast, ZMod.natCast_zmod_val, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coeff_coe]

theorem red_eq_zero_iff (f : intTate p n) : red p n f = 0 ↔ (p : intTate p n) ∣ f := by
  rw [← pow_one (p : intTate p n), dvd_intTate_iff]
  simp only [pow_one, ← toZMod_eq_zero_iff]
  constructor
  · intro h m
    have := congrArg (fun g : polyRange p n => coeff m (g : MvPowerSeries (n) (ZMod p))) h
    simpa only [red, redSeries, RingHom.codRestrict_apply, RingHom.coe_comp,
      Subring.coe_subtype, Function.comp_apply, coeff_map, ZeroMemClass.coe_zero, coeff_zero]
      using this
  · intro h
    refine Subtype.ext (ext fun m => ?_)
    simpa only [red, redSeries, RingHom.codRestrict_apply, RingHom.coe_comp,
      Subring.coe_subtype, Function.comp_apply, coeff_map, ZeroMemClass.coe_zero, coeff_zero]
      using h m

theorem isNoetherianRing_intTate [Finite n] : IsNoetherianRing (intTate p n) :=
  isNoetherianRing_of_complete (p : intTate p n) intTate_sep intTate_complete (red p n)
    red_surjective red_eq_zero_iff

end Reduction

section RatTate

open MvPowerSeries

variable (p : ℕ) [hp : Fact p.Prime] (n : Type)

abbrev ratTate : Subring (MvPowerSeries (n) ℚ_[p]) :=
  IsRestricted.subring (fun _ => (1 : ℝ))

variable {p n}

theorem mem_ratTate {f : MvPowerSeries (n) ℚ_[p]} :
    f ∈ ratTate p n ↔ Tendsto (fun t => coeff t f) cofinite (𝓝 0) :=
  isRestricted_one_iff f

variable (p n) in
def intToRat : intTate p n →+* ratTate p n :=
  ((MvPowerSeries.map PadicInt.Coe.ringHom).comp (intTate p n).subtype).codRestrict _
    fun f => by
      rw [mem_ratTate, tendsto_zero_iff_norm_tendsto_zero]
      have hf := mem_intTate.1 f.2
      rw [tendsto_zero_iff_norm_tendsto_zero] at hf
      refine hf.congr fun m => ?_
      show _ = ‖coeff m (MvPowerSeries.map PadicInt.Coe.ringHom
        (f : MvPowerSeries (n) ℤ_[p]))‖
      rw [coeff_map]
      rfl

theorem coeff_intToRat (f : intTate p n) (m : n →₀ ℕ) :
    coeff m (intToRat p n f : MvPowerSeries (n) ℚ_[p]) =
      ((coeff m (f : MvPowerSeries (n) ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
  show coeff m (MvPowerSeries.map PadicInt.Coe.ringHom (f : MvPowerSeries (n) ℤ_[p])) = _
  rw [coeff_map]
  rfl

theorem intToRat_injective : Function.Injective (intToRat p n) := by
  intro f g h
  refine Subtype.ext (ext fun m => ?_)
  have := congrArg (fun x : ratTate p n => coeff m (x : MvPowerSeries (n) ℚ_[p])) h
  simp only [coeff_intToRat] at this
  exact Subtype.ext this

theorem isLocalization_ratTate :
    letI := (intToRat p n).toAlgebra
    IsLocalization (Submonoid.powers (p : intTate p n)) (ratTate p n) := by
  let := (intToRat p n).toAlgebra
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpC : ((p : ratTate p n) : MvPowerSeries (n) ℚ_[p]) = C (p : ℚ_[p]) := by
    simp only [SubringClass.coe_natCast, map_natCast]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    rw [map_pow, map_natCast]
    refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨C (p : ℚ_[p])⁻¹, ?_⟩, Subtype.ext ?_⟩)
    · exact MvPowerSeries.isRestricted_C _ _
    · rw [Subring.coe_mul, hpC, ← map_mul, mul_inv_cancel₀ hp0, map_one]
      rfl
  · intro z
    have hz := mem_ratTate.1 z.2
    rw [tendsto_zero_iff_norm_tendsto_zero] at hz
    obtain ⟨B, hB⟩ := hz.bddAbove_range_of_cofinite
    set ρ := ‖(p : ℚ_[p])‖
    have hB' : 0 < max B 1 := lt_max_of_lt_right one_pos
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hB') (Padic.norm_p_lt_one (p := p))
    have hbd : ∀ m, ‖(p : ℚ_[p]) ^ k * coeff m (z : MvPowerSeries (n) ℚ_[p])‖ ≤ 1 := by
      intro m
      rw [norm_mul, norm_pow]
      have h1 : ‖coeff m (z : MvPowerSeries (n) ℚ_[p])‖ ≤ max B 1 :=
        (hB ⟨m, rfl⟩).trans (le_max_left _ _)
      calc ρ ^ k * ‖coeff m (z : MvPowerSeries (n) ℚ_[p])‖ ≤ (max B 1)⁻¹ * max B 1 :=
            mul_le_mul hk.le h1 (norm_nonneg _) (inv_pos.2 hB').le
        _ = 1 := inv_mul_cancel₀ hB'.ne'
    let F := ofFun (σ := n) (R := ℤ_[p]) fun m =>
      (⟨(p : ℚ_[p]) ^ k * coeff m (z : MvPowerSeries (n) ℚ_[p]), hbd m⟩ : ℤ_[p])
    have hF : F ∈ intTate p n := by
      rw [mem_intTate, tendsto_zero_iff_norm_tendsto_zero]
      have := hz.const_mul (ρ ^ k)
      rw [mul_zero] at this
      refine this.congr fun m => ?_
      show _ = ‖(p : ℚ_[p]) ^ k * coeff m (z : MvPowerSeries (n) ℚ_[p])‖
      rw [norm_mul, norm_pow]
    have h1 : (algebraMap (intTate p n) (ratTate p n) ((p : intTate p n) ^ k) :
        MvPowerSeries (n) ℚ_[p]) = C ((p : ℚ_[p]) ^ k) := by
      rw [map_pow, map_natCast, Subring.coe_pow, hpC, map_pow]
    refine ⟨⟨⟨F, hF⟩, ⟨_, k, rfl⟩⟩, Subtype.ext (ext fun m => ?_)⟩
    show coeff m ((z : MvPowerSeries (n) ℚ_[p]) *
        (algebraMap (intTate p n) (ratTate p n) ((p : intTate p n) ^ k) :
          MvPowerSeries (n) ℚ_[p])) =
      coeff m (intToRat p n ⟨F, hF⟩ : MvPowerSeries (n) ℚ_[p])
    rw [h1, coeff_mul_C, coeff_intToRat, mul_comm]
    rfl
  · intro x y h
    exact ⟨1, by rw [intToRat_injective h]⟩

theorem isNoetherianRing_ratTate [Finite n] : IsNoetherianRing (ratTate p n) := by
  let := (intToRat p n).toAlgebra
  have := isLocalization_ratTate (p := p) (n := n)
  exact IsLocalization.isNoetherianRing (Submonoid.powers (p : intTate p n)) (ratTate p n)
    isNoetherianRing_intTate

end RatTate

section Model

open MvPowerSeries

theorem snQ2_first_case3 : CompleteSpace ℚ_[2] ∧ ∀ n : ℕ,
    IsNoetherianRing (intTate 2 (Fin n)) ∧ IsNoetherianRing (ratTate 2 (Fin n)) ∧
      (letI := (intToRat 2 (Fin n)).toAlgebra
       IsLocalization (Submonoid.powers (2 : intTate 2 (Fin n))) (ratTate 2 (Fin n))) := by
  refine ⟨inferInstance, fun n => ⟨isNoetherianRing_intTate, isNoetherianRing_ratTate, ?_⟩⟩
  have h := isLocalization_ratTate (p := 2) (n := Fin n)
  exact_mod_cast h

theorem snQ2_sep_two_not_nilpotent :
    IsPseudoUniformizer (2 : ℚ_[2]) ∧ ¬ IsNilpotent (2 : ℚ_[2]) ∧ T2Space ℚ_[2] := by
  refine ⟨?_, fun h => two_ne_zero (IsNilpotent.eq_zero h), inferInstance⟩
  have h := HuberRingSanity.isPseudoUniformizer_p_padic (p := 2)
  exact_mod_cast h

end Model

section Competitor

open MvPolynomial

def gaussBall (k : ℕ) : AddSubgroup (MvPolynomial ℕ ℚ_[2]) where
  carrier := {f | ∀ m, ‖coeff m f‖ ≤ ‖(2 : ℚ_[2])‖ ^ k}
  add_mem' {a b} ha hb m := by
    rw [coeff_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha m) (hb m))
  zero_mem' m := by
    rw [coeff_zero, norm_zero]
    exact pow_nonneg (norm_nonneg _) k
  neg_mem' {a} ha m := by
    rw [coeff_neg, norm_neg]
    exact ha m

theorem norm_two_le_one_Q2 : ‖(2 : ℚ_[2])‖ ≤ 1 := by
  have h := Padic.norm_p_lt_one (p := 2)
  exact_mod_cast h.le

theorem gaussBall_anti {i j : ℕ} (h : i ≤ j) : gaussBall j ≤ gaussBall i := fun _ hf m =>
  (hf m).trans (pow_le_pow_of_le_one (norm_nonneg _) norm_two_le_one_Q2 h)

theorem gaussBall_mul_of_le {a b : MvPolynomial ℕ ℚ_[2]} {r s : ℝ} (hs : 0 ≤ s)
    (ha : ∀ m, ‖coeff m a‖ ≤ r) (hb : ∀ m, ‖coeff m b‖ ≤ s) (m : ℕ →₀ ℕ) :
    ‖coeff m (a * b)‖ ≤ r * s := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (ha 0)
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs)
    fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul (ha _) (hb _) (norm_nonneg _) hr

theorem gaussBall_mul {i j : ℕ} {a b : MvPolynomial ℕ ℚ_[2]} (ha : a ∈ gaussBall i)
    (hb : b ∈ gaussBall j) : a * b ∈ gaussBall (i + j) := fun m => by
  rw [pow_add]
  exact gaussBall_mul_of_le (pow_nonneg (norm_nonneg _) _) ha hb m

theorem exists_gauss_bound (x : MvPolynomial ℕ ℚ_[2]) :
    ∃ l : ℕ, ∀ m, ‖(2 : ℚ_[2])‖ ^ l * ‖coeff m x‖ ≤ 1 := by
  set B := ∑ m ∈ x.support, ‖coeff m x‖
  have hB' : 0 < max B 1 := lt_max_of_lt_right one_pos
  have h2 : ‖(2 : ℚ_[2])‖ < 1 := by
    have h := Padic.norm_p_lt_one (p := 2)
    exact_mod_cast h
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hB') h2
  refine ⟨l, fun m => ?_⟩
  have hm : ‖coeff m x‖ ≤ max B 1 := by
    by_cases hs : m ∈ x.support
    · exact (Finset.single_le_sum (f := fun m => ‖coeff m x‖) (fun _ _ => norm_nonneg _) hs).trans
        (le_max_left _ _)
    · rw [notMem_support_iff.1 hs, norm_zero]
      exact hB'.le
  calc ‖(2 : ℚ_[2])‖ ^ l * ‖coeff m x‖ ≤ (max B 1)⁻¹ * max B 1 :=
        mul_le_mul hl.le hm (norm_nonneg _) (inv_pos.2 hB').le
    _ = 1 := inv_mul_cancel₀ hB'.ne'

theorem gaussPolyBasis : RingSubgroupsBasis gaussBall :=
  RingSubgroupsBasis.of_comm _
    (fun i j => ⟨max i j, le_inf (gaussBall_anti (le_max_left i j))
      (gaussBall_anti (le_max_right i j))⟩)
    (fun i => ⟨i, by
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact gaussBall_anti (Nat.le_add_right i i) (gaussBall_mul hu hv)⟩)
    (fun x i => by
      obtain ⟨l, hl⟩ := exists_gauss_bound x
      refine ⟨l + i, fun w hw => ?_⟩
      show ∀ m, ‖coeff m (x * w)‖ ≤ ‖(2 : ℚ_[2])‖ ^ i
      intro m
      rw [coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (pow_nonneg (norm_nonneg _) _) fun y _ => ?_
      rw [norm_mul]
      calc ‖coeff y.1 x‖ * ‖coeff y.2 w‖
          ≤ ‖coeff y.1 x‖ * (‖(2 : ℚ_[2])‖ ^ l * ‖(2 : ℚ_[2])‖ ^ i) :=
            mul_le_mul_of_nonneg_left (by rw [← pow_add]; exact hw y.2) (norm_nonneg _)
        _ = (‖(2 : ℚ_[2])‖ ^ l * ‖coeff y.1 x‖) * ‖(2 : ℚ_[2])‖ ^ i := by ring
        _ ≤ 1 * ‖(2 : ℚ_[2])‖ ^ i :=
            mul_le_mul_of_nonneg_right (hl _) (pow_nonneg (norm_nonneg _) _)
        _ = ‖(2 : ℚ_[2])‖ ^ i := one_mul _)

abbrev gaussPolyTop : TopologicalSpace (MvPolynomial ℕ ℚ_[2]) := gaussPolyBasis.topology

def gaussPolyA0 : Subring (MvPolynomial ℕ ℚ_[2]) where
  carrier := gaussBall 0
  mul_mem' ha hb := gaussBall_mul ha hb
  one_mem' m := by
    rw [coeff_one]
    split_ifs
    · rw [norm_one, pow_zero]
    · rw [norm_zero, pow_zero]
      exact zero_le_one
  add_mem' := add_mem
  zero_mem' := zero_mem _
  neg_mem' := neg_mem

theorem gaussPolyA0_span_pow (n : ℕ) :
    ((Ideal.span {(2 : gaussPolyA0)} ^ n : Ideal gaussPolyA0) : Set gaussPolyA0) =
      Subtype.val ⁻¹' (gaussBall n : Set (MvPolynomial ℕ ℚ_[2])) := by
  have h2C : ((2 : gaussPolyA0) : MvPolynomial ℕ ℚ_[2]) = C (2 : ℚ_[2]) := by
    rw [map_ofNat]
    rfl
  ext z
  rw [Ideal.span_singleton_pow, SetLike.mem_coe, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩ m
    show ‖coeff m ((a : MvPolynomial ℕ ℚ_[2]) * ((2 : gaussPolyA0) : MvPolynomial ℕ ℚ_[2]) ^ n)‖ ≤ _
    rw [h2C, ← map_pow, mul_comm, coeff_C_mul, norm_mul, norm_pow, mul_comm]
    calc ‖coeff m (a : MvPolynomial ℕ ℚ_[2])‖ * ‖(2 : ℚ_[2])‖ ^ n
        ≤ 1 * ‖(2 : ℚ_[2])‖ ^ n :=
          mul_le_mul_of_nonneg_right (by have := a.2 m; rwa [pow_zero] at this)
            (pow_nonneg (norm_nonneg _) _)
      _ = ‖(2 : ℚ_[2])‖ ^ n := one_mul _
  · intro hz
    have hpos : 0 < ‖(2 : ℚ_[2])‖ ^ n := pow_pos (norm_pos_iff.2 two_ne_zero) n
    have hw : C ((2 : ℚ_[2]) ^ n)⁻¹ * (z : MvPolynomial ℕ ℚ_[2]) ∈ gaussPolyA0 := fun m => by
      rw [coeff_C_mul, norm_mul, norm_inv, norm_pow, pow_zero]
      calc (‖(2 : ℚ_[2])‖ ^ n)⁻¹ * ‖coeff m (z : MvPolynomial ℕ ℚ_[2])‖
          ≤ (‖(2 : ℚ_[2])‖ ^ n)⁻¹ * ‖(2 : ℚ_[2])‖ ^ n :=
            mul_le_mul_of_nonneg_left (hz m) (inv_pos.2 hpos).le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    refine ⟨⟨_, hw⟩, Subtype.ext ?_⟩
    rw [Subring.coe_mul, Subring.coe_pow]
    show C ((2 : ℚ_[2]) ^ n)⁻¹ * (z : MvPolynomial ℕ ℚ_[2]) *
      ((2 : gaussPolyA0) : MvPolynomial ℕ ℚ_[2]) ^ n =
      (z : MvPolynomial ℕ ℚ_[2])
    rw [h2C, ← map_pow, mul_comm, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (pow_ne_zero n two_ne_zero), map_one, one_mul]

theorem isTateRing_gaussPoly : @IsTateRing (MvPolynomial ℕ ℚ_[2]) _ gaussPolyTop := by
  let _ : TopologicalSpace (MvPolynomial ℕ ℚ_[2]) := gaussPolyTop
  have _ : IsTopologicalRing (MvPolynomial ℕ ℚ_[2]) :=
    gaussPolyBasis.nonarchimedean.toIsTopologicalRing
  have hopen : ∀ n : ℕ, IsOpen (gaussBall n : Set (MvPolynomial ℕ ℚ_[2])) :=
    fun n => (gaussPolyBasis.openAddSubgroup n).isOpen
  have hadic : IsAdic (Ideal.span {(2 : gaussPolyA0)}) := by
    rw [isAdic_iff]
    refine ⟨fun n => ?_, fun s hs => ?_⟩
    · rw [gaussPolyA0_span_pow]
      exact (hopen n).preimage continuous_subtype_val
    · obtain ⟨u, hu, hus⟩ := (mem_nhds_induced Subtype.val _ s).mp hs
      obtain ⟨i, -, hi⟩ := gaussPolyBasis.hasBasis_nhds_zero.mem_iff.mp hu
      refine ⟨i, fun z hz => hus (hi ?_)⟩
      rw [gaussPolyA0_span_pow] at hz
      exact hz
  have hH : IsHuberRing (MvPolynomial ℕ ℚ_[2]) :=
    ⟨⟨gaussPolyA0, hopen 0, _, Submodule.fg_span_singleton _, hadic⟩⟩
  refine ⟨⟨C 2, (Ne.isUnit two_ne_zero).map C, ?_⟩⟩
  show Tendsto (fun n : ℕ => (C (2 : ℚ_[2])) ^ n) atTop (𝓝 0)
  refine gaussPolyBasis.hasBasis_nhds_zero.tendsto_right_iff.2 fun i _ =>
    eventually_atTop.2 ⟨i, fun n hn m => ?_⟩
  rw [← map_pow, coeff_C]
  split_ifs
  · rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) norm_two_le_one_Q2 hn
  · rw [norm_zero]
    exact pow_nonneg (norm_nonneg _) i

theorem not_isNoetherianRing_gaussPoly : ¬ IsNoetherianRing (MvPolynomial ℕ ℚ_[2]) := by
  intro h
  let J : ℕ →o Submodule (MvPolynomial ℕ ℚ_[2]) (MvPolynomial ℕ ℚ_[2]) :=
    ⟨fun k => Ideal.span (X '' Set.Iio k),
      fun a b hab => Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio hab))⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr h J
  have hmem : (X n : MvPolynomial ℕ ℚ_[2]) ∈ J (n + 1) :=
    Ideal.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩
  rw [← hn (n + 1) (Nat.le_succ n)] at hmem
  let φ : MvPolynomial ℕ ℚ_[2] →+* ℚ_[2] := eval fun i => if i = n then 1 else 0
  have hle : Ideal.span (X '' Set.Iio n) ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, eval_X, if_neg (Nat.ne_of_lt hi)]
  have h1 := hle hmem
  rw [RingHom.mem_ker, eval_X, if_pos rfl] at h1
  exact one_ne_zero h1

end Competitor

section Curry

open MvPowerSeries

variable {σ τ R : Type*} [CommRing R] [DecidableEq σ] [DecidableEq τ]

end Curry

section TateT

open MvPowerSeries

def tBall (k : ℕ) : AddSubgroup (ratTate 2 (Fin 1)) where
  carrier := {f | ∀ m, ‖coeff m (f : MvPowerSeries (Fin 1) ℚ_[2])‖ ≤ ‖(2 : ℚ_[2])‖ ^ k}
  add_mem' {a b} ha hb m := by
    rw [Subring.coe_add, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha m) (hb m))
  zero_mem' m := by
    rw [ZeroMemClass.coe_zero, map_zero, norm_zero]
    exact pow_nonneg (norm_nonneg _) k
  neg_mem' {a} ha m := by
    rw [NegMemClass.coe_neg, map_neg, norm_neg]
    exact ha m

theorem tBall_anti {i j : ℕ} (h : i ≤ j) : tBall j ≤ tBall i := fun _ hf m =>
  (hf m).trans (pow_le_pow_of_le_one (norm_nonneg _) norm_two_le_one_Q2 h)

theorem tBall_mul_of_le {a b : MvPowerSeries (Fin 1) ℚ_[2]} {r s : ℝ} (hs : 0 ≤ s)
    (ha : ∀ m, ‖coeff m a‖ ≤ r) (hb : ∀ m, ‖coeff m b‖ ≤ s) (m : Fin 1 →₀ ℕ) :
    ‖coeff m (a * b)‖ ≤ r * s := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (ha 0)
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs)
    fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul (ha _) (hb _) (norm_nonneg _) hr

theorem tBall_mul {i j : ℕ} {a b : ratTate 2 (Fin 1)} (ha : a ∈ tBall i) (hb : b ∈ tBall j) :
    a * b ∈ tBall (i + j) := fun m => by
  rw [pow_add, Subring.coe_mul]
  exact tBall_mul_of_le (pow_nonneg (norm_nonneg _) _) ha hb m

theorem exists_tBound (f : ratTate 2 (Fin 1)) :
    ∃ l : ℕ, ∀ m, ‖(2 : ℚ_[2])‖ ^ l * ‖coeff m (f : MvPowerSeries (Fin 1) ℚ_[2])‖ ≤ 1 := by
  have hz := mem_ratTate.1 f.2
  rw [tendsto_zero_iff_norm_tendsto_zero] at hz
  obtain ⟨B, hB⟩ := hz.bddAbove_range_of_cofinite
  have hB' : 0 < max B 1 := lt_max_of_lt_right one_pos
  have h2 : ‖(2 : ℚ_[2])‖ < 1 := by
    have h := Padic.norm_p_lt_one (p := 2)
    exact_mod_cast h
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hB') h2
  refine ⟨l, fun m => ?_⟩
  have hm : ‖coeff m (f : MvPowerSeries (Fin 1) ℚ_[2])‖ ≤ max B 1 :=
    (hB ⟨m, rfl⟩).trans (le_max_left _ _)
  calc ‖(2 : ℚ_[2])‖ ^ l * ‖coeff m (f : MvPowerSeries (Fin 1) ℚ_[2])‖
      ≤ (max B 1)⁻¹ * max B 1 := mul_le_mul hl.le hm (norm_nonneg _) (inv_pos.2 hB').le
    _ = 1 := inv_mul_cancel₀ hB'.ne'

theorem tBasis : RingSubgroupsBasis tBall :=
  RingSubgroupsBasis.of_comm _
    (fun i j => ⟨max i j, le_inf (tBall_anti (le_max_left i j))
      (tBall_anti (le_max_right i j))⟩)
    (fun i => ⟨i, by
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact tBall_anti (Nat.le_add_right i i) (tBall_mul hu hv)⟩)
    (fun x i => by
      obtain ⟨l, hl⟩ := exists_tBound x
      refine ⟨l + i, fun w hw => ?_⟩
      show ∀ m, ‖coeff m ((x * w : ratTate 2 (Fin 1)) : MvPowerSeries (Fin 1) ℚ_[2])‖ ≤
        ‖(2 : ℚ_[2])‖ ^ i
      intro m
      rw [Subring.coe_mul, coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (pow_nonneg (norm_nonneg _) _) fun y _ => ?_
      rw [norm_mul]
      calc ‖coeff y.1 (x : MvPowerSeries (Fin 1) ℚ_[2])‖ *
            ‖coeff y.2 (w : MvPowerSeries (Fin 1) ℚ_[2])‖
          ≤ ‖coeff y.1 (x : MvPowerSeries (Fin 1) ℚ_[2])‖ *
            (‖(2 : ℚ_[2])‖ ^ l * ‖(2 : ℚ_[2])‖ ^ i) :=
            mul_le_mul_of_nonneg_left (by rw [← pow_add]; exact hw y.2) (norm_nonneg _)
        _ = (‖(2 : ℚ_[2])‖ ^ l * ‖coeff y.1 (x : MvPowerSeries (Fin 1) ℚ_[2])‖) *
            ‖(2 : ℚ_[2])‖ ^ i := by ring
        _ ≤ 1 * ‖(2 : ℚ_[2])‖ ^ i :=
            mul_le_mul_of_nonneg_right (hl _) (pow_nonneg (norm_nonneg _) _)
        _ = ‖(2 : ℚ_[2])‖ ^ i := one_mul _)

local instance gaussTateTop : TopologicalSpace (ratTate 2 (Fin 1)) := tBasis.topology

def tScal (c : ℚ_[2]) : ratTate 2 (Fin 1) := ⟨C c, MvPowerSeries.isRestricted_C _ _⟩

def tA0 : Subring (ratTate 2 (Fin 1)) where
  carrier := tBall 0
  mul_mem' ha hb := tBall_mul ha hb
  one_mem' m := by
    rw [OneMemClass.coe_one, coeff_one]
    split_ifs
    · rw [norm_one, pow_zero]
    · rw [norm_zero, pow_zero]
      exact zero_le_one
  add_mem' := add_mem
  zero_mem' := zero_mem _
  neg_mem' := neg_mem

theorem coe_two_tA0 :
    (((2 : tA0) : ratTate 2 (Fin 1)) : MvPowerSeries (Fin 1) ℚ_[2]) = C (2 : ℚ_[2]) := by
  rw [map_ofNat]
  rfl

theorem tA0_span_pow (n : ℕ) :
    ((Ideal.span {(2 : tA0)} ^ n : Ideal tA0) : Set tA0) =
      Subtype.val ⁻¹' (tBall n : Set (ratTate 2 (Fin 1))) := by
  ext z
  rw [Ideal.span_singleton_pow, SetLike.mem_coe, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩ m
    show ‖coeff m (((a * 2 ^ n : tA0) : ratTate 2 (Fin 1)) : MvPowerSeries (Fin 1) ℚ_[2])‖ ≤ _
    simp only [Subring.coe_mul, Subring.coe_pow]
    rw [coe_two_tA0, ← map_pow, mul_comm, coeff_C_mul, norm_mul, norm_pow, mul_comm]
    calc ‖coeff m ((a : ratTate 2 (Fin 1)) : MvPowerSeries (Fin 1) ℚ_[2])‖ * ‖(2 : ℚ_[2])‖ ^ n
        ≤ 1 * ‖(2 : ℚ_[2])‖ ^ n :=
          mul_le_mul_of_nonneg_right (by have := a.2 m; rwa [pow_zero] at this)
            (pow_nonneg (norm_nonneg _) _)
      _ = ‖(2 : ℚ_[2])‖ ^ n := one_mul _
  · intro hz
    have hpos : 0 < ‖(2 : ℚ_[2])‖ ^ n := pow_pos (norm_pos_iff.2 two_ne_zero) n
    have hw : tScal ((2 : ℚ_[2]) ^ n)⁻¹ * (z : ratTate 2 (Fin 1)) ∈ tA0 := fun m => by
      show ‖coeff m (C ((2 : ℚ_[2]) ^ n)⁻¹ *
        ((z : ratTate 2 (Fin 1)) : MvPowerSeries (Fin 1) ℚ_[2]))‖ ≤ _
      rw [coeff_C_mul, norm_mul, norm_inv, norm_pow, pow_zero]
      calc (‖(2 : ℚ_[2])‖ ^ n)⁻¹ *
            ‖coeff m ((z : ratTate 2 (Fin 1)) : MvPowerSeries (Fin 1) ℚ_[2])‖
          ≤ (‖(2 : ℚ_[2])‖ ^ n)⁻¹ * ‖(2 : ℚ_[2])‖ ^ n :=
            mul_le_mul_of_nonneg_left (hz m) (inv_pos.2 hpos).le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    refine ⟨⟨_, hw⟩, Subtype.ext (Subtype.ext ?_)⟩
    simp only [Subring.coe_mul, Subring.coe_pow]
    rw [coe_two_tA0]
    show C ((2 : ℚ_[2]) ^ n)⁻¹ * ((z : ratTate 2 (Fin 1)) : MvPowerSeries (Fin 1) ℚ_[2]) *
      C (2 : ℚ_[2]) ^ n = ((z : ratTate 2 (Fin 1)) : MvPowerSeries (Fin 1) ℚ_[2])
    rw [← map_pow, mul_comm, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (pow_ne_zero n two_ne_zero), map_one, one_mul]

theorem isPseudoUniformizer_tScal_two : IsPseudoUniformizer (tScal 2) := by
  let : TopologicalSpace (ratTate 2 (Fin 1)) := gaussTateTop
  refine ⟨isUnit_iff_exists_inv.2 ⟨tScal 2⁻¹, Subtype.ext ?_⟩, ?_⟩
  · show C (2 : ℚ_[2]) * C 2⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  · show Tendsto (fun n : ℕ => tScal 2 ^ n) atTop (𝓝 0)
    refine tBasis.hasBasis_nhds_zero.tendsto_right_iff.2 fun i _ =>
      eventually_atTop.2 ⟨i, fun n hn m => ?_⟩
    show ‖coeff m (((tScal 2 ^ n : ratTate 2 (Fin 1))) : MvPowerSeries (Fin 1) ℚ_[2])‖ ≤ _
    rw [Subring.coe_pow]
    show ‖coeff m (C (2 : ℚ_[2]) ^ n)‖ ≤ _
    rw [← map_pow, coeff_C]
    split_ifs
    · rw [norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg _) norm_two_le_one_Q2 hn
    · rw [norm_zero]
      exact pow_nonneg (norm_nonneg _) i

theorem isTateRing_ratTateT : IsTateRing (ratTate 2 (Fin 1)) := by
  let : TopologicalSpace (ratTate 2 (Fin 1)) := gaussTateTop
  have _ : IsTopologicalRing (ratTate 2 (Fin 1)) := tBasis.nonarchimedean.toIsTopologicalRing
  have hopen : ∀ n : ℕ, IsOpen (tBall n : Set (ratTate 2 (Fin 1))) :=
    fun n => (tBasis.openAddSubgroup n).isOpen
  have hadic : IsAdic (Ideal.span {(2 : tA0)}) := by
    rw [isAdic_iff]
    refine ⟨fun n => ?_, fun s hs => ?_⟩
    · rw [tA0_span_pow]
      exact (hopen n).preimage continuous_subtype_val
    · obtain ⟨u, hu, hus⟩ := (mem_nhds_induced Subtype.val _ s).mp hs
      obtain ⟨i, -, hi⟩ := tBasis.hasBasis_nhds_zero.mem_iff.mp hu
      refine ⟨i, fun z hz => hus (hi ?_)⟩
      rw [tA0_span_pow] at hz
      exact hz
  have hH : IsHuberRing (ratTate 2 (Fin 1)) :=
    ⟨⟨tA0, hopen 0, _, Submodule.fg_span_singleton _, hadic⟩⟩
  exact ⟨⟨tScal 2, isPseudoUniformizer_tScal_two⟩⟩

end TateT

end

end AlgebraHuberRingPrintModels

namespace HuberRingSanity

/-- A topology on `ℚ` whose open sets are the sets of integers and `ℚ` itself: the integers are
a ring of definition, the whole ring is a ring of integral elements, and yet `ℚ` is not a
topological ring, so not a Huber ring. -/
theorem exists_isRingOfDefinition_isRingOfIntegralElements_not_isHuberRing :
    ∃ t : TopologicalSpace ℚ,
      (∃ A₀ : Subring ℚ, @Subring.IsRingOfDefinition ℚ _ t A₀) ∧
        @Subring.IsRingOfIntegralElements ℚ _ t ⊤ ∧ ¬ @IsHuberRing ℚ _ t := by
  obtain ⟨t, ht⟩ : ∃ t : TopologicalSpace ℚ, ∀ U : Set ℚ,
      t.IsOpen U ↔ (U ⊆ Set.range ((↑) : ℤ → ℚ) ∨ U = Set.univ) := by
    refine ⟨{ IsOpen := fun U => U ⊆ Set.range ((↑) : ℤ → ℚ) ∨ U = Set.univ
              isOpen_univ := Or.inr rfl
              isOpen_inter := ?_
              isOpen_sUnion := ?_ }, fun U => Iff.rfl⟩
    · rintro U V (hU | rfl) (hV | rfl)
      · exact Or.inl (Set.inter_subset_left.trans hU)
      · exact Or.inl (Set.inter_subset_left.trans hU)
      · exact Or.inl (Set.inter_subset_right.trans hV)
      · exact Or.inr (Set.univ_inter _)
    · intro S hS
      by_cases h : ∀ U ∈ S, U ⊆ Set.range ((↑) : ℤ → ℚ)
      · exact Or.inl (Set.sUnion_subset h)
      · obtain ⟨U, hU, hU'⟩ := not_forall₂.mp h
        rcases hS U hU with h1 | rfl
        · exact absurd h1 hU'
        · exact Or.inr (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem hU))
  refine ⟨t, ⟨⊥, (ht _).mpr (Or.inl fun x hx => Subring.mem_bot.mp hx), ⊥, Submodule.fg_bot, ?_⟩,
    ?_, fun h => ?_⟩
  · letI : TopologicalSpace ℚ := t
    have hd : DiscreteTopology (⊥ : Subring ℚ) := by
      refine discreteTopology_iff_isOpen_singleton.mpr fun a => ?_
      refine ⟨{(a : ℚ)}, (ht _).mpr (Or.inl ?_), ?_⟩
      · rintro _ rfl
        exact Subring.mem_bot.mp a.2
      · ext b
        exact ⟨fun hb => Subtype.ext hb, fun hb => congrArg Subtype.val hb⟩
    exact is_bot_adic_iff.mpr hd
  · letI : TopologicalSpace ℚ := t
    have h0 : ({0} : Set ℚ) ∈ 𝓝 (0 : ℚ) :=
      IsOpen.mem_nhds ((ht _).mpr (Or.inl fun x hx => ⟨0, by rw [hx, Int.cast_zero]⟩)) rfl
    refine ⟨(ht _).mpr (Or.inr (Subring.coe_top)),
      isIntegrallyClosedIn_iff.mpr ⟨fun _ _ h => Subtype.ext h,
        fun {x} _ => ⟨⟨x, Subring.mem_top x⟩, rfl⟩⟩, fun x _ U hU => ⟨{0}, h0, fun v hv s _ => ?_⟩⟩
    rw [Set.mem_singleton_iff.mp hv, zero_mul]
    exact mem_of_mem_nhds hU
  · letI : TopologicalSpace ℚ := t
    have : IsTopologicalRing ℚ := h.toIsTopologicalRing
    have hc : Continuous (fun x : ℚ => 2 * x) := continuous_const_mul 2
    have ho := (ht _).mp (hc.isOpen_preimage {1} ((ht _).mpr (Or.inl ?_)))
    · rcases ho with h1 | h1
      · obtain ⟨n, hn⟩ := h1 (show (1 / 2 : ℚ) ∈ (fun x : ℚ => 2 * x) ⁻¹' {1} by norm_num)
        have h2 : ((2 * n : ℤ) : ℚ) = 1 := by
          push_cast
          rw [hn]
          norm_num
        have h3 : 2 * n = 1 := by exact_mod_cast h2
        omega
      · have h0 : (0 : ℚ) ∈ (fun x : ℚ => 2 * x) ⁻¹' {1} := h1 ▸ Set.mem_univ 0
        norm_num at h0
    · rintro _ rfl
      exact ⟨1, Int.cast_one⟩

/-- An adic topological ring need not be a Huber ring: in countably many variables over a field,
with the adic topology of the polynomials without constant term, no open subring has a finitely
generated ideal of definition. -/
theorem exists_isAdicRing_and_not_isHuberRing :
    ∃ t : TopologicalSpace (MvPolynomial ℕ ℚ),
      @IsTopologicalRing _ t _ ∧ @IsAdicRing _ _ t ∧ ¬ @IsHuberRing _ _ t := by
  let t := (InfiniteAdic.augmentation ℚ).adicTopology
  refine ⟨t, ((InfiniteAdic.augmentation ℚ).nonarchimedean).toIsTopologicalRing,
    { exists_isAdic := ⟨InfiniteAdic.augmentation ℚ, rfl⟩ }, fun h => ?_⟩
  obtain ⟨A₀, hopen, J, hfg, hJ⟩ := h.exists_isRingOfDefinition
  exact InfiniteAdic.not_isAdic_of_fg hopen J hfg hJ

theorem exists_isRingOfDefinition_and_not_isHuberRing :
    ∃ t : TopologicalSpace ℚ,
      (∃ A₀ : Subring ℚ, @Subring.IsRingOfDefinition ℚ _ t A₀) ∧ ¬ @IsHuberRing ℚ _ t := by
  obtain ⟨t, h1, -, h3⟩ := exists_isRingOfDefinition_isRingOfIntegralElements_not_isHuberRing
  exact ⟨t, h1, h3⟩

/-- A ring of integral elements does not make a Huber pair by itself: for a suitable topology on
`ℚ` there is one, and there is no Huber pair, because `ℚ` is then no Huber ring. -/
theorem exists_isRingOfIntegralElements_and_isEmpty_huberPair :
    ∃ t : TopologicalSpace ℚ,
      (∃ R : Subring ℚ, @Subring.IsRingOfIntegralElements ℚ _ t R) ∧
        IsEmpty (@HuberPair ℚ _ t) := by
  obtain ⟨t, -, h2, h3⟩ := exists_isRingOfDefinition_isRingOfIntegralElements_not_isHuberRing
  exact ⟨t, ⟨⊤, h2⟩, ⟨fun P => h3 P.isHuberRing⟩⟩

section PowerBoundedSubring

variable {A : Type*} [CommRing A] [TopologicalSpace A]

theorem isBounded_image2_mul {S T : Set A} (hS : TopologicalRing.IsBounded S)
    (hT : TopologicalRing.IsBounded T) : TopologicalRing.IsBounded (Set.image2 (· * ·) S T) := by
  intro U hU
  obtain ⟨W, hW, hWT⟩ := hT U hU
  obtain ⟨V, hV, hVS⟩ := hS W hW
  refine ⟨V, hV, ?_⟩
  rintro v hv _ ⟨s, hs, t, ht, rfl⟩
  rw [← mul_assoc]
  exact hWT _ (hVS v hv s hs) t ht

theorem isBounded_of_subset {S T : Set A} (hST : S ⊆ T) (hT : TopologicalRing.IsBounded T) :
    TopologicalRing.IsBounded S := by
  intro U hU
  obtain ⟨V, hV, hVT⟩ := hT U hU
  exact ⟨V, hV, fun v hv s hs => hVT v hv s (hST hs)⟩

theorem isBounded_addSubgroupClosure
    (hG : ∀ U ∈ 𝓝 (0 : A), ∃ G : AddSubgroup A, (G : Set A) ∈ 𝓝 (0 : A) ∧ (G : Set A) ⊆ U)
    {S : Set A} (hS : TopologicalRing.IsBounded S) :
    TopologicalRing.IsBounded (AddSubgroup.closure S : Set A) := by
  intro U hU
  obtain ⟨G, hG0, hGU⟩ := hG U hU
  obtain ⟨V, hV, hVS⟩ := hS G hG0
  refine ⟨V, hV, fun v hv t ht => hGU ?_⟩
  have hle : AddSubgroup.closure S ≤ G.comap (AddMonoidHom.mulLeft v) :=
    (AddSubgroup.closure_le _).mpr fun s hs => hVS v hv s hs
  exact hle ht

theorem exists_subring_coe_eq_powerBounded_of_addSubgroup_basis
    (hG : ∀ U ∈ 𝓝 (0 : A), ∃ G : AddSubgroup A, (G : Set A) ∈ 𝓝 (0 : A) ∧ (G : Set A) ⊆ U) :
    ∃ S : Subring A, (S : Set A) = powerBounded A := by
  have hmul : ∀ {x y : A}, IsPowerBounded x → IsPowerBounded y →
      Set.range (fun n : ℕ => (x * y) ^ n) ⊆
        Set.image2 (· * ·) (Set.range (x ^ · : ℕ → A)) (Set.range (y ^ · : ℕ → A)) := by
    rintro x y - - _ ⟨n, rfl⟩
    exact ⟨x ^ n, ⟨n, rfl⟩, y ^ n, ⟨n, rfl⟩, (mul_pow x y n).symm⟩
  refine ⟨
    { carrier := powerBounded A
      mul_mem' := fun {x y} hx hy =>
        isBounded_of_subset (hmul hx hy) (isBounded_image2_mul hx hy)
      one_mem' := ?_
      add_mem' := fun {x y} hx hy => ?_
      zero_mem' := ?_
      neg_mem' := fun {x} hx => ?_ }, rfl⟩
  · intro U hU
    refine ⟨U, hU, ?_⟩
    rintro v hv _ ⟨n, rfl⟩
    show v * 1 ^ n ∈ U
    rw [one_pow, mul_one]
    exact hv
  · refine isBounded_of_subset ?_
      (isBounded_addSubgroupClosure hG (isBounded_image2_mul hx hy))
    rintro _ ⟨n, rfl⟩
    show (x + y) ^ n ∈ AddSubgroup.closure _
    rw [add_pow]
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    have hk : x ^ k * y ^ (n - k) ∈ Set.image2 (· * ·) (Set.range (x ^ · : ℕ → A))
        (Set.range (y ^ · : ℕ → A)) := ⟨x ^ k, ⟨k, rfl⟩, y ^ (n - k), ⟨n - k, rfl⟩, rfl⟩
    rw [mul_comm, ← nsmul_eq_mul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure hk) _
  · intro U hU
    refine ⟨U, hU, ?_⟩
    rintro v hv _ ⟨n, rfl⟩
    show v * 0 ^ n ∈ U
    rcases n with _ | n
    · rw [pow_zero, mul_one]
      exact hv
    · rw [zero_pow (Nat.succ_ne_zero n), mul_zero]
      exact mem_of_mem_nhds hU
  · refine isBounded_of_subset ?_ (isBounded_addSubgroupClosure hG hx)
    rintro _ ⟨n, rfl⟩
    show (-x) ^ n ∈ AddSubgroup.closure _
    have hxn : x ^ n ∈ AddSubgroup.closure (Set.range (x ^ · : ℕ → A)) :=
      AddSubgroup.subset_closure ⟨n, rfl⟩
    rcases neg_one_pow_eq_or A n with h | h
    · rw [neg_pow, h, one_mul]
      exact hxn
    · rw [neg_pow, h, neg_one_mul]
      exact neg_mem hxn

theorem exists_addSubgroup_nhds_subset [IsHuberRing A] :
    ∀ U ∈ 𝓝 (0 : A), ∃ G : AddSubgroup A, (G : Set A) ∈ 𝓝 (0 : A) ∧ (G : Set A) ⊆ U := by
  obtain ⟨A₀, hA₀, I, -, hI⟩ := IsHuberRing.exists_isRingOfDefinition (A := A)
  obtain ⟨hopen, hbasis⟩ := isAdic_iff.mp hI
  intro U hU
  have hU' : Subtype.val ⁻¹' U ∈ 𝓝 (0 : A₀) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨n, hn⟩ := hbasis _ hU'
  refine ⟨(I ^ n).toAddSubgroup.map A₀.subtype.toAddMonoidHom, ?_, ?_⟩
  · rw [AddSubgroup.coe_map]
    exact (hA₀.isOpenMap_subtype_val _ (hopen n)).mem_nhds ⟨0, (I ^ n).zero_mem, rfl⟩
  · rw [AddSubgroup.coe_map]
    rintro _ ⟨a, ha, rfl⟩
    exact hn ha

theorem exists_subring_coe_eq_powerBounded [IsHuberRing A] :
    ∃ S : Subring A, (S : Set A) = powerBounded A :=
  exists_subring_coe_eq_powerBounded_of_addSubgroup_basis exists_addSubgroup_nhds_subset

end PowerBoundedSubring

theorem isPowerBounded_real_iff (x : ℝ) : IsPowerBounded x ↔ |x| ≤ 1 := by
  refine ⟨fun h => not_lt.mp fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨V, hV, hVS⟩ := h (Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / δ) hx
    have hv : δ / 2 ∈ V := hδV (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith)
    have h1 := hVS (δ / 2) hv (x ^ n) ⟨n, rfl⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (half_pos hδ)] at h1
    rw [div_lt_iff₀ hδ] at hn
    linarith
  · intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, ?_⟩
    rintro v hv _ ⟨n, rfl⟩
    apply hball
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hv ⊢
    rw [abs_mul, abs_pow]
    calc |v| * |x| ^ n ≤ |v| * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg x) hx) (abs_nonneg v)
      _ < ε := by rwa [mul_one]

theorem not_exists_subring_coe_eq_powerBounded_real :
    ¬ ∃ S : Subring ℝ, (S : Set ℝ) = powerBounded ℝ := by
  rintro ⟨S, hS⟩
  have h2 : (2 : ℝ) ∈ (S : Set ℝ) := by
    rw [← one_add_one_eq_two]
    exact S.add_mem S.one_mem S.one_mem
  rw [hS] at h2
  have h := (isPowerBounded_real_iff 2).mp h2
  rw [abs_two] at h
  norm_num at h

section DualNumber

variable {p : ℕ} [hp : Fact p.Prime]

/-- In the dual numbers `ℚ_p[ε]` the subring `ℤ_p ⊕ ℤ_p ε` is a ring of definition, with ideal of
definition generated by `p`. -/
theorem isRingOfDefinition_unitBall_dualNumber :
    (PadicDualNumber.unitBall p).IsRingOfDefinition :=
  ⟨PadicDualNumber.isOpen_unitBall, Ideal.span {PadicDualNumber.uniformizer p},
    Submodule.fg_span_singleton _, PadicDualNumber.isAdic_span_uniformizer⟩

/-- The dual numbers over `ℚ_p` are a Huber ring. -/
theorem isHuberRing_dualNumber_padic : IsHuberRing (DualNumber ℚ_[p]) where
  exists_isRingOfDefinition := ⟨_, isRingOfDefinition_unitBall_dualNumber⟩

/-- Every multiple of `ε` is power-bounded: it is nilpotent, so has finitely many powers. -/
theorem isPowerBounded_inr_dualNumber (b : ℚ_[p]) :
    IsPowerBounded (TrivSqZeroExt.inr b : DualNumber ℚ_[p]) := by
  intro U hU
  obtain ⟨V, hV, h⟩ := exists_nhds_zero_mul_mem_of_finite
    (S := {1, TrivSqZeroExt.inr b, 0}) (Set.toFinite _) hU
  exact ⟨V, hV, fun v hv s hs => h v hv s (PadicDualNumber.range_pow_inr_subset b hs)⟩

/-- The power-bounded elements of `ℚ_p[ε]` contain the unbounded line `ℚ_p ε`, so they do not
form a bounded set. -/
theorem not_isBounded_powerBounded_dualNumber :
    ¬ TopologicalRing.IsBounded (powerBounded (DualNumber ℚ_[p])) := by
  intro h
  have hU : {x : DualNumber ℚ_[p] | ‖x.snd‖ < 1} ∈ 𝓝 (0 : DualNumber ℚ_[p]) := by
    refine (isOpen_lt (continuous_norm.comp TrivSqZeroExt.continuous_snd)
      continuous_const).mem_nhds ?_
    show ‖(0 : DualNumber ℚ_[p]).snd‖ < 1
    rw [TrivSqZeroExt.snd_zero, norm_zero]
    exact zero_lt_one
  obtain ⟨V, hV, hVS⟩ := h _ hU
  exact PadicDualNumber.not_exists_nhds_mul_inr
    ⟨V, hV, fun v hv b => hVS v hv _ (isPowerBounded_inr_dualNumber b)⟩

/-- The dual numbers over `ℚ_p` are a Huber ring that is not uniform. -/
theorem not_isUniformHuberRing_dualNumber_padic : ¬ IsUniformHuberRing (DualNumber ℚ_[p]) :=
  fun h => not_isBounded_powerBounded_dualNumber h.isBounded_powerBounded

end DualNumber

theorem isHuberRing_dualNumber_padic_three : IsHuberRing (DualNumber ℚ_[3]) :=
  isHuberRing_dualNumber_padic

theorem not_isUniformHuberRing_dualNumber_padic_three :
    ¬ IsUniformHuberRing (DualNumber ℚ_[3]) :=
  not_isUniformHuberRing_dualNumber_padic

section TateAlgebra

open Pointwise

variable {k : Type*} [NontriviallyNormedField k] {R : Type*} [CommRing R] [TopologicalSpace R]
  [Algebra k R] [ContinuousSMul k R]

/-- In a topological algebra over a nontrivially normed field, the multiples `c * ϖ ^ n` of the
powers of a scalar `ϖ` of norm less than `1` eventually lie in every neighbourhood of `0`. -/
theorem eventually_algebraMap_mul_pow_mem {ϖ : k} (hϖ : ‖ϖ‖ < 1) (c : k) {U : Set R}
    (hU : U ∈ 𝓝 (0 : R)) : ∀ᶠ n : ℕ in atTop, algebraMap k R (c * ϖ ^ n) ∈ U := by
  have h1 : Tendsto (fun n : ℕ => c * ϖ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hϖ).const_mul c
  have h2 := ((continuous_algebraMap k R).tendsto 0).comp h1
  rw [map_zero] at h2
  exact h2.eventually (p := fun x => x ∈ U) hU

variable [IsTopologicalRing R]

/-- The source's Tate `k`-algebras are Tate rings: a topological algebra `R` over a nontrivially
normed field `k` with a subring `R₀` whose multiples `a • R₀`, `a ≠ 0`, form a basis of
neighbourhoods of `0` is a Huber ring with a topologically nilpotent unit. -/
theorem isTateRing_of_hasBasis_smul {R₀ : Subring R}
    (hR₀ : (𝓝 (0 : R)).HasBasis (fun a : k => a ≠ 0) fun a => a • (R₀ : Set R)) :
    IsTateRing R := by
  have hnhds : (R₀ : Set R) ∈ 𝓝 (0 : R) := by
    simpa using hR₀.mem_of_mem (one_ne_zero : (1 : k) ≠ 0)
  have hopen : IsOpen (R₀ : Set R) := R₀.toAddSubgroup.isOpen_of_mem_nhds hnhds
  obtain ⟨ϖ, hϖ0, hϖ1, hϖmem⟩ : ∃ ϖ : k, ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧ algebraMap k R ϖ ∈ R₀ := by
    obtain ⟨ϖ₀, h0, h1⟩ := NormedField.exists_norm_lt_one k
    obtain ⟨N, hN⟩ := ((eventually_algebraMap_mul_pow_mem h1 1 hnhds).and
      (eventually_ge_atTop 1)).exists
    refine ⟨ϖ₀ ^ N, pow_ne_zero N (norm_pos_iff.mp h0), ?_, by simpa using hN.1⟩
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h1 (Nat.one_le_iff_ne_zero.mp hN.2)
  have hmem : ∀ (n : ℕ) (x : R₀), x ∈ Ideal.span {(⟨algebraMap k R ϖ, hϖmem⟩ : R₀)} ^ n ↔
      (x : R) ∈ ϖ ^ n • (R₀ : Set R) := by
    intro n x
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton', Set.mem_smul_set]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y, y.2, ?_⟩
      rw [Subring.coe_mul, Subring.coe_pow, Algebra.smul_def, map_pow, mul_comm]
    · rintro ⟨r, hr, hrx⟩
      refine ⟨⟨r, hr⟩, Subtype.ext ?_⟩
      show r * algebraMap k R ϖ ^ n = (x : R)
      rw [← hrx, Algebra.smul_def, map_pow, mul_comm]
  have hhuber : IsHuberRing R := by
    refine ⟨R₀, hopen, Ideal.span {(⟨algebraMap k R ϖ, hϖmem⟩ : R₀)},
      Submodule.fg_span_singleton _, isAdic_iff.mpr ⟨fun n => ?_, fun s hs => ?_⟩⟩
    · have hset : ((Ideal.span {(⟨algebraMap k R ϖ, hϖmem⟩ : R₀)} ^ n : Ideal R₀) : Set R₀) =
          Subtype.val ⁻¹' (ϖ ^ n • (R₀ : Set R)) := by
        ext x
        exact hmem n x
      rw [hset]
      exact (hopen.smul₀ (pow_ne_zero n hϖ0)).preimage continuous_subtype_val
    · obtain ⟨u, hu, hus⟩ := (mem_nhds_induced Subtype.val _ s).mp hs
      obtain ⟨a, ha, hau⟩ := hR₀.mem_iff.mp hu
      obtain ⟨n, hn⟩ := (eventually_algebraMap_mul_pow_mem hϖ1 a⁻¹ hnhds).exists
      refine ⟨n, fun x hx => hus (hau ?_)⟩
      obtain ⟨r, hr, hrx⟩ := (hmem n x).mp hx
      refine Set.mem_smul_set.mpr ⟨algebraMap k R (a⁻¹ * ϖ ^ n) * r, R₀.mul_mem hn hr, ?_⟩
      rw [← hrx, ← Algebra.smul_def, smul_smul, mul_inv_cancel_left₀ ha]
  refine ⟨algebraMap k R ϖ, (isUnit_iff_ne_zero.mpr hϖ0).map (algebraMap k R), ?_⟩
  have h2 := ((continuous_algebraMap k R).tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hϖ1)
  rw [map_zero] at h2
  exact h2.congr fun n => map_pow _ _ _

/-- Conversely, a Tate ring that is a topological algebra over a nontrivially normed field `k`
is a Tate `k`-algebra in the source's sense: the multiples `a • R₀`, `a ≠ 0`, of any ring of
definition `R₀` form a basis of neighbourhoods of `0`, and they are open. -/
theorem hasBasis_smul_of_isRingOfDefinition {R₀ : Subring R} (hR₀ : R₀.IsRingOfDefinition) :
    (𝓝 (0 : R)).HasBasis (fun a : k => a ≠ 0) (fun a => a • (R₀ : Set R)) ∧
      ∀ a : k, a ≠ 0 → IsOpen (a • (R₀ : Set R)) := by
  obtain ⟨hopen, hbdd⟩ := isOpen_isBounded_of_isRingOfDefinition hR₀
  refine ⟨⟨fun t => ⟨fun ht => ?_, ?_⟩⟩, fun a ha => hopen.smul₀ ha⟩
  · obtain ⟨V, hV, hVt⟩ := hbdd t ht
    have hV' : algebraMap k R ⁻¹' V ∈ 𝓝 (0 : k) :=
      (continuous_algebraMap k R).continuousAt.preimage_mem_nhds (by simpa using hV)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV'
    obtain ⟨a, ha0, haε⟩ := NormedField.exists_norm_lt k hε
    refine ⟨a, norm_pos_iff.mp ha0, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    show a • r ∈ t
    rw [Algebra.smul_def]
    exact hVt _ (hball (by simpa using haε)) r hr
  · rintro ⟨a, ha, hat⟩
    exact mem_of_superset ((hopen.smul₀ ha).mem_nhds ⟨0, R₀.zero_mem, smul_zero a⟩) hat

/-- The notion of the source given back: among topological algebras `R` over a nontrivially
normed field `k` (in particular over a complete nonarchimedean field), the Tate rings are exactly
the algebras with a subring `R₀` whose multiples `a • R₀`, `a ∈ kˣ`, form a basis of
neighbourhoods of `0`. -/
theorem isTateRing_iff_exists_hasBasis_smul :
    IsTateRing R ↔ ∃ R₀ : Subring R,
      (𝓝 (0 : R)).HasBasis (fun a : k => a ≠ 0) fun a => a • (R₀ : Set R) := by
  constructor
  · intro h
    obtain ⟨R₀, hR₀⟩ := h.exists_isRingOfDefinition
    exact ⟨R₀, (hasBasis_smul_of_isRingOfDefinition hR₀).1⟩
  · rintro ⟨R₀, hR₀⟩
    exact isTateRing_of_hasBasis_smul hR₀

/-- Example in the source's form: `ℚ_[p]` is a Tate `ℚ_[p]`-algebra with ring of definition
`ℤ_[p]`: the multiples `a • ℤ_[p]`, `a ≠ 0`, are open and form a basis of neighbourhoods of
`0`. -/
theorem hasBasis_smul_padicInt_subring (p : ℕ) [Fact p.Prime] :
    (𝓝 (0 : ℚ_[p])).HasBasis (fun a : ℚ_[p] => a ≠ 0)
        (fun a => a • (PadicInt.subring p : Set ℚ_[p])) ∧
      ∀ a : ℚ_[p], a ≠ 0 → IsOpen (a • (PadicInt.subring p : Set ℚ_[p])) :=
  hasBasis_smul_of_isRingOfDefinition (isRingOfDefinition_padicInt_subring p)

/-- The basis condition has content: the multiples of the whole field `ℚ_[p]` are not a basis of
neighbourhoods of `0`, so `⊤` is no ring of definition in the source's sense. -/
theorem not_hasBasis_smul_top_padic (p : ℕ) [Fact p.Prime] :
    ¬ (𝓝 (0 : ℚ_[p])).HasBasis (fun a : ℚ_[p] => a ≠ 0)
      (fun a => a • ((⊤ : Subring ℚ_[p]) : Set ℚ_[p])) := by
  intro h
  obtain ⟨a, ha, hsub⟩ := h.mem_iff.mp (Metric.closedBall_mem_nhds (0 : ℚ_[p]) one_pos)
  have hmem : (p : ℚ_[p])⁻¹ ∈ a • ((⊤ : Subring ℚ_[p]) : Set ℚ_[p]) :=
    Set.mem_smul_set.mpr ⟨a⁻¹ * (p : ℚ_[p])⁻¹, trivial, by
      rw [smul_eq_mul, mul_inv_cancel_left₀ ha]⟩
  have hle : ‖(p : ℚ_[p])⁻¹‖ ≤ 1 := by simpa using hsub hmem
  rw [norm_inv, Padic.norm_p, inv_inv] at hle
  exact absurd hle (not_le.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt))

/-- A non-example in the source's form: the real numbers, a topological algebra over the
(archimedean) normed field `ℝ`, have no subring whose multiples form a basis of neighbourhoods
of `0`. -/
theorem not_exists_hasBasis_smul_real :
    ¬ ∃ R₀ : Subring ℝ, (𝓝 (0 : ℝ)).HasBasis (fun a : ℝ => a ≠ 0) fun a => a • (R₀ : Set ℝ) :=
  fun h => not_isHuberRing_real ((isTateRing_iff_exists_hasBasis_smul (k := ℝ)).mpr h).toIsHuberRing

end TateAlgebra

section NonCommutative

/-- In the ring of two by two matrices topologised by the second column the matrix unit `corner`
is not a bounded subset, although multiplying on the left by it keeps the smallest neighbourhood
of `0`: the factor from the neighbourhood stands on the left. -/
theorem not_isBounded_corner :
    ¬ @TopologicalRing.IsBounded (Matrix (Fin 2) (Fin 2) ℚ) _ SecondColumn.topology
      {SecondColumn.corner} := by
  intro h
  obtain ⟨V, hV, hVS⟩ := h _ (SecondColumn.mem_nhds_zero_iff.2 subset_rfl)
  exact SecondColumn.column_first_mul_corner
    (hVS _ (SecondColumn.mem_nhds_zero_iff.1 hV SecondColumn.column_first) _ rfl)

/-- In the same ring the identity matrix is a bounded subset. -/
theorem isBounded_one_secondColumn :
    @TopologicalRing.IsBounded (Matrix (Fin 2) (Fin 2) ℚ) _ SecondColumn.topology {1} := by
  intro U hU
  exact ⟨U, hU, fun v hv s hs => by rwa [Set.mem_singleton_iff.1 hs, mul_one]⟩

end NonCommutative

end HuberRingSanity

end
