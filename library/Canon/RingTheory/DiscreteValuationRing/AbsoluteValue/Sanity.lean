import Canon.RingTheory.DiscreteValuationRing.AbsoluteValue
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.DedekindDomain.Dvr

noncomputable section

open NumberField

/-- The trivial `ℤ`-valued valuation on `ℚ`: `v(x) = 0` for `x ≠ 0` and `v(0) = ∞`. -/
def trivialIntValuationRat : AddValuation ℚ (WithTop ℤ) :=
  AddValuation.of (fun x => if x = 0 then ⊤ else 0) (by simp) (by simp)
    (fun x y => by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      rcases eq_or_ne (x + y) 0 with h | h <;> simp [hx, hy, h])
    (fun x y => by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      simp [hx, hy])

/-- Twice the `p`-adic valuation, `2 v_p : ℚ → ℤ ∪ {∞}` (value group `2ℤ`). -/
def doublePadicAddValuation (p : ℕ) [Fact p.Prime] : AddValuation ℚ (WithTop ℤ) :=
  (Rat.padicAddValuation p).map (2 • AddMonoidHom.id ℤ).withTopMap rfl
    (WithTop.monotone_map_iff.2 fun a b h => by
      simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, nsmul_eq_mul, Nat.cast_ofNat]
      omega)

/-- The norm of `ℚ̄_p` (Mathlib's spectral norm on `PadicAlgCl p`) as an absolute value. -/
def padicAlgClAbv (p : ℕ) [Fact p.Prime] : AbsoluteValue (PadicAlgCl p) ℝ :=
  IsAbsoluteValue.toAbsoluteValue (norm : PadicAlgCl p → ℝ)

/-- The place of `K` of the nonzero prime `v` of `𝓞 K`. -/
def finitePlaceOf {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Place K :=
  ⟨(FinitePlace.mk v).1, Or.inr ⟨v, rfl⟩⟩

theorem finitePlaceOf_lt_one_iff {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) :
    (finitePlaceOf v).1 x < 1 ↔ v.valuation K x < 1 := by
  change ‖FinitePlace.embedding v x‖ < 1 ↔ _
  rw [FinitePlace.norm_embedding', NNReal.coe_lt_one, ← map_one (WithZeroMulInt.toNNReal
    (HeightOneSpectrum.absNorm_ne_zero v)), (WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal v)).lt_iff_lt]

theorem trivial_isNonarchimedean {K : Type*} [Field K] [DecidableEq K] :
    IsNonarchimedean (AbsoluteValue.trivial : AbsoluteValue K ℝ) := fun x y => by
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · rw [hxy, map_zero]
    exact le_max_of_le_left (AbsoluteValue.nonneg _ _)
  rw [AbsoluteValue.trivial_apply hxy]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_add] at hxy
    exact le_max_of_le_right (AbsoluteValue.trivial_apply hxy).ge
  · exact le_max_of_le_left (AbsoluteValue.trivial_apply hx).ge

theorem toAbsoluteValue_apply_of_eq {K : Type*} [Field K] (w : AddValuation K (WithTop ℝ))
    (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) {x : K} {r : ℝ} (h : w x = r) :
    w.toAbsoluteValue c hc₀ hc₁ x = c ^ r := by
  simp [AddValuation.toAbsoluteValue, h]

/-- `x ∈ ℚ` as an element of `ℚ_p = (|·|_p).Completion`. -/
def toPadicCompletion (p : ℕ) [Fact p.Prime] (x : ℚ) : (Rat.AbsoluteValue.padic p).Completion :=
  ((WithAbs.toAbs (Rat.AbsoluteValue.padic p) x : WithAbs (Rat.AbsoluteValue.padic p)) :
    (Rat.AbsoluteValue.padic p).Completion)

theorem padicAddValuation_apply (p : ℕ) [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) :
    Rat.padicAddValuation p x = ((padicValRat p x : ℤ) : WithTop ℤ) := by
  simp [Rat.padicAddValuation, AddValuation.of_apply, hx]

theorem padic_isNonarchimedean (p : ℕ) [Fact p.Prime] :
    IsNonarchimedean (Rat.AbsoluteValue.padic p) := fun x y => by
  simp only [Rat.AbsoluteValue.padic_eq_padicNorm]
  exact_mod_cast padicNorm.nonarchimedean

theorem padic_unit_eq (p : ℕ) [Fact p.Prime] (x : ℚˣ) :
    Rat.AbsoluteValue.padic p (x : ℚ) = (p : ℝ) ^ (-padicValRat p x) := by
  rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.eq_zpow_of_nonzero x.ne_zero]
  push_cast
  rfl

theorem discreteTopology_of_forall_isolated {S : Set ℝ}
    (h : ∀ s ∈ S, ∃ ε > 0, ∀ t ∈ S, |t - s| < ε → t = s) : DiscreteTopology S := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨s, hs⟩
  rw [Metric.isOpen_iff]
  intro u hu
  rw [Set.mem_singleton_iff] at hu
  subst hu
  obtain ⟨ε, hε, hiso⟩ := h s hs
  refine ⟨ε, hε, fun t ht => ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht
  exact Set.mem_singleton_iff.2 (Subtype.ext (hiso t t.2 ht))

theorem exists_isolated_of_discreteTopology {S : Set ℝ} (hS : DiscreteTopology S) {s : ℝ}
    (hs : s ∈ S) : ∃ ε > 0, ∀ t ∈ S, |t - s| < ε → t = s := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_discrete ({⟨s, hs⟩} : Set S)) ⟨s, hs⟩ rfl
  refine ⟨ε, hε, fun t ht hts => ?_⟩
  have hmem : (⟨t, ht⟩ : S) ∈ Metric.ball (⟨s, hs⟩ : S) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact hts
  exact congrArg Subtype.val (Set.mem_singleton_iff.1 (hball hmem))

theorem zpow_eq_of_abs_sub_lt {q : ℝ} (hq : 2 ≤ q) {m n : ℤ} (h : |q ^ m - q ^ n| < q ^ n / 2) :
    m = n := by
  have hq0 : 0 < q := by linarith
  have hqn : 0 < q ^ n := zpow_pos hq0 n
  obtain ⟨h1, h2⟩ := abs_sub_lt_iff.1 h
  rcases lt_trichotomy m n with hlt | heq | hgt
  · have hm : q ^ m ≤ q ^ (n - 1) := zpow_le_zpow_right₀ (by linarith) (by omega)
    have he : q ^ (n - 1) * q = q ^ n := by rw [← zpow_add_one₀ hq0.ne', sub_add_cancel]
    have hpos : 0 ≤ q ^ (n - 1) := (zpow_pos hq0 _).le
    nlinarith
  · exact heq
  · have hm : q ^ (n + 1) ≤ q ^ m := zpow_le_zpow_right₀ (by linarith) (by omega)
    have he : q ^ (n + 1) = q ^ n * q := zpow_add_one₀ hq0.ne' n
    nlinarith

/-- The `p`-adic valuation `v_p` of `ℚ` is a discrete valuation (`v_p(p) = 1 ≠ 0`).
Catalogue: nt-def-discrete-valuation. -/
theorem isDiscrete_padicAddValuation (p : ℕ) [Fact p.Prime] :
    (Rat.padicAddValuation p).IsDiscreteIntValuation := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨p, hp0, ?_⟩
  rw [padicAddValuation_apply p hp0, padicValRat.self (Fact.out : p.Prime).one_lt]
  simp

/-- Test (non-instance): the trivial valuation on `ℚ` (zero on `ℚ^×`) is not discrete.
Catalogue: nt-def-discrete-valuation. -/
theorem not_isDiscrete_trivialIntValuationRat :
    ¬ trivialIntValuationRat.IsDiscreteIntValuation := by
  rintro ⟨x, hx, h⟩
  exact h (by simp [trivialIntValuationRat, AddValuation.of_apply, hx])

/-- Agreement with Mathlib: `IsDiscreteIntValuation` is Mathlib's `Valuation.IsNontrivial` for the
multiplicative valuation underlying `v` (`AddValuation`'s definition).
Catalogue: nt-def-discrete-valuation. -/
theorem isDiscreteIntValuation_iff_isNontrivial {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) :
    v.IsDiscreteIntValuation ↔
      Valuation.IsNontrivial (R := K) (Γ₀ := Multiplicative (WithTop ℤ)ᵒᵈ) v := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨x, (v.ne_top_iff.2 hx : _), h⟩⟩
  · rintro ⟨⟨x, h0, h1⟩⟩
    exact ⟨x, fun hx => h0 (by subst hx; exact v.map_zero), h1⟩

/-- `v_p` on `ℚ` is normalised: every `n ∈ ℤ` is `v_p(p^n)`, and `∞ = v_p(0)`.
Catalogue: nt-def-normalized-discrete-valuation. -/
theorem isNormalized_padicAddValuation (p : ℕ) [Fact p.Prime] :
    (Rat.padicAddValuation p).IsNormalized := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  intro z
  induction z using WithTop.recTopCoe with
  | top => exact ⟨0, (Rat.padicAddValuation p).map_zero⟩
  | coe n =>
    refine ⟨(p : ℚ) ^ n, ?_⟩
    rw [padicAddValuation_apply p (zpow_ne_zero n hp0), padicValRat.zpow,
      padicValRat.self (Fact.out : p.Prime).one_lt, mul_one]

/-- Non-instance: `2 v_p` on `ℚ` is a discrete valuation but is not normalised (`1` is not a value).
Catalogue: nt-def-normalized-discrete-valuation. -/
theorem not_isNormalized_doublePadicAddValuation (p : ℕ) [Fact p.Prime] :
    (doublePadicAddValuation p).IsDiscreteIntValuation ∧
      ¬ (doublePadicAddValuation p).IsNormalized := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hval : ∀ x : ℚ, x ≠ 0 →
      doublePadicAddValuation p x = ((2 • padicValRat p x : ℤ) : WithTop ℤ) := fun x hx =>
    (AddValuation.map_apply _ _ _ _ _).trans (by rw [padicAddValuation_apply p hx]; rfl)
  refine ⟨⟨p, hp0, ?_⟩, fun h => ?_⟩
  · rw [hval p hp0, padicValRat.self (Fact.out : p.Prime).one_lt]
    simp
  · obtain ⟨x, hx⟩ := h ((1 : ℤ) : WithTop ℤ)
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [AddValuation.map_zero] at hx
      exact WithTop.top_ne_coe hx
    · rw [hval x hx0, WithTop.coe_inj] at hx
      simp only [nsmul_eq_mul, Nat.cast_ofNat] at hx
      omega

/-- Characterisation: if `ord(x) = n` then `|x| = e^{-n}`; in particular `|π| = 1/e` at a
uniformiser.
Catalogue: nt-con-nonarchimedean-absolute-value-associated-to-a-discrete-valua. -/
theorem absoluteValue_apply_of_eq {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (e : ℝ)
    (he : 1 < e) {x : K} {n : ℤ} (h : v x = n) : v.absoluteValue e he x = e ^ (-n) := by
  have he0 : 0 < e := zero_lt_one.trans he
  have key : v.absoluteValue e he x = e⁻¹ ^ (n : ℝ) :=
    toAbsoluteValue_apply_of_eq _ _ _ _ ((AddValuation.map_apply _ _ _ _ _).trans (by rw [h]; rfl))
  rw [key, Real.inv_rpow he0.le, Real.rpow_intCast, zpow_neg]

/-- Degenerate case: a valuation vanishing on `K^×` (the trivial valuation) gives the trivial
absolute value, for every base `e > 1`.
Catalogue: nt-con-nonarchimedean-absolute-value-associated-to-a-discrete-valua. -/
theorem absoluteValue_eq_trivial_of_forall_eq_zero {K : Type*} [Field K] [DecidableEq K]
    (v : AddValuation K (WithTop ℤ)) (h : ∀ x : K, x ≠ 0 → v x = 0) (e : ℝ) (he : 1 < e) :
    v.absoluteValue e he = AbsoluteValue.trivial := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [AbsoluteValue.trivial_apply hx, absoluteValue_apply_of_eq v e he (n := 0) (h x hx)]
  simp

/-- Agreement: for `ord = v_p` on `ℚ` and `e = p` the construction is Mathlib's `p`-adic
absolute value `|x|_p = p^{-v_p(x)}`.
Catalogue: nt-con-nonarchimedean-absolute-value-associated-to-a-discrete-valua. -/
theorem absoluteValue_padicAddValuation (p : ℕ) [Fact p.Prime] (x : ℚ) :
    (Rat.padicAddValuation p).absoluteValue p (by exact_mod_cast (Fact.out : p.Prime).one_lt) x =
      Rat.AbsoluteValue.padic p x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [absoluteValue_apply_of_eq _ _ _ (padicAddValuation_apply p hx)]
  exact (padic_unit_eq p (Units.mk0 x hx)).symm

/-- The `p`-adic absolute value on `ℚ` is discrete (`|ℚ^×|_p = p^ℤ`).
Catalogue: nt-def-discrete-absolute-value. -/
theorem isDiscreteValueSet_padic (p : ℕ) [Fact p.Prime] :
    (Rat.AbsoluteValue.padic p).IsDiscreteValueSet := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  apply discreteTopology_of_forall_isolated
  rintro _ ⟨x, rfl⟩
  refine ⟨(p : ℝ) ^ (-padicValRat p x) / 2, ?_, ?_⟩
  · exact half_pos (zpow_pos (by linarith) _)
  rintro _ ⟨y, rfl⟩ hy
  simp only [padic_unit_eq] at hy ⊢
  rw [zpow_eq_of_abs_sub_lt hp2 hy]

/-- Non-instance: the usual absolute value on `ℚ` is not discrete (`1 + 1/(n+1) → 1`).
Catalogue: nt-def-discrete-absolute-value. -/
theorem not_isDiscrete_real : ¬ Rat.AbsoluteValue.real.IsDiscreteValueSet := by
  intro h
  obtain ⟨ε, hε, hiso⟩ := exists_isolated_of_discreteTopology h (s := 1) ⟨1, by simp⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hq : (1 + 1 / ((n : ℚ) + 1)) ≠ 0 := by positivity
  have ha : Rat.AbsoluteValue.real (1 + 1 / ((n : ℚ) + 1)) = 1 + 1 / ((n : ℝ) + 1) := by
    rw [Rat.AbsoluteValue.real_eq_abs, abs_of_pos (by positivity)]
    push_cast
    ring
  have key : Rat.AbsoluteValue.real (1 + 1 / ((n : ℚ) + 1)) = 1 :=
    hiso _ ⟨Units.mk0 _ hq, rfl⟩ (by
      rw [ha, add_sub_cancel_left, abs_of_pos (by positivity)]
      exact hn)
  rw [ha] at key
  have h0 : (1 : ℝ) / ((n : ℝ) + 1) = 0 := by linarith
  exact absurd h0 (by positivity)

/-- Degenerate case: the trivial absolute value on `ℚ` (`|ℚ^×| = {1}`) is discrete.
Catalogue: nt-def-discrete-absolute-value. -/
theorem isDiscrete_trivial : (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ).IsDiscreteValueSet := by
  have : Subsingleton (Set.range fun x : ℚˣ => (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ) x) := by
    constructor
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    exact Subtype.ext (by
      simp only [AbsoluteValue.trivial_apply x.ne_zero, AbsoluteValue.trivial_apply y.ne_zero])
  exact Subsingleton.discreteTopology

/-- Non-instance: the norm of `ℚ̄_p` is not discrete (`|p^{-1/n}| = p^{1/n} → 1`).
Catalogue: nt-def-discrete-absolute-value. -/
theorem not_isDiscrete_padicAlgCl (p : ℕ) [Fact p.Prime] :
    ¬ (padicAlgClAbv p).IsDiscreteValueSet := by
  intro h
  obtain ⟨ε, hε, hiso⟩ := exists_isolated_of_discreteTopology h (s := 1)
    ⟨1, by simp [padicAlgClAbv]⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := exists_nat_gt (((p : ℝ) - 1) / ε)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((p : PadicAlgCl p)⁻¹) (Nat.succ_pos n)
  have hnorm_p : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
    simp
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero n)] at hy
    exact (inv_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) hy.symm
  have hzpow : ‖y‖ ^ (n + 1) = p := by rw [← norm_pow, hy, norm_inv, hnorm_p, inv_inv]
  have hz1 : 1 < ‖y‖ := by
    by_contra hle
    have : ‖y‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (not_lt.1 hle)
    linarith
  have hbern := one_add_mul_le_pow (a := ‖y‖ - 1) (by linarith) (n + 1)
  have hz : (1 : ℝ) + (‖y‖ - 1) = ‖y‖ := by ring
  rw [hz, hzpow] at hbern
  push_cast at hbern
  have hlt : ‖y‖ - 1 < ε := by
    have hn' : ((p : ℝ) - 1) / ε < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hε] at hn'
    by_contra hge
    have : ε * ((n : ℝ) + 1) ≤ (‖y‖ - 1) * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (not_lt.1 hge) (by positivity)
    linarith
  have key := hiso ‖y‖ ⟨Units.mk0 y hy0, rfl⟩ (by rw [abs_of_pos (by linarith)]; exact hlt)
  linarith

/-- The `p`-adic absolute value on `ℚ` is discrete nonarchimedean.
Catalogue: nt-not-convention-discrete-absolute-value-means-discrete-nonarchime. -/
theorem isDiscreteNonarchimedean_padic (p : ℕ) [Fact p.Prime] :
    (Rat.AbsoluteValue.padic p).IsDiscreteNonarchimedean :=
  ⟨isDiscreteValueSet_padic p, padic_isNonarchimedean p⟩

/-- Non-instance: the norm of `ℚ̄_p` is nonarchimedean but not a discrete (nonarchimedean)
absolute value.
Catalogue: nt-not-convention-discrete-absolute-value-means-discrete-nonarchime. -/
theorem not_isDiscreteNonarchimedean_padicAlgCl (p : ℕ) [Fact p.Prime] :
    IsNonarchimedean (padicAlgClAbv p) ∧ ¬ (padicAlgClAbv p).IsDiscreteNonarchimedean :=
  ⟨PadicAlgCl.isNonarchimedean p, fun h => not_isDiscrete_padicAlgCl p h.1⟩

/-- Degenerate case: the trivial absolute value on `ℚ` (`|ℚ^×| = {1}`) is discrete nonarchimedean.
Catalogue: nt-not-convention-discrete-absolute-value-means-discrete-nonarchime. -/
theorem isDiscreteNonarchimedean_trivial :
    (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ).IsDiscreteNonarchimedean :=
  ⟨isDiscrete_trivial, trivial_isNonarchimedean⟩

/-- Characterisation: an element of `K` lies in `Â` exactly when `|x| ≤ 1`.
Catalogue: nt-def-ring-of-integers-and-maximal-ideal-of-the-completion-of-a-di. -/
theorem coe_mem_completionIntegers_iff {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) (x : K) :
    (x : v.Completion) ∈ v.completionIntegers hv ↔ v x ≤ 1 := by
  show ‖(x : v.Completion)‖ ≤ 1 ↔ _
  rw [UniformSpace.Completion.norm_coe, WithAbs.norm_toAbs_eq]

/-- `Â` is closed in `K̂` (it is the closure of `A`, not `A` itself).
Catalogue: nt-def-ring-of-integers-and-maximal-ideal-of-the-completion-of-a-di. -/
theorem isClosed_completionIntegers {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) : IsClosed (v.completionIntegers hv : Set v.Completion) :=
  isClosed_le continuous_norm continuous_const

/-- Characterisation: an element `x ∈ K` with `|x| ≤ 1` lies in `m̂` exactly when `|x| < 1`.
Catalogue: nt-def-ring-of-integers-and-maximal-ideal-of-the-completion-of-a-di. -/
theorem mem_completionMaximalIdeal_iff {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) (x : K) (hx : v x ≤ 1) :
    (⟨x, (coe_mem_completionIntegers_iff v hv x).2 hx⟩ : v.completionIntegers hv) ∈
      v.completionMaximalIdeal hv ↔ v x < 1 := by
  show ‖(x : v.Completion)‖ < 1 ↔ _
  rw [UniformSpace.Completion.norm_coe, WithAbs.norm_toAbs_eq]

/-- On `ℚ_p`: `1/p ∉ Â`, `p ∈ m̂`, and `1 ∉ m̂` (so `m̂` is proper).
Catalogue: nt-def-ring-of-integers-and-maximal-ideal-of-the-completion-of-a-di. -/
theorem padic_completion_test (p : ℕ) [Fact p.Prime] :
    toPadicCompletion p (p : ℚ)⁻¹ ∉
        (Rat.AbsoluteValue.padic p).completionIntegers (padic_isNonarchimedean p) ∧
      (⟨toPadicCompletion p p,
        (coe_mem_completionIntegers_iff _ _ _).2 (Rat.AbsoluteValue.padic_le_one p p)⟩ :
        (Rat.AbsoluteValue.padic p).completionIntegers (padic_isNonarchimedean p)) ∈
        (Rat.AbsoluteValue.padic p).completionMaximalIdeal (padic_isNonarchimedean p) ∧
      (1 : (Rat.AbsoluteValue.padic p).completionIntegers (padic_isNonarchimedean p)) ∉
        (Rat.AbsoluteValue.padic p).completionMaximalIdeal (padic_isNonarchimedean p) := by
  have hpp : Rat.AbsoluteValue.padic p (p : ℚ) = (p : ℝ)⁻¹ := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime]
    push_cast
    rfl
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    have hle := (coe_mem_completionIntegers_iff _ (padic_isNonarchimedean p) ((p : ℚ)⁻¹)).1 hmem
    rw [map_inv₀, hpp, inv_inv] at hle
    exact not_le.2 hp1 hle
  · refine (mem_completionMaximalIdeal_iff _ (padic_isNonarchimedean p) (p : ℚ)
      (Rat.AbsoluteValue.padic_le_one p p)).2 ?_
    rw [hpp]
    exact inv_lt_one_of_one_lt₀ hp1
  · show ¬ ‖((1 : (Rat.AbsoluteValue.padic p).completionIntegers (padic_isNonarchimedean p)) :
      (Rat.AbsoluteValue.padic p).Completion)‖ < 1
    rw [OneMemClass.coe_one, norm_one]
    exact lt_irrefl 1

/-- Degenerate case: for the trivial absolute value on `ℚ`, `Â` is all of `K̂` and `m̂ = 0`.
Catalogue: nt-def-ring-of-integers-and-maximal-ideal-of-the-completion-of-a-di. -/
theorem completionIntegers_eq_top_and_completionMaximalIdeal_eq_bot_trivial :
    (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ).completionIntegers trivial_isNonarchimedean = ⊤ ∧
      (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ).completionMaximalIdeal
        trivial_isNonarchimedean = ⊥ := by
  set v : AbsoluteValue ℚ ℝ := AbsoluteValue.trivial
  have hval : ∀ y : v.Completion, ‖y‖ = 0 ∨ ‖y‖ = 1 := fun y => by
    refine UniformSpace.Completion.induction_on y
      ((isClosed_eq continuous_norm continuous_const).union
        (isClosed_eq continuous_norm continuous_const)) fun a => ?_
    rw [UniformSpace.Completion.norm_coe, WithAbs.norm_eq_apply_ofAbs]
    rcases eq_or_ne a.ofAbs 0 with ha | ha
    · exact Or.inl (by rw [ha, map_zero])
    · exact Or.inr (AbsoluteValue.trivial_apply ha)
  refine ⟨eq_top_iff.2 fun y _ => ?_, eq_bot_iff.2 fun y hy => ?_⟩
  · show ‖y‖ ≤ 1
    rcases hval y with h | h <;> rw [h]
    exact zero_le_one
  · have hy : ‖(y : v.Completion)‖ < 1 := hy
    rw [Ideal.mem_bot]
    refine Subtype.ext (norm_eq_zero.1 ?_)
    rcases hval y with h | h
    · exact h
    · exact absurd hy (by rw [h]; exact lt_irrefl 1)

/-- Degenerate case `L = K`: every prime `v` of `K` lies over itself.
Catalogue: nt-not-notation-for-primes-of-a-number-field-finite-infinite-p-v-v. -/
theorem Place.liesOver_self {K : Type*} [Field K] [NumberField K] (v : Place K) :
    Place.LiesOver (L := K) v v :=
  fun _ _ => Iff.rfl

/-- Non-instance: for `L = K`, the finite prime of `𝔭₁` does not lie over that of `𝔭₂ ≠ 𝔭₁`.
Catalogue: nt-not-notation-for-primes-of-a-number-field-finite-infinite-p-v-v. -/
theorem Place.not_liesOver_finitePlaceOf {K : Type*} [Field K] [NumberField K]
    {v₁ v₂ : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (h : v₁ ≠ v₂) :
    ¬ Place.LiesOver (L := K) (finitePlaceOf v₁) (finitePlaceOf v₂) := by
  obtain ⟨x, hx1, hx2⟩ : ∃ x : 𝓞 K, x ∈ v₁.asIdeal ∧ x ∉ v₂.asIdeal := by
    by_contra! H
    exact h <| IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr <|
      Ideal.IsMaximal.eq_of_le v₁.isMaximal Ideal.IsPrime.ne_top' H
  rw [← FinitePlace.norm_lt_one_iff_mem K] at hx1
  rw [← FinitePlace.norm_eq_one_iff_notMem K] at hx2
  intro hlo
  have key := hlo 1 (algebraMap (𝓞 K) K x)
  change (FinitePlace.mk v₁).1 1 ≤ (FinitePlace.mk v₁).1 (algebraMap (𝓞 K) K x) ↔
    (FinitePlace.mk v₂).1 1 ≤ (FinitePlace.mk v₂).1 (algebraMap (𝓞 K) K x) at key
  rw [map_one, map_one] at key
  have h1 : 1 ≤ ‖FinitePlace.embedding v₁ (algebraMap (𝓞 K) K x)‖ := key.2 hx2.ge
  linarith

/-- Characterisation at finite primes: `𝔓 ∣ 𝔭` exactly when `𝔓 ∩ 𝒪_K = 𝔭`. False if equivalence
is replaced by equality (at `(1 + i)` over `2` in `ℚ(i)/ℚ` the restriction of `|·|_𝔓` is `|·|_2²`).
Catalogue: nt-not-notation-for-primes-of-a-number-field-finite-infinite-p-v-v. -/
theorem Place.finitePlaceOf_liesOver_iff {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (P : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Place.LiesOver (finitePlaceOf P) (finitePlaceOf p) ↔
      P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = p.asIdeal := by
  unfold Place.LiesOver
  rw [AbsoluteValue.isEquiv_iff_lt_one_iff]
  change (∀ x : K, (finitePlaceOf P).1 (algebraMap K L x) < 1 ↔ (finitePlaceOf p).1 x < 1) ↔ _
  have hiff : (∀ x : K, (finitePlaceOf P).1 (algebraMap K L x) < 1 ↔ (finitePlaceOf p).1 x < 1) ↔
      ∀ x : K, P.valuation L (algebraMap K L x) < 1 ↔ p.valuation K x < 1 :=
    forall_congr' fun x =>
      iff_congr (finitePlaceOf_lt_one_iff P _) (finitePlaceOf_lt_one_iff p x)
  refine hiff.trans ⟨fun h => ?_, fun h => ?_⟩
  · ext x
    rw [Ideal.mem_comap, ← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := L),
      ← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
    exact h x
  · have : P.asIdeal.LiesOver p.asIdeal := ⟨h.symm⟩
    have he := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P.asIdeal p.ne_bot
    intro x
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_liesOver L p P x]
    refine ⟨fun h1 => ?_, fun h1 => pow_lt_one₀ zero_le h1 he⟩
    by_contra h2
    exact (one_le_pow₀ (not_lt.1 h2)).not_gt h1

instance (p : ℕ) [Fact p.Prime] : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).2
    (Nat.prime_iff_prime_int.1 Fact.out)

/-- `ℤ_(p)` is a discrete valuation ring whose maximal ideal is generated by `p`, and
`ℚ` (a field) is not a discrete valuation ring.
Catalogue: nt-def-discrete-valuation-ring. -/
theorem isDiscreteValuationRing_test (p : ℕ) [Fact p.Prime] :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {(p : ℤ)})) ∧
      IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(p : ℤ)})) =
        (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)}))) ∧
      ¬ IsDiscreteValuationRing ℚ := by
  refine ⟨IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
    (P := Ideal.span {(p : ℤ)}) (by simpa using (Fact.out : p.Prime).ne_zero) _,
    (IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {(p : ℤ)})
      (Localization.AtPrime (Ideal.span {(p : ℤ)}))).symm, fun h => ?_⟩
  exact @IsDiscreteValuationRing.not_a_field ℚ _ _ h IsLocalRing.maximalIdeal_eq_bot
