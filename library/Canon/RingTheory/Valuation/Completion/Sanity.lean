import Canon.RingTheory.Valuation.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

open Filter Topology

noncomputable section

namespace RingTheory.Valuation.Completion.Sanity

section CauchySeries

variable (p : ℕ) [hp : Fact p.Prime]

/-- The source's example: a series `Σ a_i p^i` with integer digits `a_i` (for instance
`0 ≤ a_i < p`) is a Cauchy series in `ℚ` for the `p`-adic absolute value.
Catalogue: nt-def-cauchy-series. -/
theorem isCauSeries_padicNorm_digits (a : ℕ → ℤ) :
    IsCauSeries (padicNorm p) fun i => (a i : ℚ) * (p : ℚ) ^ i := by
  intro ε hε
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℚ) ≤ (p : ℚ)⁻¹ := inv_nonneg.2 (by positivity)
  have hpl : (p : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hpl
  refine ⟨N, fun j hj => ?_⟩
  rw [Finset.sum_range_sub_sum_range hj]
  refine lt_of_le_of_lt (padicNorm.sum_le' (fun i hi => ?_) (pow_nonneg hp0 N)) hN
  rw [padicNorm.mul, IsAbsoluteValue.abv_pow (padicNorm p), padicNorm.padicNorm_p_of_prime]
  calc padicNorm p (a i : ℚ) * (p : ℚ)⁻¹ ^ i ≤ 1 * (p : ℚ)⁻¹ ^ i :=
        mul_le_mul_of_nonneg_right (padicNorm.of_int (a i)) (pow_nonneg hp0 i)
    _ ≤ (p : ℚ)⁻¹ ^ N := by
        rw [one_mul]
        exact pow_le_pow_of_le_one hp0 hpl.le (Finset.mem_filter.1 hi).2

/-- The harmonic series `Σ 1/(i+1)` is not a Cauchy series in `ℝ` for `|·|`, although its terms
tend to `0` (and so form a Cauchy sequence): its partial sums are unbounded.
Catalogue: nt-def-cauchy-series. -/
theorem not_isCauSeries_harmonic : ¬ IsCauSeries (abs : ℝ → ℝ) fun i => 1 / ((i : ℝ) + 1) := by
  intro h
  obtain ⟨r, hr⟩ := IsCauSeq.bounded h
  obtain ⟨n, hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop r).exists
  exact (hn.trans (le_abs_self _)).not_gt (hr n)

end CauchySeries

section CompleteValuedField

/-- Examples: `ℝ` (with `|·|`) and `ℚ_p` (with the `p`-adic norm) are complete valued fields, and
`ℚ` is not complete for the real absolute value (otherwise `√2` would be rational).
Catalogue: nt-def-complete-valued-field. -/
theorem isComplete_real_padic_not_rat (p : ℕ) [Fact p.Prime] :
    CauSeq.IsComplete ℝ (abs : ℝ → ℝ) ∧ CauSeq.IsComplete ℚ_[p] (norm : ℚ_[p] → ℝ) ∧
      ¬ CauSeq.IsComplete ℚ (abs : ℚ → ℚ) := by
  refine ⟨inferInstance, inferInstance, fun h => irrational_sqrt_two ?_⟩
  induction √2 using Real.ind_mk with
  | h s =>
    obtain ⟨q, hq⟩ := h.isComplete s
    exact ⟨q, by rw [← Real.mk_const, Real.mk_eq]; exact Setoid.symm hq⟩

/-- Completeness transfers between two absolute values on a ring when each is small wherever the
other is small enough. -/
theorem isComplete_of_forall_lt {β α γ : Type*} [Ring β] [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] [Field γ] [LinearOrder γ] [IsStrictOrderedRing γ] {v : β → α}
    {w : β → γ} [IsAbsoluteValue v] [IsAbsoluteValue w]
    (hvw : ∀ ε > 0, ∃ δ > 0, ∀ x, v x < δ → w x < ε)
    (hwv : ∀ ε > 0, ∃ δ > 0, ∀ x, w x < δ → v x < ε) (h : CauSeq.IsComplete β v) :
    CauSeq.IsComplete β w := by
  refine ⟨fun s => ?_⟩
  have hs : IsCauSeq v s := fun ε hε => by
    obtain ⟨δ, hδ, hd⟩ := hwv ε hε
    obtain ⟨i, hi⟩ := s.2 δ hδ
    exact ⟨i, fun j hj => hd _ (hi j hj)⟩
  obtain ⟨b, hb⟩ := h.isComplete ⟨s, hs⟩
  refine ⟨b, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := hvw ε hε
  obtain ⟨i, hi⟩ := hb δ hδ
  exact ⟨i, fun j hj => hd _ (hi j hj)⟩

/-- A power `v ^ c`, `c > 0`, of a real absolute value `v` is complete if `v` is. -/
theorem isComplete_of_rpow_eq {β : Type*} [Field β] {v w : AbsoluteValue β ℝ} {c : ℝ}
    (hc : 0 < c) (hvw : (v · ^ c) = w) (h : CauSeq.IsComplete β v) : CauSeq.IsComplete β w := by
  have hw (x : β) : w x = v x ^ c := (congrFun hvw x).symm
  refine isComplete_of_forall_lt (fun ε hε => ⟨ε ^ c⁻¹, by positivity, fun x hx => ?_⟩)
    (fun ε hε => ⟨ε ^ c, by positivity, fun x hx => ?_⟩) h
  · rw [hw, ← Real.rpow_inv_rpow hε.le hc.ne']
    exact Real.rpow_lt_rpow (v.nonneg x) hx hc
  · rw [hw] at hx
    exact (Real.rpow_lt_rpow_iff (v.nonneg x) hε.le hc).1 hx

/-- A `ℚ`-valued absolute value on `ℚ` is complete if its cast to `ℝ` is. -/
theorem isComplete_of_cast {v : ℚ → ℚ} [IsAbsoluteValue v] {w : AbsoluteValue ℚ ℝ}
    (hw : ∀ x, w x = v x) (h : CauSeq.IsComplete ℚ w) : CauSeq.IsComplete ℚ v := by
  refine isComplete_of_forall_lt (v := w) (w := v)
    (fun ε hε => ⟨ε, by exact_mod_cast hε, fun x hx => ?_⟩) (fun ε hε => ?_) h
  · rw [hw] at hx
    exact_mod_cast hx
  · obtain ⟨δ, hδ, hδε⟩ := exists_rat_btwn hε
    refine ⟨δ, by exact_mod_cast hδ, fun x hx => ?_⟩
    rw [hw]
    exact lt_trans (by exact_mod_cast hx) hδε

/-- The degenerate case: `ℚ` is complete for the trivial absolute value, its Cauchy sequences
being eventually constant. This is why the source assumes the absolute value nontrivial.
Catalogue: nt-def-complete-valued-field. -/
theorem isComplete_rat_trivial :
    CauSeq.IsComplete ℚ (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨i, hi⟩ := s.2 1 one_pos
  have hconst : ∀ j ≥ i, s j - s i = 0 := by
    intro j hj
    by_contra hne
    have := hi j hj
    rw [AbsoluteValue.trivial_apply hne] at this
    exact lt_irrefl _ this
  refine ⟨s i, fun ε hε => ⟨i, fun j hj => ?_⟩⟩
  simp only [CauSeq.sub_apply, CauSeq.const_apply, hconst j hj, AbsoluteValue.map_zero, hε]

/-- `ℚ` is not complete for the `p`-adic absolute value: otherwise every element of `ℚ_p` would
be rational, and the complete space `ℚ_p` would be a countable union of nowhere dense points,
contradicting Baire's theorem.
Catalogue: nt-def-complete-valued-field. -/
theorem not_isComplete_rat_padicNorm (p : ℕ) [Fact p.Prime] :
    ¬ CauSeq.IsComplete ℚ (padicNorm p) := by
  intro h
  have hU : ⋃ q : ℚ, ({(q : ℚ_[p])} : Set ℚ_[p]) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    induction x using Quotient.inductionOn with
    | h f =>
      obtain ⟨q, hq⟩ := h.isComplete f
      refine Set.mem_iUnion.2 ⟨q, Set.mem_singleton_iff.2 ?_⟩
      change Padic.mk f = Padic.mk (CauSeq.const (padicNorm p) q)
      exact (Padic.mk_eq p).2 hq
  obtain ⟨q, hq⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_singleton) hU
  simp at hq

/-- `ℚ` is not complete for any nontrivial absolute value
(by Ostrowski's theorem such an absolute value is a power of the real or of a `p`-adic one).
Catalogue: nt-def-complete-valued-field. -/
theorem not_isComplete_rat_of_isNontrivial (v : AbsoluteValue ℚ ℝ) (hv : v.IsNontrivial) :
    ¬ CauSeq.IsComplete ℚ v := by
  intro h
  rcases Rat.AbsoluteValue.equiv_real_or_padic v hv with hr | ⟨p, ⟨hp, hpv⟩, -⟩
  · obtain ⟨c, hc, hvc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 hr
    refine (isComplete_real_padic_not_rat 2).2.2
      (isComplete_of_cast (w := Rat.AbsoluteValue.real) (fun x => ?_)
        (isComplete_of_rpow_eq hc hvc h))
    simp
  · obtain ⟨c, hc, hvc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 hpv
    exact not_isComplete_rat_padicNorm p
      (isComplete_of_cast (w := Rat.AbsoluteValue.padic p) (fun _ => rfl)
        (isComplete_of_rpow_eq hc hvc h))

end CompleteValuedField

section SphericallyComplete

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `p`-adic absolute value `|·| = ‖·‖` on `ℚ_p`. -/
def padicAbs : AbsoluteValue ℚ_[p] ℝ := NormedField.toAbsoluteValue ℚ_[p]

theorem padicAbs_apply (x : ℚ_[p]) : padicAbs p x = ‖x‖ := rfl

/-- `ℚ_p` with `|·|` is a nonarchimedean field. -/
theorem padicAbs_definesNonarchimedeanField : (padicAbs p).DefinesNonarchimedeanField where
  isNonarchimedean := Padic.nonarchimedean
  isNontrivial := by
    refine ⟨p, Nat.cast_ne_zero.2 hp.out.ne_zero, ?_⟩
    rw [padicAbs_apply, Padic.norm_p]
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)).ne
  hasBasis_nhds x := by
    refine (Metric.nhds_basis_ball (x := x)).congr (fun _ => Iff.rfl) fun ε _ => ?_
    ext y
    simp [Metric.mem_ball, dist_eq_norm, padicAbs_apply]
  exists_tendsto u hu := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => by simpa [dist_eq_norm, padicAbs_apply] using hN m hm n hn⟩

/-- `ℚ_p` with its `p`-adic absolute value is a spherically complete field: a decreasing sequence
of closed discs of radii `r_n ≥ 0` (whether or not `r_n → 0`) has nonempty intersection, the
discs being compact.
Catalogue: nt-def-spherically-complete-field. -/
theorem padicAbs_definesSphericallyCompleteField :
    (padicAbs p).DefinesSphericallyCompleteField := by
  refine ⟨padicAbs_definesNonarchimedeanField p, fun a r hr hnest => ?_⟩
  have hball (n : ℕ) : {x | padicAbs p (x - a n) ≤ r n} = Metric.closedBall (a n) (r n) := by
    ext x
    simp [Metric.mem_closedBall, dist_eq_norm, padicAbs_apply]
  have key : (⋂ n, {x | padicAbs p (x - a n) ≤ r n}).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ hnest
      (fun n => ⟨a n, by simp [padicAbs_apply, hr n]⟩) ?_ fun n => ?_
    · rw [hball]
      exact isCompact_closedBall _ _
    · rw [hball]
      exact Metric.isClosed_closedBall
  exact key

/-- `ℚ_p` is a spherically complete field.
Catalogue: nt-def-spherically-complete-field. -/
theorem isSphericallyCompleteField_padic : IsSphericallyCompleteField ℚ_[p] :=
  ⟨⟨padicAbs p, padicAbs_definesSphericallyCompleteField p⟩⟩

/-- `ℝ` with `|·|` is not a spherically complete field: `|1 + 1| = 2 > max |1| |1|`, so `|·|` is
archimedean (its nested closed discs do have nonempty intersection).
Catalogue: nt-def-spherically-complete-field. -/
theorem not_abs_definesSphericallyCompleteField :
    ¬ (AbsoluteValue.abs : AbsoluteValue ℝ ℝ).DefinesSphericallyCompleteField := by
  intro h
  have h2 := h.definesNonarchimedeanField.isNonarchimedean 1 1
  norm_num [AbsoluteValue.abs] at h2

open scoped Classical in
/-- The degenerate case: the trivial absolute value on `ℚ_p` satisfies the disc condition (its
closed discs are points or all of `ℚ_p`) but does not make `ℚ_p` a spherically complete field,
the source's nonarchimedean fields being nontrivially valued.
Catalogue: nt-def-spherically-complete-field. -/
theorem trivial_nonempty_iInter_and_not_definesSphericallyCompleteField :
    (∀ (a : ℕ → ℚ_[p]) (r : ℕ → ℝ), (∀ n, 0 ≤ r n) →
      (∀ n, {x | AbsoluteValue.trivial (x - a (n + 1)) ≤ r (n + 1)} ⊆
        {x | AbsoluteValue.trivial (x - a n) ≤ r n}) →
      (⋂ n, {x : ℚ_[p] | AbsoluteValue.trivial (x - a n) ≤ r n}).Nonempty) ∧
    ¬ (AbsoluteValue.trivial : AbsoluteValue ℚ_[p] ℝ).DefinesSphericallyCompleteField := by
  refine ⟨fun a r hr hnest => ?_, fun h => ?_⟩
  · have hle (x : ℚ_[p]) : (AbsoluteValue.trivial : AbsoluteValue ℚ_[p] ℝ) x ≤ 1 := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · simp [hx]
    by_cases hN : ∃ N, r N < 1
    · obtain ⟨N, hN⟩ := hN
      have hanti := antitone_nat_of_succ_le
        (f := fun n => {x : ℚ_[p] | AbsoluteValue.trivial (x - a n) ≤ r n}) hnest
      refine ⟨a N, Set.mem_iInter.2 fun n => ?_⟩
      rcases le_total n N with hnN | hNn
      · exact hanti hnN (by simp [hr N])
      · have han : a n ∈ {x | AbsoluteValue.trivial (x - a N) ≤ r N} :=
          hanti hNn (by simp [hr n])
        have : a n = a N := by
          by_contra hne
          have := lt_of_le_of_lt han hN
          rw [AbsoluteValue.trivial_apply (sub_ne_zero.2 hne)] at this
          exact lt_irrefl _ this
        simp [← this, hr n]
    · push Not at hN
      exact ⟨0, Set.mem_iInter.2 fun n => (hle _).trans (hN n)⟩
  · obtain ⟨x, hx0, hx1⟩ := h.definesNonarchimedeanField.isNontrivial
    exact hx1 (AbsoluteValue.trivial_apply hx0)

end SphericallyComplete

section Inhabitants

/-- The standard model at a concrete prime: `ℚ_2` with its `2`-adic absolute value is a
spherically complete nonarchimedean field (a discretely valued complete field).
Catalogue: nt-def-spherically-complete-field. -/
theorem padicAbs_two_definesSphericallyCompleteField :
    (padicAbs 2).DefinesSphericallyCompleteField :=
  padicAbs_definesSphericallyCompleteField 2

/-- The standard model at a concrete prime: `ℚ_2` is a spherically complete field.
Catalogue: nt-def-spherically-complete-field. -/
theorem isSphericallyCompleteField_padic_two : IsSphericallyCompleteField ℚ_[2] :=
  isSphericallyCompleteField_padic 2

end Inhabitants

section InhabitantsOneLine

/-- The standard model: `ℚ_2` with its
`2`-adic absolute value is a spherically complete nonarchimedean field.
Catalogue: nt-def-spherically-complete-field. -/
theorem sphericallyComplete_padicAbs_two : (padicAbs 2).DefinesSphericallyCompleteField :=
  padicAbs_definesSphericallyCompleteField 2

end InhabitantsOneLine

section MathlibAgreement

/-- Agreement for `ValuationField.Completion`: the completion `K̂` of a valued field `F = (K, v)` is
complete, and the canonical map `K → K̂` is an injective additive and multiplicative map with dense
image; so `K̂` is the source's field of classes of Cauchy sequences, with `K` a dense subfield.
Catalogue: nt-con-completion-of-a-valued-field-2. -/
theorem completeSpace_completion_denseRange_coe {K : Type*} [Field K] (F : ValuationField K) :
    CompleteSpace (ValuationField.Completion F) ∧
      DenseRange (fun x : K => (x : ValuationField.Completion F)) ∧
      Function.Injective (fun x : K => (x : ValuationField.Completion F)) ∧
      ∀ x y : K, ((x + y : K) : ValuationField.Completion F) = x + y ∧
        ((x * y : K) : ValuationField.Completion F) = x * y := by
  refine ⟨inferInstance, ?_, ?_, fun x y => ⟨?_, ?_⟩⟩
  · exact UniformSpace.Completion.denseRange_coe.comp
      (WithVal.equiv F.v.expNeg).symm.surjective.denseRange
      (UniformSpace.Completion.continuous_coe _)
  · intro x y h
    exact (WithVal.equiv F.v.expNeg).symm.injective (UniformSpace.Completion.coe_injective _ h)
  · show (((WithVal.equiv F.v.expNeg).symm (x + y) : WithVal F.v.expNeg) :
        ValuationField.Completion F) = _
    rw [map_add, UniformSpace.Completion.coe_add]
  · show (((WithVal.equiv F.v.expNeg).symm (x * y) : WithVal F.v.expNeg) :
        ValuationField.Completion F) = _
    rw [map_mul, UniformSpace.Completion.coe_mul]

/-- Agreement for `IsCauSeq`: Mathlib's one-index condition `|a_j - a_N| < ε` for `j ≥ N` is the
source's two-index condition `|a_m - a_n| < ε` for all `m, n ≥ N`.
Catalogue: nt-def-cauchy-sequence. -/
theorem isCauSeq_iff_forall_sub_lt {α β : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] [Ring β] (abv : β → α) [IsAbsoluteValue abv] (a : ℕ → β) :
    IsCauSeq abv a ↔ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, abv (a m - a n) < ε :=
  ⟨fun h _ hε => h.cauchy₂ hε, fun h ε hε => (h ε hε).imp fun N hN j hj => hN j hj N le_rfl⟩

/-- Agreement for `CauSeq.IsComplete`: a field is complete for `|·|` iff every Cauchy sequence
`(a_n)` has a limit `b` in `K`, `|a_n - b| → 0`.
Catalogue: nt-def-complete-valued-field. -/
theorem isComplete_iff_forall_exists_tendsto {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    CauSeq.IsComplete K v ↔
      ∀ a : ℕ → K, IsCauSeq v a → ∃ b, ∀ ε > 0, ∃ N, ∀ n ≥ N, v (a n - b) < ε := by
  constructor
  · intro h a ha
    obtain ⟨b, hb⟩ := h.isComplete ⟨a, ha⟩
    exact ⟨b, fun ε hε => (hb ε hε).imp fun N hN n hn => hN n hn⟩
  · intro h
    refine ⟨fun s => ?_⟩
    obtain ⟨b, hb⟩ := h s s.2
    exact ⟨b, fun ε hε => (hb ε hε).imp fun N hN n hn => hN n hn⟩

end MathlibAgreement

section AffinoidField

variable {K : Type*} [Field K] [TopologicalSpace K]

/-- In a nonarchimedean field, a power-bounded element has absolute value at most `1`. -/
theorem abv_le_one_of_isPowerBounded {v : AbsoluteValue K ℝ} (hv : v.DefinesNonarchimedeanField)
    {x : K} (hx : IsPowerBounded x) : v x ≤ 1 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨V, hV, hVx⟩ := hx _ ((hv.hasBasis_nhds 0).mem_of_mem one_pos)
  obtain ⟨δ, hδ, hδV⟩ := (hv.hasBasis_nhds 0).mem_iff.1 hV
  obtain ⟨z, hz0, hz1⟩ : ∃ z : K, z ≠ 0 ∧ v z < 1 := by
    obtain ⟨y, hy0, hy1⟩ := hv.isNontrivial
    rcases hy1.lt_or_gt with hy | hy
    · exact ⟨y, hy0, hy⟩
    · exact ⟨y⁻¹, inv_ne_zero hy0, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hy⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ hz1
  have hw0 : 0 < v (z ^ k) := v.pos (pow_ne_zero k hz0)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / v (z ^ k)) h
  have hlt := hVx (z ^ k) (hδV (by simpa [map_pow] using hk)) (x ^ n) ⟨n, rfl⟩
  simp only [Set.mem_ofPred_eq, sub_zero, map_mul, map_pow] at hlt
  rw [div_lt_iff₀ hw0] at hn
  rw [map_pow] at hn
  linarith [mul_comm (v x ^ n) (v z ^ k)]

/-- In a nonarchimedean field, a set of elements of absolute value at most `1` is bounded. -/
theorem isBounded_of_forall_abv_le_one {v : AbsoluteValue K ℝ} (hv : v.DefinesNonarchimedeanField)
    {S : Set K} (hS : ∀ s ∈ S, v s ≤ 1) : TopologicalRing.IsBounded S := by
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := (hv.hasBasis_nhds 0).mem_iff.1 hU
  refine ⟨_, (hv.hasBasis_nhds 0).mem_of_mem hε, fun y hy s hs => hεU ?_⟩
  simp only [Set.mem_ofPred_eq, sub_zero, map_mul] at hy ⊢
  exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left (hS s hs) (v.nonneg y)) hy

end AffinoidField

section AffinoidFieldAgreement

variable {K : Type*} [Field K] [TopologicalSpace K]

/-- Agreement for `HuberPair.IsAffinoidField`: over a nonarchimedean field `K`, a Huber pair
`(K, K⁺)` (so `K⁺` is an open subring contained in `K°`) is an affinoid field iff `K⁺` is a
valuation subring — the source's definition (boundedness of `K⁺` is then automatic).
Catalogue: nt-def-affinoid-field. -/
theorem isAffinoidField_iff_exists_valuationSubring [IsNonarchimedeanField K] (P : HuberPair K) :
    HuberPair.IsAffinoidField P ↔ ∃ R : ValuationSubring K, R.toSubring = P.plus := by
  refine ⟨fun h => h.exists_valuationSubring, fun h => ⟨Or.inl ‹_›, h, ?_⟩⟩
  obtain ⟨v, hv⟩ := IsNonarchimedeanField.exists_definesNonarchimedeanField (K := K)
  exact isBounded_of_forall_abv_le_one hv fun s hs =>
    abv_le_one_of_isPowerBounded hv (P.isRingOfIntegralElements.2.2 hs)

end AffinoidFieldAgreement

end RingTheory.Valuation.Completion.Sanity
