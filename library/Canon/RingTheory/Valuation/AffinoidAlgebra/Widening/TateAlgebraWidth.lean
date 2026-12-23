import Canon.RingTheory.Valuation.AffinoidAlgebra
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

open Filter Topology MvPowerSeries

namespace TateAlgebraWidth

section Variables

open scoped Classical in
/-- The linear series `∑ᵢ aᵢ Tᵢ` in the variables `Tᵢ`, `i ∈ ℕ`: the coefficient of the monomial
`Tᵢ` is `aᵢ`, every other coefficient is `0`.
See more: Scholze, *Perfectoid spaces*, Definition 2.6(iii), pdf p. 8.

Catalogue: nt-def-tate-algebra-of-convergent-power-series. -/
noncomputable def linearSeries {k : Type*} [Zero k] (a : ℕ → k) : MvPowerSeries ℕ k :=
  fun t => if h : ∃ i, t = Finsupp.single i 1 then a h.choose else 0

/-- The coefficient of `Tᵢ` in `∑ⱼ aⱼ Tⱼ` is `aᵢ`.
See more: Scholze, *Perfectoid spaces*, Definition 2.6(iii), pdf p. 8.

Catalogue: nt-def-tate-algebra-of-convergent-power-series. -/
theorem coeff_linearSeries_single {k : Type*} [Semiring k] (a : ℕ → k) (i : ℕ) :
    coeff (Finsupp.single i 1) (linearSeries a) = a i := by
  classical
  have h : ∃ j, Finsupp.single i 1 = Finsupp.single j 1 := ⟨i, rfl⟩
  have hj : h.choose = i := (Finsupp.single_left_injective one_ne_zero h.choose_spec).symm
  change dite _ _ _ = a i
  rw [dif_pos h, hj]

/-- Over an ultrametric normed field, `∑ᵢ aᵢ Tᵢ` lies in `k⟨Tᵢ | i ∈ ℕ⟩` as soon as `aᵢ → 0`.
See more: Scholze, *Perfectoid spaces*, Definition 2.6(iii), pdf p. 8.

Catalogue: nt-def-tate-algebra-of-convergent-power-series. -/
theorem linearSeries_mem_tateAlgebra {k : Type*} [NormedField k] [IsUltrametricDist k]
    (a : ℕ → k) (ha : Tendsto a atTop (𝓝 0)) : linearSeries a ∈ tateAlgebra k ℕ := by
  classical
  change IsRestricted 1 _
  unfold IsRestricted
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendsto_nhds] at ha
  have hfin : {i : ℕ | ¬ dist (a i) 0 < ε}.Finite := by
    rw [← Nat.cofinite_eq_atTop] at ha
    exact Filter.eventually_cofinite.1 (ha ε hε)
  refine Filter.eventually_cofinite.2 ((hfin.image fun i => Finsupp.single i 1).subset ?_)
  intro t ht
  simp only [Set.mem_ofPred_eq, Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one,
    mul_one, dist_zero_right, norm_norm] at ht
  by_cases h : ∃ i, t = Finsupp.single i 1
  · obtain ⟨i, rfl⟩ := h
    refine ⟨i, ?_, rfl⟩
    rw [coeff_linearSeries_single] at ht
    simpa using ht
  · exfalso
    apply ht
    have h0 : coeff t (linearSeries a) = 0 := by
      change dite _ _ _ = 0
      rw [dif_neg h]
    rw [h0, norm_zero]
    exact hε

/-- Instance in infinitely many variables (`σ = ℕ`, which the print excludes): the series
`∑ᵢ 2ⁱ Tᵢ`, whose coefficients tend to `0` and which involves every variable `Tᵢ`, lies in
`ℚ₂⟨Tᵢ | i ∈ ℕ⟩`.
See more: Scholze, *Perfectoid spaces*, Definition 2.6(iii), pdf p. 8.
Catalogue: nt-def-tate-algebra-of-convergent-power-series. -/
theorem linearSeries_two_pow_mem_tateAlgebra :
    linearSeries (fun i => (2 : ℚ_[2]) ^ i) ∈ tateAlgebra ℚ_[2] ℕ := by
  refine linearSeries_mem_tateAlgebra _ ?_
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
  have h2 : ‖(2 : ℚ_[2])‖ < 1 := by
    have := Padic.norm_p_lt_one (p := 2)
    exact_mod_cast this
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h2).eventually
    (gt_mem_nhds hε)] with i hi
  rwa [norm_pow]

/-- Non-instance in infinitely many variables: `∑ᵢ Tᵢ` (the coefficient `1` at every variable) is
not in `ℚ₂⟨Tᵢ | i ∈ ℕ⟩`: the condition `xᵢ → 0` bites along the variables as well.
See more: Scholze, *Perfectoid spaces*, Definition 2.6(iii), pdf p. 8.
Catalogue: nt-def-tate-algebra-of-convergent-power-series. -/
theorem linearSeries_one_not_mem_tateAlgebra :
    linearSeries (fun _ => (1 : ℚ_[2])) ∉ tateAlgebra ℚ_[2] ℕ := by
  intro h
  change IsRestricted 1 _ at h
  have hinj : Function.Injective fun i : ℕ => (Finsupp.single i 1 : ℕ →₀ ℕ) :=
    Finsupp.single_left_injective one_ne_zero
  have h1 := h.comp (Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite)
  have h2 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    refine h1.congr fun i => ?_
    rw [Function.comp_apply, coeff_linearSeries_single]
    simp [Finsupp.prod]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-- The Gauss norm topology at `σ = ℕ`: the variables `Tᵢ ∈ ℚ₂⟨Tᵢ | i ∈ ℕ⟩` do not tend to `0`
(each has a coefficient `1`).
See more: Scholze, *Perfectoid spaces*, Definition 2.6(iii), pdf p. 8.
Catalogue: nt-def-tate-algebra-of-convergent-power-series. -/
theorem not_tendsto_X_tateAlgebra_nat (x : ℕ → tateAlgebra ℚ_[2] ℕ)
    (hx : ∀ i, (x i : MvPowerSeries ℕ ℚ_[2]) = X i) : ¬ Tendsto x atTop (𝓝 0) := by
  intro h
  have hind : IsInducing fun f : tateAlgebra ℚ_[2] ℕ =>
      UniformFun.ofFun fun t => coeff t (f : MvPowerSeries ℕ ℚ_[2]) := ⟨rfl⟩
  rw [hind.tendsto_nhds_iff, UniformFun.tendsto_iff_tendstoUniformly,
    Metric.tendstoUniformly_iff] at h
  obtain ⟨i, hi⟩ := (h 1 one_pos).exists
  have := hi (Finsupp.single i 1)
  simp [hx, coeff_X] at this

/-- Each variable `Tᵢ`, `i ∈ ℕ`, lies in `ℚ₂⟨Tᵢ | i ∈ ℕ⟩`.
See more: Scholze, *Perfectoid spaces*, Definition 2.6(iii), pdf p. 8.

Catalogue: nt-def-tate-algebra-of-convergent-power-series. -/
theorem X_mem_tateAlgebra_nat (i : ℕ) : (X i : MvPowerSeries ℕ ℚ_[2]) ∈ tateAlgebra ℚ_[2] ℕ :=
  isRestricted_monomial _ _ _

/-- The instance `σ = ℕ` is not the printed one: `ℕ` is in bijection with no `Fin n`, so
the variables of `ℚ₂⟨Tᵢ | i ∈ ℕ⟩` cannot be relabelled as `T₁, …, Tₙ`, and the variables `Tᵢ` do not
tend to `0` in it.
See more: Scholze, *Perfectoid spaces*, Definition 2.6(iii), pdf p. 8.
Catalogue: nt-def-tate-algebra-of-convergent-power-series. -/
theorem nat_variables_not_printed :
    (¬ ∃ n : ℕ, Nonempty (ℕ ≃ Fin n)) ∧
      ¬ Tendsto (fun i => (⟨X i, X_mem_tateAlgebra_nat i⟩ : tateAlgebra ℚ_[2] ℕ)) atTop (𝓝 0) := by
  refine ⟨?_, not_tendsto_X_tateAlgebra_nat _ fun _ => rfl⟩
  rintro ⟨n, ⟨e⟩⟩
  have : Finite ℕ := Finite.of_equiv _ e.symm
  exact not_finite ℕ

end Variables

section Incomplete

/-- `ℚ` with the `2`-adic absolute value is an ultrametric normed field (every integer has
absolute value at most `1`).
See more: Scholze, *Perfectoid spaces*, Definition 2.1, pdf p. 7.

Catalogue: nt-def-tate-algebra-of-convergent-power-series. -/
theorem isUltrametricDist_padicRat :
    IsUltrametricDist (WithAbs (Rat.AbsoluteValue.padic 2)) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one
    (R := WithAbs (Rat.AbsoluteValue.padic 2)) fun n => ?_
  have h := Rat.AbsoluteValue.padic_le_one 2 (n : ℤ)
  have hn : ((n : ℕ) : WithAbs (Rat.AbsoluteValue.padic 2)) =
      WithAbs.toAbs _ (((n : ℤ) : ℚ)) := rfl
  rw [hn, WithAbs.norm_toAbs_eq]
  exact h

/-- Instance over a field that is not complete (which the print excludes): over `ℚ` with the
`2`-adic absolute value, the series `∑ₘ 2ᵐ Tᵐ` (not a polynomial) lies in `k⟨T⟩`.
See more: Scholze, *Perfectoid spaces*, Definition 2.6(iii), pdf p. 8.
Catalogue: nt-def-tate-algebra-of-convergent-power-series. -/
theorem two_pow_mem_tateAlgebra_padicRat :
    haveI := isUltrametricDist_padicRat
    (fun t => WithAbs.toAbs _ ((2 : ℚ) ^ t 0) :
      MvPowerSeries (Fin 1) (WithAbs (Rat.AbsoluteValue.padic 2))) ∈
      tateAlgebra (WithAbs (Rat.AbsoluteValue.padic 2)) (Fin 1) := by
  have := isUltrametricDist_padicRat
  change IsRestricted 1 _
  have hinj : Function.Injective fun t : Fin 1 →₀ ℕ => t 0 := by
    intro s t hst
    refine Finsupp.ext fun i => ?_
    obtain rfl := Subsingleton.elim i 0
    exact hst
  have h2 : Tendsto (fun t : Fin 1 →₀ ℕ => t 0) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hinj.tendsto_cofinite
  have hn : Rat.AbsoluteValue.padic 2 2 = 2⁻¹ := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
      padicNorm.padicNorm_p_of_prime]
    norm_num
  have hlt : (2⁻¹ : ℝ) < 1 := by norm_num
  refine Tendsto.congr (fun t => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hlt).comp h2)
  change (2⁻¹ : ℝ) ^ t 0 = ‖WithAbs.toAbs _ ((2 : ℚ) ^ t 0)‖ * _
  rw [WithAbs.norm_toAbs_eq, map_pow, hn]
  simp [Finsupp.prod]

/-- The field of the instance is not complete: `ℚ` with the `2`-adic absolute value is countable
and has no isolated point, so by Baire's theorem it is no complete metric space.
See more: Scholze, *Perfectoid spaces*, Definition 2.1, pdf p. 7.
Catalogue: nt-def-tate-algebra-of-convergent-power-series. -/
theorem not_completeSpace_padicRat :
    ¬ CompleteSpace (WithAbs (Rat.AbsoluteValue.padic 2)) := by
  intro hc
  have hcount : Countable (WithAbs (Rat.AbsoluteValue.padic 2)) :=
    (WithAbs.ofAbs_injective _).countable
  have hn : ‖WithAbs.toAbs (Rat.AbsoluteValue.padic 2) (2⁻¹ : ℚ)‖ = 2 := by
    rw [WithAbs.norm_toAbs_eq, map_inv₀, Rat.AbsoluteValue.padic_eq_padicNorm,
      show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicNorm.padicNorm_p_of_prime]
    norm_num
  let _ : NontriviallyNormedField (WithAbs (Rat.AbsoluteValue.padic 2)) :=
    { (inferInstance : NormedField (WithAbs (Rat.AbsoluteValue.padic 2))) with
      non_trivial := ⟨_, by rw [hn]; norm_num⟩ }
  obtain ⟨x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun x : WithAbs (Rat.AbsoluteValue.padic 2) => ({x} : Set _))
    (fun _ => isClosed_singleton) (Set.iUnion_of_singleton _)
  rw [interior_singleton] at hx
  exact Set.not_nonempty_empty hx

end Incomplete

end TateAlgebraWidth
