import Canon.RingTheory.MvPowerSeries.Rational
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Rat.Encodable
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Tests for the maximal ideal of `ℚ[[x₁, …, x_k]]`

* A series lies in `RationalPowerSeries.maximalIdeal k` exactly when its constant term vanishes;
  the variables lie in it, while `1`, `1 + xᵢ` and the nonzero constants do not.
* The ideal is maximal, it is the only maximal ideal, it is spanned by the variables, and the
  quotient by it is `ℚ`.
* For `k = 0` the ring is the field `ℚ` and the ideal is zero; for `k ≥ 1` it is not zero, and
  no variable lies in its square.
* The ring is countable for `k = 0` and uncountable for `k ≥ 1`, as a ring of series and not of
  polynomials.
-/

namespace RationalPowerSeries

open MvPowerSeries

variable {k : ℕ}

theorem mem_maximalIdeal_iff (f : RationalPowerSeries k) :
    f ∈ maximalIdeal k ↔ constantCoeff f = 0 := by
  rw [maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

theorem X_mem_maximalIdeal (i : Fin k) : (X i : RationalPowerSeries k) ∈ maximalIdeal k :=
  (mem_maximalIdeal_iff _).2 (constantCoeff_X i)

theorem one_notMem_maximalIdeal : (1 : RationalPowerSeries k) ∉ maximalIdeal k := by
  rw [mem_maximalIdeal_iff, map_one]
  exact one_ne_zero

theorem isUnit_one_add_X (i : Fin k) : IsUnit (1 + X i : RationalPowerSeries k) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one, constantCoeff_X, add_zero]
  exact isUnit_one

theorem one_add_X_notMem_maximalIdeal (i : Fin k) :
    (1 + X i : RationalPowerSeries k) ∉ maximalIdeal k := by
  rw [mem_maximalIdeal_iff, map_add, map_one, constantCoeff_X, add_zero]
  exact one_ne_zero

theorem C_mem_maximalIdeal_iff (q : ℚ) :
    (C q : RationalPowerSeries k) ∈ maximalIdeal k ↔ q = 0 := by
  rw [mem_maximalIdeal_iff, constantCoeff_C]

theorem isMaximal_maximalIdeal : (maximalIdeal k).IsMaximal :=
  IsLocalRing.maximalIdeal.isMaximal _

theorem eq_maximalIdeal_of_isMaximal (I : Ideal (RationalPowerSeries k)) (hI : I.IsMaximal) :
    I = maximalIdeal k :=
  IsLocalRing.eq_maximalIdeal hI

theorem maximalIdeal_zero : maximalIdeal 0 = ⊥ := by
  refine le_antisymm (fun f hf => ?_) bot_le
  rw [mem_maximalIdeal_iff] at hf
  rw [Ideal.mem_bot]
  ext n
  rw [Subsingleton.elim n 0, coeff_zero_eq_constantCoeff_apply, hf, map_zero]

theorem maximalIdeal_ne_bot (hk : 0 < k) : maximalIdeal k ≠ ⊥ := by
  intro h
  have hX : (X ⟨0, hk⟩ : RationalPowerSeries k) ∈ maximalIdeal k := X_mem_maximalIdeal _
  rw [h, Ideal.mem_bot] at hX
  have h1 := congrArg (coeff (Finsupp.single (⟨0, hk⟩ : Fin k) 1)) hX
  classical
  rw [coeff_X, if_pos rfl, map_zero] at h1
  exact one_ne_zero h1

theorem nonempty_quotient_maximalIdeal_ringEquiv :
    Nonempty ((RationalPowerSeries k ⧸ maximalIdeal k) ≃+* ℚ) := by
  have hker : RingHom.ker (constantCoeff : RationalPowerSeries k →+* ℚ) = maximalIdeal k := by
    ext f
    rw [RingHom.mem_ker, mem_maximalIdeal_iff]
  rw [← hker]
  exact ⟨RingHom.quotientKerEquivOfRightInverse (g := C) fun q => constantCoeff_C q⟩

theorem X_notMem_maximalIdeal_sq (i : Fin k) :
    (X i : RationalPowerSeries k) ∉ maximalIdeal k ^ 2 := by
  classical
  have key : ∀ f ∈ maximalIdeal k ^ 2, coeff (Finsupp.single i 1) f = 0 := by
    intro f hf
    rw [pow_two] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [mem_maximalIdeal_iff] at ha hb
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum := congrArg Finsupp.degree (Finset.mem_antidiagonal.1 hp)
      rw [map_add, Finsupp.degree_single] at hsum
      rcases Nat.eq_zero_or_pos (Finsupp.degree p.1) with h1 | h1
      · rw [(Finsupp.degree_eq_zero_iff _).1 h1, coeff_zero_eq_constantCoeff_apply, ha,
          zero_mul]
      · have h2 : Finsupp.degree p.2 = 0 := by omega
        rw [(Finsupp.degree_eq_zero_iff _).1 h2, coeff_zero_eq_constantCoeff_apply, hb,
          mul_zero]
    · rw [map_add, ha, hb, add_zero]
  intro h
  have h1 := key _ h
  rw [coeff_X, if_pos rfl] at h1
  exact one_ne_zero h1

theorem countable_rationalPowerSeries_zero : Countable (RationalPowerSeries 0) :=
  (Equiv.funUnique (Fin 0 →₀ ℕ) ℚ).injective.countable

theorem uncountable_rationalPowerSeries_succ (k : ℕ) :
    Uncountable (RationalPowerSeries (k + 1)) := by
  classical
  refine ⟨fun hc => ?_⟩
  obtain ⟨e, he⟩ := exists_injective_nat (RationalPowerSeries (k + 1))
  -- the series with coefficient `1` at `x₀ ^ n` for `n ∈ S` remembers the set `S`
  refine Function.cantor_injective
    (fun S : Set ℕ => e fun m : Fin (k + 1) →₀ ℕ => if m 0 ∈ S then 1 else 0) fun S T hST => ?_
  ext n
  have h := congrFun (he hST) (Finsupp.single 0 n)
  simp only [Finsupp.single_eq_same] at h
  by_cases hS : n ∈ S <;> by_cases hT : n ∈ T <;> simp_all

theorem maximalIdeal_eq_span_X :
    maximalIdeal k = Ideal.span (Set.range (X : Fin k → RationalPowerSeries k)) := by
  classical
  refine le_antisymm (fun f hf => ?_) (Ideal.span_le.2 ?_)
  · rw [mem_maximalIdeal_iff] at hf
    -- `g i` collects the monomials of `f` whose first variable is `xᵢ`, divided by `xᵢ`
    let g : Fin k → RationalPowerSeries k := fun i n =>
      if ∀ j < i, n j = 0 then coeff (n + Finsupp.single i 1) f else 0
    have hg : ∀ i n, coeff n (X i * g i) =
        if 0 < n i ∧ ∀ j < i, n j = 0 then coeff n f else 0 := by
      intro i n
      rw [X_def, coeff_monomial_mul, one_mul]
      by_cases hn : Finsupp.single i 1 ≤ n
      · have hi : 0 < n i := Finsupp.single_le_iff.1 hn
        have hlt : ∀ j < i, (n - Finsupp.single i 1 : Fin k →₀ ℕ) j = n j := fun j hj => by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_gt hj).symm, tsub_zero]
        rw [if_pos hn]
        change (if ∀ j < i, (n - Finsupp.single i 1 : Fin k →₀ ℕ) j = 0 then
          coeff (n - Finsupp.single i 1 + Finsupp.single i 1) f else 0) = _
        rw [tsub_add_cancel_of_le hn]
        exact if_congr ⟨fun h => ⟨hi, fun j hj => hlt j hj ▸ h j hj⟩,
          fun h j hj => (hlt j hj).symm ▸ h.2 j hj⟩ rfl rfl
      · rw [if_neg hn, if_neg]
        rintro ⟨hi, -⟩
        exact hn (Finsupp.single_le_iff.2 hi)
    have hf' : f = ∑ i, X i * g i := by
      ext n
      rw [map_sum]
      simp only [hg]
      by_cases hn : n = 0
      · subst hn
        rw [coeff_zero_eq_constantCoeff_apply, hf]
        exact (Finset.sum_eq_zero fun i _ => if_neg fun h => lt_irrefl _ h.1).symm
      · have hex : {i : Fin k | n i ≠ 0}.Nonempty := by
          by_contra hall
          exact hn (Finsupp.ext fun i => by_contra fun hi => hall ⟨i, hi⟩)
        obtain ⟨i₀, hi₀, hmin⟩ := wellFounded_lt.has_min {i : Fin k | n i ≠ 0} hex
        have hzero : ∀ j < i₀, n j = 0 := fun j hj => by_contra fun hne => hmin j hne hj
        rw [Finset.sum_eq_single i₀, if_pos ⟨Nat.pos_of_ne_zero hi₀, hzero⟩]
        · intro i _ hi
          refine if_neg fun h => ?_
          rcases lt_or_gt_of_ne hi with hlt | hlt
          · exact h.1.ne' (hzero i hlt)
          · exact hi₀ (h.2 i₀ hlt)
        · intro h
          exact absurd (Finset.mem_univ _) h
    rw [hf']
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact X_mem_maximalIdeal i

end RationalPowerSeries
