import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Taylor
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySingleValued
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TauFour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnifiedDetermined
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The unified invariant at the roots of order one, two and four

The values of `τ_ζ` at the orders one and two are `1`, and at order four `(-1)` to the Rokhlin
invariant. Read in the first coefficients of the expansion `1 + c₁ (q - 1) + c₂ (q - 1) ^ 2 + ⋯`
of the unified invariant, they say that `4` divides `c₁ - 2 c₂` and that `c₂` reduces to the
Rokhlin invariant.

## Main results

* `Canon.ClosedOrientedManifold.IsWRTInvariant.eq_one_of_order_two`
* `Canon.ClosedOrientedManifold.IsUnifiedWRTInvariant.coeff_zero_taylorOne`
* `Canon.ClosedOrientedManifold.IsUnifiedWRTInvariant.four_dvd_coeff_sub`
* `Canon.ClosedOrientedManifold.IsUnifiedWRTInvariant.coeff_two_eq_rokhlin`
-/

noncomputable section

open Polynomial Finset

namespace Canon

namespace HabiroRing

/-- The value at a root of unity `x` is a partial sum of the expansion at one up to a multiple of
the first omitted power of `x - 1`. -/
theorem exists_eval_eq_sum_add {A : Type*} [CommRing A] (f : HabiroRing ℤ) {x : A}
    (hx : IsOfFinOrder x) (N : ℕ) :
    ∃ U : ℤ[X], eval x hx f =
      ∑ i ∈ range N, ((PowerSeries.coeff i (taylorOne f) : ℤ) : A) * (x - 1) ^ i +
        (x - 1) ^ N * aeval (x - 1) U := by
  let n := max N (orderOf x)
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (proj n f)
  obtain ⟨U, hU⟩ : X ^ N ∣ taylor 1 P - ∑ i ∈ range N, monomial i ((taylor 1 P).coeff i) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    simp [coeff_monomial, Finset.sum_ite_eq', mem_range.2 hd]
  refine ⟨U, ?_⟩
  have hT : aeval (x - 1) (taylor 1 P) = aeval x P := by simp [taylor_apply, aeval_comp]
  have hE := congrArg (aeval (x - 1)) hU
  rw [map_sub, map_sum, map_mul, map_pow, aeval_X, hT, sub_eq_iff_eq_add'] at hE
  rw [eval_eq_aeval hx f (le_max_right _ _) hP.symm, hE]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [coeff_taylorOne f ((mem_range.1 hi).trans_le (le_max_left _ _)) hP.symm, aeval_monomial]
  simp

end HabiroRing

namespace ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3}

/-- At the order two the only value of `τ_ζ` is `1`. -/
theorem IsWRTInvariant.eq_one_of_order_two {z : ℂˣ} {x : ℂ} (hx : M.IsWRTInvariant 2 z x) :
    x = 1 := by
  obtain ⟨-, L, -, hx⟩ := hx
  rw [if_neg (by norm_num)] at hx
  obtain ⟨D, -, rfl⟩ := hx
  simp [LinkDiagram.wrtValue, LinkDiagram.kirbyJones_two]

variable {hM : IsIntegralHomologySphere M.carrier} {J : HabiroRing ℤ}

/-- The expansion of a unified invariant begins with `1`. -/
theorem IsUnifiedWRTInvariant.coeff_zero_taylorOne (hJ : M.IsUnifiedWRTInvariant hM J) :
    PowerSeries.coeff 0 (HabiroRing.taylorOne J) = 1 := by
  obtain ⟨z, hz, hz4⟩ := exists_primitiveRoot_pow_four_eq (IsOfFinOrder.one (G := ℂ))
  have hr : 0 < orderOf (1 : ℂ) := IsOfFinOrder.one.orderOf_pos
  have hw := (hJ _ hr z hz _).2 rfl
  obtain ⟨-, L, -, h⟩ := hw
  rw [if_pos orderOf_one] at h
  obtain ⟨U, hU⟩ := HabiroRing.exists_eval_eq_sum_add J (isOfFinOrder_pow_four hr hz) 1
  rw [h, sum_range_one, hz4, sub_self, pow_zero, mul_one, pow_one, zero_mul, add_zero] at hU
  exact_mod_cast hU.symm

/-- The value `1` at `-1` makes the coefficients of `q - 1` and `(q - 1) ^ 2` satisfy
`c₁ ≡ 2 c₂` modulo four. -/
theorem IsUnifiedWRTInvariant.four_dvd_coeff_sub (hJ : M.IsUnifiedWRTInvariant hM J) :
    4 ∣ PowerSeries.coeff 1 (HabiroRing.taylorOne J) -
      2 * PowerSeries.coeff 2 (HabiroRing.taylorOne J) := by
  have hord : orderOf (-1 : ℂ) = 2 := by simp
  have hfin : IsOfFinOrder (-1 : ℂ) := orderOf_pos_iff.1 (by omega)
  obtain ⟨z, hz, hz4⟩ := exists_primitiveRoot_pow_four_eq hfin
  rw [hord] at hz
  obtain ⟨U, hU⟩ := HabiroRing.exists_eval_eq_sum_add J (isOfFinOrder_pow_four two_pos hz) 3
  rw [← ((hJ 2 two_pos z hz _).2 rfl).eq_one_of_order_two.symm] at hU
  simp only [sum_range_succ, range_zero, sum_empty, hz4, hJ.coeff_zero_taylorOne] at hU
  have hint : aeval ((-1 : ℂ) - 1) U = ((U.eval (-2) : ℤ) : ℂ) := by
    rw [show (-1 : ℂ) - 1 = algebraMap ℤ ℂ (-2) by norm_num, aeval_algebraMap_apply,
      ← coe_aeval_eq_eval]
    simp
  rw [hint] at hU
  have h : (1 : ℤ) = 1 + PowerSeries.coeff 1 (HabiroRing.taylorOne J) * (-2) +
      PowerSeries.coeff 2 (HabiroRing.taylorOne J) * 4 + -8 * U.eval (-2) := by
    apply Int.cast_injective (α := ℂ)
    push_cast
    linear_combination hU
  exact ⟨-U.eval (-2), by linarith⟩

/-- The value `(-1) ^ μ` at `√-1` makes the coefficient of `(q - 1) ^ 2` reduce to the Rokhlin
invariant `μ`, as that of `q - 1` is twice an integer. -/
theorem IsUnifiedWRTInvariant.coeff_two_eq_rokhlin (hJ : M.IsUnifiedWRTInvariant hM J)
    {μ : ZMod 2} (hμ : IsRokhlinInvariant M.orientation μ) :
    ((PowerSeries.coeff 2 (HabiroRing.taylorOne J) : ℤ) : ZMod 2) = μ := by
  have hord : orderOf Complex.I = 2 ^ (1 + 1) := orderOf_eq_prime_pow
    (by rw [pow_one, Complex.I_sq]; norm_num) Complex.I_pow_four
  norm_num at hord
  have hfin : IsOfFinOrder Complex.I := orderOf_pos_iff.1 (by omega)
  obtain ⟨z, hz, hz4⟩ := exists_primitiveRoot_pow_four_eq hfin
  rw [hord] at hz
  obtain ⟨U, hU⟩ := HabiroRing.exists_eval_eq_sum_add J (isOfFinOrder_pow_four four_pos hz) 3
  rw [(isWRTInvariant_four_iff_of_singleValued hμ hz4 (fun _ _ ha hb => ha.unique hb) _).1
    ((hJ 4 four_pos z hz _).2 rfl)] at hU
  simp only [sum_range_succ, range_zero, sum_empty, hz4, hJ.coeff_zero_taylorOne] at hU
  obtain ⟨g, hg⟩ : ∃ g : GaussianInt, aeval (Complex.I - 1) U = (g : ℂ) :=
    ⟨aeval ⟨-1, 1⟩ U, by
      rw [← RingHom.toIntAlgHom_apply GaussianInt.toComplex, ← aeval_algHom_apply]
      congr 2
      simp [GaussianInt.toComplex_def]
      ring⟩
  obtain ⟨d, hd⟩ := hJ.four_dvd_coeff_sub
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, (-1 : ℂ) ^ μ.val = ((1 + 2 * k : ℤ) : ℂ) ∧ (k : ZMod 2) = μ := by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) μ with rfl | rfl
    · exact ⟨0, by simp, Int.cast_zero⟩
    · exact ⟨-1, by norm_num [ZMod.val_one], by decide⟩
  rw [hg, hk, GaussianInt.toComplex_def] at hU
  generalize g.re = a, g.im = b at hU
  have hre := congrArg Complex.re hU
  have him := congrArg Complex.im hU
  simp [pow_succ] at hre him
  have hre' : 2 * k = 2 * a - 2 * b - PowerSeries.coeff 1 (HabiroRing.taylorOne J) := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    linarith
  have him' : PowerSeries.coeff 1 (HabiroRing.taylorOne J) + 2 * a + 2 * b =
      2 * PowerSeries.coeff 2 (HabiroRing.taylorOne J) := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    linarith
  rw [← hk', ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  omega

end ClosedOrientedManifold

end Canon

end
