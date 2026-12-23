import Canon.Other.Proofs.Lemmas.Analysis.ScaledLatticeSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.SineDenominator

/-!
# Local lattice sums

The lattice sum of one tuple of terms against a smooth function supported near a stratum of the
Weyl denominator. It is slowly varying in `r`: after the denominator is split at the stratum the
coefficients do not depend on `r` and are bounded, nonzero integers having modulus at least one.

## Main definitions

* `Canon.localSum`

## Main results

* `Canon.isSlowlyVarying_localSum`
-/

noncomputable section

open scoped ContDiff

namespace Canon

variable {n s : ℕ}

/-- The sum over `ℤ ^ n` of `f (l / r)` times the alternants of `l` at `exp (2πi (ξᵢ + δᵢ / r))`
over the `m`th power of the Weyl denominator at `l / r`. -/
def localSum (m : ℕ) (f : (Fin n → ℝ) → ℂ) (ξ δ : Fin s → Fin n → ℝ) (r : ℕ) : ℂ :=
  ∑' l : Fin n → ℤ, f ((r : ℝ)⁻¹ • fun j => (l j : ℝ)) *
    ((∏ i, alternant l (expTorus (ξ i + (r : ℝ)⁻¹ • δ i))) *
      (weylSine ((r : ℝ)⁻¹ • fun j => (l j : ℝ)) ^ m)⁻¹)

theorem blockDifference_smul (b : Fin n → Fin n) (c : ℝ) (t : Fin n → ℝ) :
    blockDifference b (c • t) =
      (c : ℂ) ^ ((orderedPairs n).filter fun p => b p.1 = b p.2).card * blockDifference b t := by
  rw [blockDifference, blockDifference, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem norm_inv_blockDifference_pow_le (b : Fin n → Fin n) (l : Fin n → ℤ) (m : ℕ) :
    ‖(blockDifference b (fun j => (l j : ℝ)) ^ m)⁻¹‖ ≤ 1 := by
  set z : ℤ := (∏ p ∈ (orderedPairs n).filter (fun p => b p.1 = b p.2), (l p.1 - l p.2)) ^ m
  have e : blockDifference b (fun j => (l j : ℝ)) ^ m = (z : ℂ) := by
    simp [z, blockDifference]
  rw [e, norm_inv, Complex.norm_intCast]
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs h)

theorem coe_expTorus_add_zpow (u v : Fin n → ℝ) (c : ℝ) (j : Fin n) (k : ℤ) :
    (expTorus (u + c • v) j : ℂ) ^ k = (expTorus u j : ℂ) ^ k *
      Complex.exp ((2 * Real.pi * (v j * (c * k)) : ℝ) * Complex.I) := by
  simp only [expTorus, Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  congr 1
  push_cast
  ring

/-- A compactly supported function meets finitely many points of a scaled lattice. -/
theorem finite_support_scaled {g : (Fin n → ℝ) → ℂ} (hg : HasCompactSupport g) {r : ℕ}
    (hr : 0 < r) :
    (Function.support fun l : Fin n → ℤ => g ((r : ℝ)⁻¹ • fun j => (l j : ℝ))).Finite := by
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall 0
  refine (Fintype.piFinset fun _ : Fin n =>
    Finset.Icc (-⌈R * r⌉) ⌈R * r⌉).finite_toSet.subset fun l hl => ?_
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  intro j
  have h1 := (norm_le_pi_norm ((r : ℝ)⁻¹ • fun j => (l j : ℝ)) j).trans
    (mem_closedBall_zero_iff.1 (hR (subset_tsupport g hl)))
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Real.norm_natCast, Real.norm_eq_abs,
    inv_mul_le_iff₀ (Nat.cast_pos.2 hr), mul_comm (r : ℝ)] at h1
  exact abs_le.1 (by exact_mod_cast h1.trans (Int.le_ceil _))

variable {b : Fin n → Fin n} {f : (Fin n → ℝ) → ℂ}

/-- The local sum as a combination of scaled lattice sums. -/
theorem exists_localSum_eq (hf : ContDiff ℝ ∞ f) (hsupp : tsupport f ⊆ blockNeighbourhood b)
    (hcpt : HasCompactSupport f) (m : ℕ) (ξ δ : Fin s → Fin n → ℝ) :
    ∃ (c : (Fin s → Equiv.Perm (Fin n)) → (Fin n → ℤ) → ℂ)
      (Φ : (Fin s → Equiv.Perm (Fin n)) → (Fin n → ℝ) → ℂ) (N : ℕ),
      (∀ σ l, ‖c σ l‖ ≤ 1) ∧ (∀ σ, ContDiff ℝ ∞ (Φ σ) ∧ HasCompactSupport (Φ σ)) ∧
      ∀ r : ℕ, 0 < r → localSum m f ξ δ r = (r : ℂ) ^ N *
        ∑ σ, ∑' l : Fin n → ℤ, c σ l * Φ σ ((r : ℝ)⁻¹ • fun j => (l j : ℝ)) := by
  let E : (Fin s → Equiv.Perm (Fin n)) → (Fin n → ℝ) → ℂ := fun σ t =>
    ∏ i, ∏ j, Complex.exp ((2 * Real.pi * (δ i j * t (σ i j)) : ℝ) * Complex.I)
  let c : (Fin s → Equiv.Perm (Fin n)) → (Fin n → ℤ) → ℂ := fun σ l =>
    (∏ i, ((σ i).sign : ℂ) * ∏ j, (expTorus (ξ i) j : ℂ) ^ l (σ i j)) *
      (blockDifference b (fun j => (l j : ℝ)) ^ m)⁻¹
  refine ⟨c, fun σ t => f t * sineFactor b t ^ m * E σ t,
    ((orderedPairs n).filter fun p => b p.1 = b p.2).card * m, fun σ l => ?_,
    fun σ => ⟨?_, (hcpt.mul_right).mul_right⟩, fun r hr => ?_⟩
  · have hsgn : ∀ π : Equiv.Perm (Fin n), ‖((π.sign : ℤ) : ℂ)‖ = 1 := fun π => by
      rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
    simp only [c, norm_mul, norm_prod, norm_zpow, Circle.norm_coe, one_zpow, Finset.prod_const_one,
      mul_one, hsgn, one_mul]
    exact norm_inv_blockDifference_pow_le b l m
  · refine (contDiff_mul_sineFactor hf hsupp m).mul (contDiff_prod fun i _ => contDiff_prod
      fun j _ => Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (contDiff_const.mul (contDiff_apply ℝ ℝ (σ i j))))).mul contDiff_const))
  have hterm : ∀ l : Fin n → ℤ, f ((r : ℝ)⁻¹ • fun j => (l j : ℝ)) *
      ((∏ i, alternant l (expTorus (ξ i + (r : ℝ)⁻¹ • δ i))) *
        (weylSine ((r : ℝ)⁻¹ • fun j => (l j : ℝ)) ^ m)⁻¹) =
      (r : ℂ) ^ (((orderedPairs n).filter fun p => b p.1 = b p.2).card * m) *
        ∑ σ, c σ l * (f ((r : ℝ)⁻¹ • fun j => (l j : ℝ)) *
          sineFactor b ((r : ℝ)⁻¹ • fun j => (l j : ℝ)) ^ m *
            E σ ((r : ℝ)⁻¹ • fun j => (l j : ℝ))) := by
    intro l
    have halt : ∏ i, alternant l (expTorus (ξ i + (r : ℝ)⁻¹ • δ i)) =
        ∑ σ : Fin s → Equiv.Perm (Fin n),
          (∏ i, ((σ i).sign : ℂ) * ∏ j, (expTorus (ξ i) j : ℂ) ^ l (σ i j)) *
            E σ ((r : ℝ)⁻¹ • fun j => (l j : ℝ)) := by
      simp only [alternant_eq_sum]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      simp only [coe_expTorus_add_zpow, Pi.smul_apply, smul_eq_mul]
    rw [inv_weylSine_pow b, blockDifference_smul, mul_pow, mul_inv, ← pow_mul, ← inv_pow,
      Complex.ofReal_inv, inv_inv, Complex.ofReal_natCast, halt, Finset.sum_mul, Finset.mul_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by simp only [c]; ring
  have hfin : ∀ σ, Summable fun l : Fin n → ℤ => c σ l * (f ((r : ℝ)⁻¹ • fun j => (l j : ℝ)) *
      sineFactor b ((r : ℝ)⁻¹ • fun j => (l j : ℝ)) ^ m * E σ ((r : ℝ)⁻¹ • fun j => (l j : ℝ))) :=
    fun σ => summable_of_hasFiniteSupport ((finite_support_scaled hcpt hr).subset fun l hl =>
      left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hl)))
  rw [localSum, tsum_congr hterm, tsum_mul_left, Summable.tsum_finsetSum fun σ _ => hfin σ]

/-- The local sum is slowly varying. -/
theorem isSlowlyVarying_localSum (hf : ContDiff ℝ ∞ f) (hsupp : tsupport f ⊆ blockNeighbourhood b)
    (hcpt : HasCompactSupport f) (m : ℕ) (ξ δ : Fin s → Fin n → ℝ) :
    IsSlowlyVarying (localSum m f ξ δ) := by
  obtain ⟨c, Φ, N, hc, hΦ, h⟩ := exists_localSum_eq hf hsupp hcpt m ξ δ
  have := (IsSlowlyVarying.sum (s := (Finset.univ : Finset (Fin s → Equiv.Perm (Fin n))))
    (u := fun σ r => ∑' l : Fin n → ℤ, c σ l * Φ σ ((r : ℝ)⁻¹ • fun j => (l j : ℝ)))
    fun σ _ => isSlowlyVarying_scaledSum (hΦ σ).1 (hΦ σ).2 (C := 1) (m := 0)
      fun l => by simpa using hc σ l).natCast_pow_mul N
  convert this.add (isSlowlyVarying_of_negligible (u := fun r => if r = 0 then localSum m f ξ δ 0 -
    (0 : ℂ) ^ N * (∑ σ, fun r : ℕ => ∑' l : Fin n → ℤ, c σ l *
      Φ σ ((r : ℝ)⁻¹ • fun j => (l j : ℝ))) 0 else 0) fun K => ?_) using 1
  · funext r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · simp [h r hr, hr.ne', Finset.sum_apply]
  · refine (Asymptotics.isBigO_zero _ _).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_gt_atTop 0] with r hr
    simp [Nat.ne_of_gt hr]

end Canon

end
