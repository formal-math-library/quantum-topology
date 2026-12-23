import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.Recursion

/-!
# Reduction to three columns

Relations `P b` of degree `b + 3` in the outer variable with unit leading coefficients reduce
every polynomial, linearly over the polynomials in the inner variable, to a combination of the
first three powers of the outer variable.

## Main definitions

* `Canon.PretzelTwoThree.reduceColumns`

## Main results

* `Canon.PretzelTwoThree.map_reduceColumns`: the reduction does not change values at which the
  relations vanish.
-/

noncomputable section

open Polynomial

namespace Canon.PretzelTwoThree

variable {R : Type*} [CommRing R]

/-- Relations of degree `b + 3` in the outer variable with unit leading coefficients. -/
structure IsTriangular (P : ℕ → R[X][X]) : Prop where
  natDegree_le : ∀ b, (P b).natDegree ≤ b + 3
  isUnit_coeff : ∀ b, IsUnit ((P b).coeff (b + 3))

/-- The columns of a power of the outer variable. -/
def powColumns (P : ℕ → R[X][X]) : ℕ → Fin 3 → R[X]
  | c =>
    if h : c < 3 then Pi.single ⟨c, h⟩ 1
    else -Ring.inverse ((P (c - 3)).coeff c) •
      ∑ i : Fin c, (P (c - 3)).coeff i • powColumns P i
decreasing_by exact i.isLt

/-- The columns to which a polynomial reduces. -/
def reduceColumns (P : ℕ → R[X][X]) : R[X][X] →ₗ[R[X]] (Fin 3 → R[X]) :=
  Polynomial.lsum fun c => LinearMap.toSpanSingleton R[X] _ (powColumns P c)

variable {P : ℕ → R[X][X]}

theorem reduceColumns_C_mul_X_pow (q : R[X]) (c : ℕ) :
    reduceColumns P (C q * X ^ c) = q • powColumns P c := by
  rw [C_mul_X_pow_eq_monomial, reduceColumns, lsum_apply, sum_monomial_index _ _ (by simp)]
  rfl

theorem reduceColumns_X_pow (c : ℕ) : reduceColumns P (X ^ c) = powColumns P c := by
  simpa using reduceColumns_C_mul_X_pow (1 : R[X]) c (P := P)

theorem reduceColumns_ofColumns (q : Fin 3 → R[X]) : reduceColumns P (ofColumns q) = q := by
  simp only [ofColumns, map_sum, reduceColumns_C_mul_X_pow]
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (Finset.univ_sum_single q)
  rw [powColumns, dif_pos e.isLt]
  funext i
  by_cases h : i = e <;> simp [h]

theorem IsTriangular.reduceColumns_eq_zero (hP : IsTriangular P) (b : ℕ) :
    reduceColumns P (P b) = 0 := by
  conv_lhs => rw [(P b).as_sum_range' (b + 4) (by have := hP.natDegree_le b; omega)]
  simp only [map_sum, ← C_mul_X_pow_eq_monomial, reduceColumns_C_mul_X_pow]
  rw [Finset.sum_range_succ]
  rw [powColumns.eq_def P (b + 3)]
  rw [dif_neg (by omega), show b + 3 - 3 = b by omega, neg_smul, smul_neg, smul_smul,
    Ring.mul_inverse_cancel _ (hP.isUnit_coeff b), one_smul,
    Fin.sum_univ_eq_sum_range fun i => (P b).coeff i • powColumns P i, add_neg_cancel]

/-- Reduction to the columns does not change the values of a map that kills every multiple of a
relation by a power of the inner variable. -/
theorem map_reduceColumns (hP : IsTriangular P) {M : Type*} [AddCommGroup M] [Module R M]
    (θ : R[X][X] →ₗ[R] M) (h : ∀ a b, θ (C (X ^ a) * P b) = 0) (f : R[X][X]) :
    θ (ofColumns (reduceColumns P f)) = θ f := by
  have h' : ∀ q b, θ (C q * P b) = 0 := fun q b => by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, add_zero]
    | monomial a r =>
      rw [← smul_X_eq_monomial,
        show C (r • (X ^ a : R[X])) * P b = r • (C (X ^ a) * P b) by
          rw [← smul_C, smul_mul_assoc], map_smul, h, smul_zero]
  have hlin : ∀ p q : R[X], ∀ v w : Fin 3 → R[X],
      ofColumns (p • v + q • w) = C p * ofColumns v + C q * ofColumns w := fun p q v w => by
    simp only [ofColumns, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, map_add, map_mul, add_mul, mul_assoc]
  set γ : R[X][X] →ₗ[R[X]] R[X][X] :=
    { toFun := fun f => ofColumns (reduceColumns P f) - f
      map_add' := fun f g => by
        have := hlin 1 1 (reduceColumns P f) (reduceColumns P g)
        simp only [one_smul, map_one, one_mul] at this
        rw [map_add, this]; ring
      map_smul' := fun p f => by
        have := hlin p 0 (reduceColumns P f) 0
        simp only [zero_smul, add_zero, map_zero, zero_mul] at this
        rw [map_smul, this, RingHom.id_apply, smul_eq_C_mul, smul_eq_C_mul, mul_sub] }
  suffices H : ∀ c q, θ (C q * γ (X ^ c)) = 0 by
    rw [← sub_eq_zero, ← map_sub, show ofColumns (reduceColumns P f) - f = γ f from rfl]
    conv_lhs => rw [f.as_sum_range]
    rw [map_sum, map_sum]
    exact Finset.sum_eq_zero fun c _ => by
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, H]
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro q
    by_cases hc : c < 3
    · have hz : reduceColumns P (X ^ c) = Pi.single ⟨c, hc⟩ 1 := by
        rw [reduceColumns_X_pow, powColumns, dif_pos hc]
      have : γ (X ^ c) = 0 := by
        show ofColumns (reduceColumns P (X ^ c)) - X ^ c = 0
        rw [hz, ofColumns, Finset.sum_eq_single ⟨c, hc⟩ (fun e _ he => by simp [he])
          (fun he => absurd (Finset.mem_univ _) he)]
        simp
      rw [this, mul_zero, map_zero]
    · obtain ⟨b, rfl⟩ : ∃ b, c = b + 3 := ⟨c - 3, by omega⟩
      have hP0 : γ (P b) = -P b := by
        show ofColumns (reduceColumns P (P b)) - P b = -P b
        rw [hP.reduceColumns_eq_zero]
        simp [ofColumns]
      have h0 := congrArg γ ((P b).as_sum_range' (b + 4) (by have := hP.natDegree_le b; omega))
      rw [hP0, map_sum, Finset.sum_range_succ] at h0
      simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul] at h0
      set u := Ring.inverse ((P b).coeff (b + 3))
      have e : γ (X ^ (b + 3)) =
          C u * -P b - C u * ∑ i ∈ Finset.range (b + 3), (P b).coeff i • γ (X ^ i) := by
        rw [h0, mul_add, add_sub_cancel_left, smul_eq_C_mul, ← mul_assoc, ← map_mul,
          Ring.inverse_mul_cancel _ (hP.isUnit_coeff b), map_one, one_mul]
      have e' : θ (C q * (C u * -P b)) = 0 := by
        rw [show C q * (C u * -P b) = C (q * u * -1) * P b by
          simp only [map_mul, map_neg, map_one]; ring, h']
      rw [e, mul_sub, map_sub, e', Finset.mul_sum, Finset.mul_sum, map_sum,
        Finset.sum_eq_zero fun i hi => ?_, sub_zero]
      rw [smul_eq_C_mul, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      exact ih i (Finset.mem_range.1 hi) _

end Canon.PretzelTwoThree

end
