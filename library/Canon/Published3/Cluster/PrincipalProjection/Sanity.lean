/-
Tests for the canonical map from the cluster variety with principal coefficients.
-/
import Canon.Cluster.UpperAlgebras
import Canon.GarsideBaxter.ThetaFunctions
import Canon.Published3.Cluster.PrincipalProjection
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the canonical map from `A_prin` to the cluster Poisson variety

* Values in type `A₂`.
* The map is the same in all seeds: it carries a mutation of `A_prin` to the mutation of the
  cluster Poisson variety.
* Its fibres are the orbits of a torus.
* The pullback of a variable in type `A₂`; in general, the pullback of a monomial is the monomial
  with the exponents `GarsideBaxter.principalLift`.
-/

namespace Published3.PrincipalProjectionSanity

open Cluster MvPolynomial

variable {I : Type*} [Fintype I] {K : Type*} [Field K]

/-- In type `A₂`, at the point with `A = (2, 3)` and `t = (5, 7)`, the image has the coordinates
`5 * 3` and `7 / 2`. -/
theorem value : principalProjection !![0, 1; -1, 0] (Sum.elim ![(2 : ℚ), 3] ![5, 7]) =
    ![15, 7 / 2] := by
  funext i
  fin_cases i <;> norm_num [principalProjection, Fin.prod_univ_two]

theorem entry_pos (n a : ℤ) (hn : 0 ≤ n) : (|n| * a + n * |a|) / 2 = (a.toNat : ℤ) * n := by
  rw [abs_of_nonneg hn, ← mul_add, Int.toNat_eq_max]
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, max_eq_left h, ← two_mul]
    rw [mul_left_comm, Int.mul_ediv_cancel_left _ two_ne_zero, mul_comm]
  · rw [abs_of_nonpos h, max_eq_right h]; simp

theorem entry_neg (n a : ℤ) (hn : n ≤ 0) : (|n| * a + n * |a|) / 2 = ((-a).toNat : ℤ) * n := by
  have := entry_pos (-n) (-a) (by omega)
  rw [abs_neg, abs_neg] at this
  rw [show |n| * a + n * |a| = -(|n| * -a + -n * |a|) by ring]
  rw [Int.neg_ediv_of_dvd]
  · rw [this]; ring
  · rw [abs_of_nonpos hn, ← mul_add]
    refine Dvd.dvd.mul_left ?_ _
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]; simp
    · rw [abs_of_nonpos h]; exact ⟨-a, by ring⟩

/-- The map does not depend on the seed: it carries a mutation of `A_prin` to the mutation of the
cluster Poisson variety. -/
theorem mutation [DecidableEq I] {ε : Matrix I I ℤ} (hε : ε.transpose = -ε) (k : I)
    {z : I ⊕ I → K} (hz : ∀ i, z i ≠ 0) :
    principalProjection (matrixMutation id ε k) (principalARun ε [k] z) =
      xMutationRun ε [k] (principalProjection ε z) := by
  have hkk : ε k k = 0 := by have := congrFun₂ hε k k; simp at this; omega
  have hu (b : K) (e : I → ℤ) : ∏ j, Function.update (z ∘ Sum.inl) k b j ^ e j =
      b ^ e k * ∏ j ∈ Finset.univ.erase k, z (.inl j) ^ e j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Function.comp_apply]
  have hv (e : I → ℤ) : ∏ j, z (.inl j) ^ e j =
      z (.inl k) ^ e k * ∏ j ∈ Finset.univ.erase k, z (.inl j) ^ e j :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
  funext i
  simp only [principalProjection, principalARun, principalAMutation, xMutationRun,
    xMutationValue, Sum.elim_inl, Sum.elim_inr]
  rw [hu]
  split_ifs with h
  · subst h
    simp [matrixMutation, hkk, hv, mul_comm]
  · set T := z (.inr k) with hT
    set P := ∏ j, z (.inl j) ^ (ε k j).toNat with hP
    set M := ∏ j, z (.inl j) ^ (-ε k j).toNat with hM
    have hT0 : T ≠ 0 := hz _
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hz _)
    have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hz _)
    have hX : ∏ j, z (.inl j) ^ ε k j = P / M := by
      rw [hP, hM, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hz _), Int.toNat_sub_toNat_neg]
    have hP' : P = ∏ j ∈ Finset.univ.erase k, z (.inl j) ^ (ε k j).toNat := by
      rw [hP, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hkk]; simp
    have hM' : M = ∏ j ∈ Finset.univ.erase k, z (.inl j) ^ (-ε k j).toNat := by
      rw [hM, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hkk]; simp
    have hik : matrixMutation id ε k i k = -ε i k := by simp [matrixMutation]
    rw [hX, hv, hik]
    rcases le_total 0 (ε i k) with hn | hn
    · have hprod : ∏ j ∈ Finset.univ.erase k, z (.inl j) ^ matrixMutation id ε k i j =
          (∏ j ∈ Finset.univ.erase k, z (.inl j) ^ ε i j) * P ^ ε i k := by
        rw [hP', ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (hz _), ← entry_pos _ _ hn]
        simp [matrixMutation, h, Finset.ne_of_mem_erase hj]
      rw [hprod]
      obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le hn
      rw [hn']
      rcases n.eq_zero_or_pos with rfl | hpos
      · simp
      · have : (1 + (T * (P / M)) ^ (-(n : ℤ).sign)) = (T * P + M) / (T * P) := by
          rw [Int.sign_eq_one_of_pos (by exact_mod_cast hpos)]
          field_simp
        rw [this, zpow_neg, zpow_neg, div_zpow, mul_zpow, mul_zpow, inv_zpow]
        simp only [zpow_natCast, Int.toNat_natCast, hT]
        have := pow_ne_zero n (hz (.inl k))
        field_simp
    · have hprod : ∏ j ∈ Finset.univ.erase k, z (.inl j) ^ matrixMutation id ε k i j =
          (∏ j ∈ Finset.univ.erase k, z (.inl j) ^ ε i j) * M ^ ε i k := by
        rw [hM', ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (hz _), ← entry_neg _ _ hn]
        simp [matrixMutation, h, Finset.ne_of_mem_erase hj]
      rw [hprod]
      obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hn)
      rw [← neg_neg (ε i k), hn']
      rcases n.eq_zero_or_pos with rfl | hpos
      · simp
      · have : (1 + (T * (P / M)) ^ (-(-(n : ℤ)).sign)) = (T * P + M) / M := by
          rw [Int.sign_neg, neg_neg, Int.sign_eq_one_of_pos (by exact_mod_cast hpos)]
          field_simp
          ring
        rw [this]
        simp only [zpow_neg, neg_neg, zpow_natCast, Int.toNat_neg_natCast, pow_zero, div_pow, mul_pow,
          inv_pow]
        have := pow_ne_zero n (hz (.inl k))
        field_simp

/-- The fibres are the orbits of a torus, which multiplies `A j` by `s j` and `t i` by
`∏ j, s j ^ (-ε i j)`. -/
theorem fibre (ε : Matrix I I ℤ) {z w : I ⊕ I → K} (hz : ∀ i, z i ≠ 0) (hw : ∀ i, w i ≠ 0) :
    principalProjection ε z = principalProjection ε w ↔
      ∃ s : I → Kˣ, (∀ j, w (.inl j) = s j * z (.inl j)) ∧
        ∀ i, w (.inr i) = (∏ j, (s j : K) ^ (-ε i j)) * z (.inr i) := by
  have hA {z : I ⊕ I → K} (hz : ∀ i, z i ≠ 0) (i : I) : ∏ j, z (.inl j) ^ ε i j ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hz _)
  constructor
  · intro h
    refine ⟨fun j => Units.mk0 (w (.inl j) / z (.inl j)) (div_ne_zero (hw _) (hz _)), fun j => ?_,
      fun i => ?_⟩
    · simp [hz]
    · have h' := congrFun h i
      simp only [principalProjection] at h'
      simp only [Units.val_mk0, zpow_neg, div_zpow, inv_div, Finset.prod_div_distrib]
      have := hA hz i
      have := hA hw i
      field_simp
      rw [← h', mul_comm]
  · rintro ⟨s, h1, h2⟩
    funext i
    have hs : ∏ j, (s j : K) ^ ε i j ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (s j).ne_zero
    simp only [principalProjection, h1, h2, mul_zpow, zpow_neg, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib]
    field_simp

omit [Fintype I] in
theorem zpow_sum {x : K} (hx : x ≠ 0) (s : Finset I) (f : I → ℤ) :
    x ^ ∑ i ∈ s, f i = ∏ i ∈ s, x ^ f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ hx, ih]

/-- The variable `X i` pulls back to the coordinate `X i` of the image. -/
theorem pullback_X (ε : Matrix I I ℤ) (k : Type*) [Field k] (i : I) :
    principalPullback ε k (algebraMap (MvPolynomial I k) _ (X i)) =
      principalProjection ε (fun i => algebraMap (MvPolynomial (I ⊕ I) k) _ (X i)) i := by
  simp [principalPullback]
  rfl

/-- In type `A₂` the variable `X 0` pulls back to `t 0 * A 1`. -/
theorem pullback_X_zero :
    principalPullback !![0, 1; -1, 0] ℚ (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0)) =
      algebraMap (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) _ (X (.inr 0) * X (.inl 1)) := by
  rw [pullback_X]
  simp [principalProjection]

/-- A Laurent monomial pulls back to the Laurent monomial with the exponents
`GarsideBaxter.principalLift`. -/
theorem pullback_monomial (ε : Matrix I I ℤ) (k : Type*) [Field k] (n : I → ℤ) :
    principalPullback ε k (∏ i, algebraMap (MvPolynomial I k) _ (X i) ^ n i) =
      ∏ i, algebraMap (MvPolynomial (I ⊕ I) k) (FractionRing (MvPolynomial (I ⊕ I) k)) (X i) ^
        GarsideBaxter.principalLift ε n i := by
  simp only [map_prod, map_zpow₀, pullback_X, principalProjection, Fintype.prod_sum_type,
    GarsideBaxter.principalLift, Sum.elim_inl, Sum.elim_inr, mul_zpow, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  simp only [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ => (zpow_sum (by simp) _ _).symm

end Published3.PrincipalProjectionSanity
