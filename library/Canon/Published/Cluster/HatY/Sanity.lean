import Canon.Published.Cluster.HatY
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.InitialSeed
import Canon.Published3.Cluster.BipartiteSeed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Tests for the hatted variables of a seed

* Property: they mutate like the coefficients, in the ambient field.
* Property: the exchange relation in terms of them.
* Coefficients that are monomials in frozen variables: the hatted variables are those of the
  extended cluster and the extended exchange matrix, `Published3.Cluster.yHat`.
* Value: for the exchange matrix of type `A₂` they are `y₀ / x₁` and `y₁ x₀`.
-/

namespace Published.Cluster.HatYSanity

open ClusterAlgebra _root_.Cluster

attribute [local instance] CoefficientSemifield.isDomain_groupRing

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {ι : Type*} [Fintype ι]

/-- Coefficients do not vanish in the ambient field. -/
theorem coeff_ne_zero (p : P) : (SemifieldSeed.coeff p : F) ≠ 0 :=
  ((Group.isUnit _).map SemifieldSeed.coeff).ne_zero

/-- Property. No hatted variable is zero. -/
theorem hatY_ne_zero (S : SemifieldSeed P F ι) (j : ι) : hatY S j ≠ 0 :=
  mul_ne_zero (coeff_ne_zero _)
    (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (S.algebraicIndependent.ne_zero i))

/-- The two monomials of the exchange relation, from the hatted variable. -/
theorem exchange_eq (S : SemifieldSeed P F ι) (k : ι) :
    SemifieldSeed.coeff (S.y k) * ∏ i, S.x i ^ (S.B i k).toNat + ∏ i, S.x i ^ (-S.B i k).toNat =
      (hatY S k + 1) * ∏ i, S.x i ^ (-S.B i k).toNat := by
  have h : ∏ i, S.x i ^ (S.B i k).toNat =
      (∏ i, S.x i ^ S.B i k) * ∏ i, S.x i ^ (-S.B i k).toNat := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (S.algebraicIndependent.ne_zero i)]
    congr 1
    omega
  rw [hatY, h]
  ring

/-- Property. For `ŷ = ŷ_k` the exchange relation reads
`x_k x'_k = (ŷ + 1) / (y_k ⊕ 1) · ∏ x_i ^ [-b_ik]₊`. -/
theorem x_mul_exchangeVariable (S : SemifieldSeed P F ι) (k : ι) :
    S.x k * S.exchangeVariable k =
      (hatY S k + 1) / SemifieldSeed.coeff (S.y k + 1) * ∏ i, S.x i ^ (-S.B i k).toNat := by
  have h := S.algebraicIndependent.ne_zero k
  have h' := coeff_ne_zero (F := F) (S.y k + 1)
  rw [SemifieldSeed.exchangeVariable, exchange_eq]
  field_simp

/-- The sum `ŷ_k + 1` is not zero. -/
theorem hatY_add_one_ne_zero (S : SemifieldSeed P F ι) (k : ι) : hatY S k + 1 ≠ 0 := fun h =>
  S.exchange_ne_zero k (by rw [exchange_eq, h, zero_mul])

section Mutation

variable [DecidableEq ι]

/-- The exponents in the mutation rule of the hatted variables. -/
theorem exponent_eq (a b c : ℤ) :
    c + (|a| * b + a * |b|) / 2 = c + a * max b 0 + (-a).toNat * b := by
  have h1 : ((-a).toNat : ℤ) = max (-a) 0 := Int.toNat_eq_max (-a)
  rw [h1]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, max_eq_left hb, max_eq_right (by linarith),
      show a * b + a * b = 2 * (a * b) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    ring
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, max_eq_right hb, max_eq_right (by linarith),
      show a * b + a * -b = 2 * 0 by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    ring
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, max_eq_left hb, max_eq_left (by linarith),
      show -a * b + a * b = 2 * 0 by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    ring
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, max_eq_right hb, max_eq_left (by linarith),
      show -a * b + a * -b = 2 * (-a * b) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    ring

/-- Property. The hatted variables mutate like the coefficients, the sum of the ambient field taking
the place of the auxiliary addition. -/
theorem hatY_mutate (S : SemifieldSeed P F ι) (k j : ι) :
    hatY (S.mutate k) j = if j = k then (hatY S k)⁻¹
      else hatY S j * hatY S k ^ max (S.B k j) 0 * (hatY S k + 1) ^ (-S.B k j) := by
  have hx := fun i => S.algebraicIndependent.ne_zero i
  have hc := coeff_ne_zero (F := F) (S.y k + 1)
  have hk : hatY S k = SemifieldSeed.coeff (S.y k) *
      ∏ i ∈ Finset.univ.erase k, S.x i ^ S.B i k := by
    rw [hatY, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), S.B_self, zpow_zero, one_mul]
  split_ifs with h
  · subst h
    rw [hatY, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hk]
    simp only [SemifieldSeed.mutate, matrixMutation, Matrix.of_apply, if_true, S.B_self, neg_zero,
      zpow_zero, one_mul, map_inv, mul_inv, or_true, id_eq, ← Finset.prod_inv_distrib, ← zpow_neg]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  · have hN : ∏ i, S.x i ^ (-S.B i k).toNat =
        ∏ i ∈ Finset.univ.erase k, S.x i ^ (-S.B i k).toNat := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), S.B_self]
      simp
    have hx' : S.exchangeVariable k = (hatY S k + 1) *
        (∏ i ∈ Finset.univ.erase k, S.x i ^ (-S.B i k).toNat) *
          (SemifieldSeed.coeff (S.y k + 1))⁻¹ * (S.x k)⁻¹ := by
      rw [← hN]
      have := x_mul_exchangeVariable S k
      field_simp [hx k] at this ⊢
      linear_combination this
    have hy : ((S.mutate k).y j) = S.y j * S.y k ^ max (S.B k j) 0 * (S.y k + 1) ^ (-S.B k j) :=
      if_neg h
    have hB : (S.mutate k).B k j = -S.B k j := by simp [SemifieldSeed.mutate, matrixMutation]
    have hrest : ∏ i ∈ Finset.univ.erase k, (S.mutate k).x i ^ (S.mutate k).B i j =
        (∏ i ∈ Finset.univ.erase k, S.x i ^ S.B i j) *
          (∏ i ∈ Finset.univ.erase k, S.x i ^ S.B i k) ^ max (S.B k j) 0 *
            (∏ i ∈ Finset.univ.erase k, S.x i ^ (-S.B i k).toNat) ^ S.B k j := by
      rw [← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi := Finset.ne_of_mem_erase hi
      have e : (S.mutate k).B i j =
          S.B i j + S.B i k * max (S.B k j) 0 + (-S.B i k).toNat * S.B k j := by
        rw [← exponent_eq]
        simp [SemifieldSeed.mutate, matrixMutation, hi, h]
      rw [e, zpow_add₀, zpow_add₀, zpow_mul, zpow_mul, zpow_natCast]
      · simp [SemifieldSeed.mutate, Function.update_of_ne hi]
      all_goals simpa [SemifieldSeed.mutate, Function.update_of_ne hi] using hx i
    have hxk : (S.mutate k).x k = S.exchangeVariable k := Function.update_self _ _ _
    have hN0 : ∏ i ∈ Finset.univ.erase k, S.x i ^ (-S.B i k).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i)
    rw [hatY, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hrest, hB, hxk, hx', hy]
    conv_rhs => rw [hatY, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    rw [hk]
    simp only [map_mul, map_zpow, mul_zpow, inv_zpow', neg_neg]
    have h1 : (SemifieldSeed.coeff (S.y k + 1) : F) ^ (-S.B k j) *
        SemifieldSeed.coeff (S.y k + 1) ^ S.B k j = 1 := by
      rw [← zpow_add₀ hc, neg_add_cancel, zpow_zero]
    have h2 : (∏ i ∈ Finset.univ.erase k, S.x i ^ (-S.B i k).toNat) ^ (-S.B k j) *
        (∏ i ∈ Finset.univ.erase k, S.x i ^ (-S.B i k).toNat) ^ S.B k j = 1 := by
      rw [← zpow_add₀ hN0, neg_add_cancel, zpow_zero]
    linear_combination SemifieldSeed.coeff (S.y j) * SemifieldSeed.coeff (S.y k) ^ max (S.B k j) 0 *
      (SemifieldSeed.coeff (S.y k) * ∏ i ∈ Finset.univ.erase k, S.x i ^ S.B i k + 1) ^ (-S.B k j) *
      S.x k ^ S.B k j * (∏ i ∈ Finset.univ.erase k, S.x i ^ S.B i j) *
      (∏ i ∈ Finset.univ.erase k, S.x i ^ S.B i k) ^ max (S.B k j) 0 *
      ((∏ i ∈ Finset.univ.erase k, S.x i ^ (-S.B i k).toNat) ^ (-S.B k j) *
        (∏ i ∈ Finset.univ.erase k, S.x i ^ (-S.B i k).toNat) ^ S.B k j * h1 + h2)

end Mutation

/-- Coefficients that are monomials in frozen variables. If `y_j = ∏ u_l ^ c_lj` for a family `u` of
coefficients, then `ŷ_j` is that of the extended cluster of `x` and `u` and of the extended exchange
matrix, with the rows of `c` below those of the exchange matrix. -/
theorem hatY_eq_yHat {J : Type*} [Fintype J] (S : SemifieldSeed P F ι) (u : J → P)
    (c : Matrix J ι ℤ) (hy : ∀ j, S.y j = ∏ l, u l ^ c l j) (j : ι) :
    hatY S j = Published3.Cluster.yHat (Sum.elim S.x fun l => SemifieldSeed.coeff (u l))
      (Matrix.fromRows S.B c) j := by
  rw [hatY, hy, Published3.Cluster.yHat, Fintype.prod_sum_type, mul_comm]
  simp

/-- Value. For the exchange matrix of type `A₂`, with `b₀₁ = 1` and `b₁₀ = -1`, the hatted variables
are `y₀ / x₁` and `y₁ x₀`. -/
theorem hatY_typeA_two {P F : Type} [CoefficientSemifield P] [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F (Fin 2)) (hB : S.B = !![0, 1; -1, 0]) :
    hatY S 0 = SemifieldSeed.coeff (S.y 0) / S.x 1 ∧
      hatY S 1 = SemifieldSeed.coeff (S.y 1) * S.x 0 := by
  simp [hatY, hB, Fin.prod_univ_two, div_eq_mul_inv]

/-- Over every semifield there is such a seed, with any coefficients. -/
theorem exists_seed_typeA_two (y : Fin 2 → P) :
    ∃ S : SemifieldSeed P (AmbientField P (Fin 2)) (Fin 2), S.y = y ∧ S.B = !![0, 1; -1, 0] :=
  ⟨StatementNotions.initialSeed y !![0, 1; -1, 0]
    ⟨fun _ => 1, fun _ => one_pos, fun i j => by fin_cases i <;> fin_cases j <;> simp⟩, rfl, rfl⟩

end Published.Cluster.HatYSanity
