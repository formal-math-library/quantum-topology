import Canon.Published.Cluster.YSeed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests of Y-seeds and opposite seeds
-/

namespace Published.Cluster.YSeedTest

open ClusterAlgebra _root_.Cluster

variable {P : Type*} [CoefficientSemifield P] {ι : Type*}

/-- The sum `y⁻¹ ⊕ 1` from `y ⊕ 1`. -/
theorem inv_add_one (a : P) : a⁻¹ + 1 = (a + 1) * a⁻¹ := by
  rw [CoefficientSemifield.add_mul, mul_inv_cancel, one_mul, add_comm]

/-- A matrix with a non-zero diagonal entry is not the exchange matrix of a Y-seed. -/
theorem B_self (Y : YSeed P ι) (k : ι) : Y.B k k = 0 := by
  obtain ⟨d, hd, h⟩ := Y.skewSymmetrizable
  exact (mul_eq_zero.1 (by linarith [h k k] : d k * Y.B k k = 0)).resolve_left (hd k).ne'

/-- A matrix with two opposite entries of one sign is not the exchange matrix of a Y-seed. -/
theorem B_ne_symmetric (Y : YSeed P (Fin 2)) : Y.B ≠ !![0, 1; 1, 0] := fun h => by
  obtain ⟨d, hd, hs⟩ := Y.skewSymmetrizable
  have h1 := hs 0 1
  simp only [h, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one] at h1
  linarith [hd 0, hd 1]

/-- The Y-seed `(y, B)` of a labelled seed `(x, y, B)`. -/
def ofSeed {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F ι) :
    YSeed P ι :=
  ⟨S.y, S.B, S.skewSymmetrizable⟩

section Mutation

variable [DecidableEq ι]

/-- The coefficient rule by cases: with `p⁺ = y_k / (y_k ⊕ 1)` and `p⁻ = 1 / (y_k ⊕ 1)`, the
coefficient at `j ≠ k` is multiplied by `(p⁺) ^ b_kj` where `b_kj` is positive and by
`(p⁻) ^ b_kj` where it is negative. -/
theorem mutate_y (Y : YSeed P ι) {k j : ι} (h : j ≠ k) :
    (0 ≤ Y.B k j → (Y.mutate k).y j = Y.y j * (Y.y k / (Y.y k + 1)) ^ Y.B k j) ∧
      (Y.B k j ≤ 0 → (Y.mutate k).y j = Y.y j * (1 / (Y.y k + 1)) ^ Y.B k j) ∧
      (Y.mutate k).y k = (Y.y k)⁻¹ := by
  simp only [YSeed.mutate, if_neg h, if_pos, mul_assoc]
  refine ⟨fun hb => ?_, fun hb => ?_, trivial⟩
  · rw [max_eq_left hb, div_zpow, zpow_neg, div_eq_mul_inv]
  · rw [max_eq_right hb, zpow_zero, one_mul, one_div, inv_zpow, zpow_neg]

/-- The Y-seed of a labelled seed mutates with the seed. -/
theorem ofSeed_mutate [Fintype ι] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    (S : SemifieldSeed P F ι) (k : ι) : ofSeed (S.mutate k) = (ofSeed S).mutate k :=
  rfl

/-- Mutation at `k` of the negative of a matrix. -/
theorem matrixMutation_neg (B : Matrix ι ι ℤ) (k : ι) :
    matrixMutation id (-B) k = -matrixMutation id B k := by
  ext i j
  simp only [matrixMutation, Matrix.of_apply, Matrix.neg_apply, id_eq, abs_neg]
  split_ifs
  · rfl
  · rw [show |B i k| * -B k j + -B i k * |B k j| = -(|B i k| * B k j + B i k * |B k j|) by ring,
      Int.neg_ediv_of_dvd (two_dvd_exchangeTerm _ _)]
    ring

/-- A matrix mutated twice in one direction comes back. -/
theorem matrixMutation_matrixMutation (B : Matrix ι ι ℤ) (k : ι) :
    matrixMutation id (matrixMutation id B k) k = B := by
  ext i j
  simp only [matrixMutation, Matrix.of_apply, id_eq, true_or, or_true, if_true, abs_neg]
  by_cases h : i = k ∨ j = k
  · simp [h]
  · simp only [h, if_false]
    rw [show |B i k| * -B k j + -B i k * |B k j| = -(|B i k| * B k j + B i k * |B k j|) by ring,
      Int.neg_ediv_of_dvd (two_dvd_exchangeTerm _ _)]
    ring

/-- A Y-seed mutated twice in one direction comes back. -/
theorem mutate_mutate (Y : YSeed P ι) (k : ι) : (Y.mutate k).mutate k = Y := by
  refine YSeed.ext ?_ (matrixMutation_matrixMutation _ _)
  funext j
  rcases eq_or_ne j k with rfl | hj
  · simp [YSeed.mutate]
  · have hB : (Y.mutate k).B k j = -Y.B k j := by simp [YSeed.mutate, matrixMutation]
    have hk : (Y.mutate k).y k = (Y.y k)⁻¹ := by simp [YSeed.mutate]
    rcases le_total 0 (Y.B k j) with hb | hb
    · rw [(mutate_y (Y.mutate k) hj).2.1 (by omega), (mutate_y Y hj).1 hb, hB, hk, inv_add_one,
        mul_assoc]
      simp [mul_comm, div_eq_mul_inv, mul_left_comm, mul_zpow]
    · rw [(mutate_y (Y.mutate k) hj).1 (by omega), (mutate_y Y hj).2.1 hb, hB, hk, inv_add_one,
        mul_assoc]
      simp [mul_comm, div_eq_mul_inv]

end Mutation

section Opposite

variable {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]

/-- The normalized coefficients `p⁺ = y / (y ⊕ 1)` and `p⁻ = 1 / (y ⊕ 1)` of a seed are those of
the opposite seed in the other order. -/
theorem oppositeSeed_coefficients (S : SemifieldSeed P F ι) (j : ι) :
    (oppositeSeed S).y j / ((oppositeSeed S).y j + 1) = 1 / (S.y j + 1) ∧
      1 / ((oppositeSeed S).y j + 1) = S.y j / (S.y j + 1) := by
  have h : (oppositeSeed S).y j = (S.y j)⁻¹ := rfl
  constructor <;> rw [h, inv_add_one] <;> simp [div_eq_mul_inv]

/-- Passing to the opposite seed twice gives the seed back. -/
theorem oppositeSeed_oppositeSeed (S : SemifieldSeed P F ι) : oppositeSeed (oppositeSeed S) = S :=
  SemifieldSeed.ext rfl (funext fun _ => inv_inv _) (neg_neg _)

variable [Fintype ι] [DecidableEq ι]

/-- Opposite seeds have the same exchange relations, so passing to the opposite seed commutes with
mutation. -/
theorem oppositeSeed_mutate (S : SemifieldSeed P F ι) (k : ι) :
    oppositeSeed (S.mutate k) = (oppositeSeed S).mutate k := by
  have h2 : ∀ p : P, (SemifieldSeed.coeff p : F) ≠ 0 := fun p =>
    ((Group.isUnit _).map SemifieldSeed.coeff).ne_zero
  have hy : ∀ j, (oppositeSeed S).y j = (S.y j)⁻¹ := fun _ => rfl
  have hB : ∀ i j, (oppositeSeed S).B i j = -S.B i j := fun _ _ => rfl
  have he : S.exchangeVariable k = (oppositeSeed S).exchangeVariable k := by
    have hx := S.algebraicIndependent.ne_zero k
    have hx' : (oppositeSeed S).x = S.x := rfl
    simp only [SemifieldSeed.exchangeVariable, hy, hB, hx', neg_neg, inv_add_one, map_mul, map_inv]
    field_simp [h2]
    ring
  refine SemifieldSeed.ext (congrArg (Function.update S.x k) he) (funext fun j => ?_)
    (matrixMutation_neg S.B k).symm
  have hm : (oppositeSeed (S.mutate k)).y j = ((ofSeed S).mutate k |>.y j)⁻¹ := rfl
  have hm' : ((oppositeSeed S).mutate k).y j = ((ofSeed (oppositeSeed S)).mutate k).y j := rfl
  have hb' : (ofSeed (oppositeSeed S)).B k j = -(ofSeed S).B k j := rfl
  have hk : ∀ j, (ofSeed (oppositeSeed S)).y j = ((ofSeed S).y j)⁻¹ := fun _ => rfl
  rw [hm, hm']
  rcases eq_or_ne j k with rfl | hj
  · simp [YSeed.mutate, hk]
  · rcases le_total 0 ((ofSeed S).B k j) with hb | hb
    · rw [(mutate_y (ofSeed (oppositeSeed S)) hj).2.1 (by omega), (mutate_y (ofSeed S) hj).1 hb,
        hb', hk, hk, inv_add_one]
      simp [mul_comm, div_eq_mul_inv, mul_zpow]
    · rw [(mutate_y (ofSeed (oppositeSeed S)) hj).1 (by omega), (mutate_y (ofSeed S) hj).2.1 hb,
        hb', hk, hk, inv_add_one]
      simp [mul_comm, div_eq_mul_inv, mul_left_comm]

/-- The cluster algebras of a seed and of its opposite have the same cluster variables. -/
theorem clusterVariables_oppositeSeed (S : SemifieldSeed P F ι) :
    (oppositeSeed S).clusterVariables = S.clusterVariables := by
  have h1 : ∀ S T : SemifieldSeed P F ι, S.Reachable T →
      (oppositeSeed S).Reachable (oppositeSeed T) := by
    intro S T h
    induction h with
    | refl => exact .refl
    | tail _ hs ih =>
      obtain ⟨k, rfl⟩ := hs
      exact ih.tail ⟨k, oppositeSeed_mutate _ k⟩
  have h3 : ∀ S : SemifieldSeed P F ι, S.clusterVariables ⊆ (oppositeSeed S).clusterVariables := by
    intro S z hz
    obtain ⟨T, hT, hz⟩ := Set.mem_iUnion₂.1 hz
    exact Set.mem_iUnion₂.2 ⟨oppositeSeed T, h1 S T hT, hz⟩
  refine Set.Subset.antisymm ?_ (h3 S)
  simpa only [oppositeSeed_oppositeSeed] using h3 (oppositeSeed S)

end Opposite

section ExchangePattern

variable {I : Type*} [DecidableEq I]

/-- The two ends of an edge of the tree. -/
theorem step_step (i : I) (t : RegularTree I) : (t.step i).step i = t := by
  apply Subtype.ext
  obtain ⟨_ | ⟨j, _ | ⟨k, w⟩⟩, h⟩ := t
  · simp [RegularTree.step]
  · by_cases hj : j = i <;> simp [RegularTree.step, hj]
  · by_cases hj : j = i
    · have hk : k ≠ i := fun e => (List.isChain_cons_cons.1 h).1 (hj.trans e.symm)
      simp [RegularTree.step, hj, hk]
    · simp [RegularTree.step, hj]

/-- The involution of exchange patterns, which exchanges the monomials at the two ends of every
edge, is the passage to the opposite seed: if the coefficients of a seed are the ratios of the
coefficients of the monomials at a vertex, and its exchange matrix is the difference of their
exponents, then the opposite seed belongs in this way to the other pattern. -/
theorem oppositeSeed_flipFamily {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    (S : SemifieldSeed P F I) (M : RegularTree I → I → ExchangeMonomial P I) (t : RegularTree I)
    (hy : ∀ j, S.y j = (M t j).coeff / (M (t.step j) j).coeff)
    (hB : ∀ i j, S.B i j = (M t j).exp i - (M (t.step j) j).exp i) :
    (∀ j, (oppositeSeed S).y j = (flipFamily M t j).coeff / (flipFamily M (t.step j) j).coeff) ∧
      ∀ i j, (oppositeSeed S).B i j =
        (flipFamily M t j).exp i - (flipFamily M (t.step j) j).exp i := by
  refine ⟨fun j => ?_, fun i j => ?_⟩
  · simp [oppositeSeed, hy, flipFamily, step_step]
  · simp [oppositeSeed, hB, flipFamily, step_step]

end ExchangePattern

section Tropical

/-- The exponents of the coefficients of a Y-seed in a tropical semifield, as a matrix with one row
for each generator. -/
def coefficientMatrix {κ : Type*} (Y : YSeed (TropicalSemifield κ) ι) : Matrix κ ι ℤ :=
  Matrix.of fun i j => Tropical.untrop (Y.y j i)

/-- In geometric type the exchange matrix and the exponents of the coefficients together mutate as
one matrix. -/
theorem fromRows_mutate [DecidableEq ι] {κ : Type*} [DecidableEq κ]
    (Y : YSeed (TropicalSemifield κ) ι) (k : ι) :
    Matrix.fromRows (Y.mutate k).B (coefficientMatrix (Y.mutate k)) =
      matrixMutation Sum.inl (Matrix.fromRows Y.B (coefficientMatrix Y)) k := by
  ext i j
  rcases i with i | i
  · simp [YSeed.mutate, matrixMutation]
  · rcases eq_or_ne j k with rfl | hj
    · simp [YSeed.mutate, matrixMutation, coefficientMatrix]
    · simp only [YSeed.mutate, matrixMutation, coefficientMatrix, Matrix.fromRows_apply_inr,
        Matrix.fromRows_apply_inl, Matrix.of_apply, reduceCtorEq, hj, or_self, if_false,
        Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply, Tropical.untrop_mul,
        Tropical.untrop_zpow, Tropical.untrop_add, Tropical.untrop_one, smul_eq_mul]
      generalize Y.B k j = b
      generalize Tropical.untrop (Y.y k i) = c
      rw [add_assoc]
      congr 1
      rcases le_total 0 c with hc | hc <;> rcases le_total 0 b with hb | hb
      · rw [max_eq_left hb, min_eq_right hc, abs_of_nonneg hc, abs_of_nonneg hb,
          show c * b + c * b = 2 * (c * b) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
        ring
      · rw [max_eq_right hb, min_eq_right hc, abs_of_nonneg hc, abs_of_nonpos hb]
        simp
      · rw [max_eq_left hb, min_eq_left hc, abs_of_nonpos hc, abs_of_nonneg hb]
        simp
      · rw [max_eq_right hb, min_eq_left hc, abs_of_nonpos hc, abs_of_nonpos hb,
          show -c * b + c * -b = 2 * (-(c * b)) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
        ring

end Tropical

section Values

/-- The exchange matrix of type `A₂` and its negative. -/
theorem isSkewSymmetrizable_A2 :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizable ∧
      (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizable := by
  constructor <;>
    exact ⟨fun _ => 1, fun _ => one_pos, fun i j => by fin_cases i <;> fin_cases j <;> simp⟩

/-- The Y-seed of type `A₂` with coefficients `a` and `b`. -/
def typeA2 (a b : P) : YSeed P (Fin 2) :=
  ⟨![a, b], !![0, 1; -1, 0], isSkewSymmetrizable_A2.1⟩

/-- The Y-seed of type `A₂` with the other sign of the exchange matrix. -/
def typeA2' (a b : P) : YSeed P (Fin 2) :=
  ⟨![a, b], !![0, -1; 1, 0], isSkewSymmetrizable_A2.2⟩

/-- Mutation at the second label. -/
theorem typeA2_mutate (a b : P) : (typeA2 a b).mutate 1 = typeA2' (a * (b + 1)) b⁻¹ := by
  refine YSeed.ext (funext fun i => ?_) (Matrix.ext fun i j => ?_)
  · fin_cases i <;> simp [YSeed.mutate, typeA2, typeA2']
  · fin_cases i <;> fin_cases j <;> simp [YSeed.mutate, matrixMutation, typeA2, typeA2']

/-- Mutation at the first label. -/
theorem typeA2'_mutate (a b : P) : (typeA2' a b).mutate 0 = typeA2 a⁻¹ (b * (a + 1)) := by
  refine YSeed.ext (funext fun i => ?_) (Matrix.ext fun i j => ?_)
  · fin_cases i <;> simp [YSeed.mutate, typeA2, typeA2']
  · fin_cases i <;> fin_cases j <;> simp [YSeed.mutate, matrixMutation, typeA2, typeA2']

/-- The five-term periodicity of type `A₂`: five mutations, at the two labels in turn, exchange the
coefficients. -/
theorem typeA2_periodic (a b : P) :
    (((((typeA2 a b).mutate 1).mutate 0).mutate 1).mutate 0).mutate 1 = typeA2' b a := by
  have hd : ∀ u v w : P, u * (v + w) = u * v + u * w := fun u v w => by
    rw [mul_comm, CoefficientSemifield.add_mul, mul_comm v, mul_comm w]
  have h1 : b⁻¹ * (a * (b + 1) + 1) + 1 = b⁻¹ * ((a + 1) * (b + 1)) := by
    rw [CoefficientSemifield.add_mul, one_mul, ← inv_mul_cancel b, ← hd]
    simp only [inv_mul_cancel, add_assoc, add_comm b]
  have h2 : (a * (b + 1))⁻¹ * (b⁻¹ * ((a + 1) * (b + 1))) = (a + 1) * (a * b)⁻¹ :=
    Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
  have h3 : (a + 1) * (a * b)⁻¹ + 1 = (a * (b + 1) + 1) * (a * b)⁻¹ := by
    calc (a + 1) * (a * b)⁻¹ + 1 = (a + 1) * (a * b)⁻¹ + a * b * (a * b)⁻¹ := by
          rw [mul_inv_cancel]
      _ = (a * (b + 1) + 1) * (a * b)⁻¹ := by
          rw [← CoefficientSemifield.add_mul, hd, mul_one]
          congr 1
          ac_rfl
  have h4 : (b⁻¹ * (a * (b + 1) + 1))⁻¹ * ((a * (b + 1) + 1) * (a * b)⁻¹) = a⁻¹ :=
    Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
  have h5 : ((a + 1) * (a * b)⁻¹)⁻¹ * (a⁻¹ + 1) = b := by
    rw [inv_add_one]
    exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
  rw [typeA2_mutate, typeA2'_mutate, typeA2_mutate, h1, h2, typeA2'_mutate, h3, h4,
    typeA2_mutate, h5, inv_inv]

end Values

end Published.Cluster.YSeedTest
