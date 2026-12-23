/-
Tests for the universal R-matrix of `U_q(sl_(n+1))` in the completed tensor square.
-/
import Canon.Lemmas.StatementNotions.ClusterRealisation.CartanConjugation
import Canon.Lemmas.StatementNotions.ClusterRealisation.CompletedFactorisation
import Canon.Lemmas.StatementNotions.ClusterRealisation.CoproductIdentity
import Canon.Lemmas.StatementNotions.ClusterRealisation.MonomialCoefficients
import Canon.StatementNotions.ClusterRealisation.LogExtension.Sanity
import Canon.StatementNotions.ClusterRealisation.UniversalRMatrix
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.MatrixAlgebra

/-!
# Tests: the universal R-matrix in the completed tensor square

The universal R-matrix is invertible and carries the coproduct `Δ` of `D_q(𝔟)` to the opposite one,
`R Δ(x) = Δᵒᵖ(x) R`: the Cartan factor carries `Δ` to maps between the two that the quasi R-matrix
intertwines.  For `n = 1` both R-matrices are given in closed form, and in the natural
representation the universal one, followed by the flip, is an explicit solution of the braid
relation.  For `n = 2` the three roots stand in the normal ordering, and the image of the quasi
R-matrix in the completion of `D_n ⊗ D_n` is the same formal sum of monomials as
`QuantumGroup.ClusterRealisation.quasiRMatrix`.  `D_n ⊗ D_n` is contained in its
extension by logarithms, which act on it as the Cartan elements do, and the tensor square in its
completion; the embedding in `D_n` and the flip respect these maps.  Conjugation by the image of the
Cartan factor is `QuantumGroup.ClusterRealisation.adCartan`, and conjugation by that of the quasi
R-matrix is given on monomials.
-/

namespace StatementNotions.ClusterRealisation.UniversalRMatrixSanity

open QuantumGroup QuantumGroup.ClusterRealisation Matrix TensorProduct LogExtensionSanity
  QuasiRFactorisation Skein Cluster
open FurtherTheory.ClusterRealisation (rescaledEmbedding rescaledEmbedding_values)
open scoped Kronecker

section Cartan

variable (k : Type*) [Field k] (q : kˣ) {n : ℕ}

/-- The Cartan factor without rounding: the exponent is an integer at all points of the root
lattice, the value of the invariant form. -/
theorem cartanR_eq : cartanR k q n = HahnSeries.single 0 (LogExtension.ofFun q _ _ fun h =>
    ((q ^ (CartanMatrix.A n *ᵥ h.1 ⬝ᵥ h.2) : kˣ) : k)) := by
  simp only [cartanR, sum_inverseCartan, Int.floor_intCast, HahnSeries.C_apply]

/-- The tensor square in its completion: the degree of a generator in the first factor is the height
of its weight, that of a generator in the second factor is minus this height. -/
theorem ofTensorSquare_gen (a : BorelDouble.Gen n) :
    (ofTensorSquare k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ 1) =
        HahnSeries.single (genHeight a) (LogExtension.of q _ _
          (BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ 1)) ∧
      ofTensorSquare k q n (1 ⊗ₜ BorelDouble.mk k q n (FreeAlgebra.ι k a)) =
        HahnSeries.single (-genHeight a) (LogExtension.of q _ _
          (1 ⊗ₜ BorelDouble.mk k q n (FreeAlgebra.ι k a)))) ∧
      ∀ b, ofTensorSquare k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ
          BorelDouble.mk k q n (FreeAlgebra.ι k b)) =
        HahnSeries.single (genHeight a - genHeight b) (LogExtension.of q _ _
          (BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ BorelDouble.mk k q n (FreeAlgebra.ι k b))) :=
  ⟨⟨ofTensorSquare_gen_tmul_one a, ofTensorSquare_one_tmul_gen a⟩, fun b =>
    (ofTensorSquare_gen_tmul_gen a b).trans (congrArg _ (by simp [← map_mul]))⟩

/-- The Cartan factor multiplies the generators by the `K`s in the other factor:
`𝒦 (E j ⊗ 1) = (E j ⊗ K' j) 𝒦`, `𝒦 (K j ⊗ E j) = (1 ⊗ E j) 𝒦`, `𝒦 (F j ⊗ K' j) = (F j ⊗ 1) 𝒦` and
`𝒦 (1 ⊗ F j) = (K j ⊗ F j) 𝒦`. -/
theorem cartanR_mul_gen (j : Fin n) :
    (cartanR k q n * ofTensorSquare k q n (BorelDouble.E k q n j ⊗ₜ 1) =
      ofTensorSquare k q n (BorelDouble.E k q n j ⊗ₜ BorelDouble.K' k q n j) * cartanR k q n ∧
    cartanR k q n * ofTensorSquare k q n (BorelDouble.K k q n j ⊗ₜ BorelDouble.E k q n j) =
      ofTensorSquare k q n (1 ⊗ₜ BorelDouble.E k q n j) * cartanR k q n) ∧
    cartanR k q n * ofTensorSquare k q n (BorelDouble.F k q n j ⊗ₜ BorelDouble.K' k q n j) =
      ofTensorSquare k q n (BorelDouble.F k q n j ⊗ₜ 1) * cartanR k q n ∧
    cartanR k q n * ofTensorSquare k q n (1 ⊗ₜ BorelDouble.F k q n j) =
      ofTensorSquare k q n (BorelDouble.K k q n j ⊗ₜ BorelDouble.F k q n j) * cartanR k q n := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ofFun_cartanFunction_mul_gen k q j
  have hc : ∀ (d : ℤ) {x y}, LogExtension.ofFun q _ _ (cartanFunction q) *
        LogExtension.of q (leftK k q n) (rightK k q n) x = LogExtension.of q _ _ y *
          LogExtension.ofFun q _ _ (cartanFunction q) →
      cartanR k q n * HahnSeries.single d (LogExtension.of q _ _ x) =
        HahnSeries.single d (LogExtension.of q _ _ y) * cartanR k q n := fun d x y h => by
    rw [cartanR_eq, HahnSeries.single_mul_single, HahnSeries.single_mul_single, add_comm]
    exact congrArg _ h
  have hl := fun a => (ofTensorSquare_gen k q (n := n) a).1.1
  have hr := fun a => (ofTensorSquare_gen k q (n := n) a).1.2
  have hg := fun a => (ofTensorSquare_gen k q (n := n) a).2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact ((congrArg _ (hl (.E j))).trans (hc 1 h1)).trans
      (congrArg (· * _) (hg (.E j) (.K' j)).symm)
  · exact ((congrArg _ (hg (.K j) (.E j))).trans (hc (-1) h2)).trans
      (congrArg (· * _) (hr (.E j)).symm)
  · exact ((congrArg _ (hg (.F j) (.K' j))).trans (hc (-1) h3)).trans
      (congrArg (· * _) (hl (.F j)).symm)
  · exact ((congrArg _ (hr (.F j))).trans (hc 1 h4)).trans
      (congrArg (· * _) (hg (.K j) (.F j)).symm)

/-- The coproduct of a generator. -/
theorem comul_gen (a : BorelDouble.Gen n) :
    BorelDouble.comul k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a)) =
      BorelDouble.comulGen k q n a :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ a)

/-- The Cartan factor carries the coproducts of `E j` and `F j` to the elements that the quasi
R-matrix carries to the opposite coproducts, and it commutes with those of `K j` and `K' j`. -/
theorem cartanR_mul_comul (j : Fin n) :
    (cartanR k q n * ofTensorSquare k q n (BorelDouble.comul k q n (BorelDouble.E k q n j)) =
      ofTensorSquare k q n (1 ⊗ₜ BorelDouble.E k q n j +
        BorelDouble.E k q n j ⊗ₜ BorelDouble.K' k q n j) * cartanR k q n ∧
    cartanR k q n * ofTensorSquare k q n (BorelDouble.comul k q n (BorelDouble.F k q n j)) =
      ofTensorSquare k q n (BorelDouble.F k q n j ⊗ₜ 1 +
        BorelDouble.K k q n j ⊗ₜ BorelDouble.F k q n j) * cartanR k q n) ∧
    Commute (cartanR k q n)
      (ofTensorSquare k q n (BorelDouble.comul k q n (BorelDouble.K k q n j))) ∧
    Commute (cartanR k q n)
      (ofTensorSquare k q n (BorelDouble.comul k q n (BorelDouble.K' k q n j))) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := cartanR_mul_gen k q j
  have hc : ∀ {x} (d : ℤ), HasWeight q (leftK k q n) (rightK k q n) 0 x →
      Commute (cartanR k q n) (HahnSeries.single d (LogExtension.of q _ _ x)) := fun d hx => by
    rw [cartanR, HahnSeries.C_apply, Commute, SemiconjBy, HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, add_comm]
    refine congrArg _ ((ofFun_mul_of hx _).trans ?_)
    simp only [add_zero]
  have h (a : BorelDouble.Gen n)
      (hK : ∀ i, Commute (BorelDouble.K k q n i) (BorelDouble.mk k q n (FreeAlgebra.ι k a)))
      (hK' : ∀ i, Commute (BorelDouble.K' k q n i) (BorelDouble.mk k q n (FreeAlgebra.ι k a))) :
      Commute (cartanR k q n) (ofTensorSquare k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ
        BorelDouble.mk k q n (FreeAlgebra.ι k a))) := by
    rw [(ofTensorSquare_gen k q a).2]
    exact hc _ ⟨fun i => by simp [(hK i).eq], fun i => by simp [(hK' i).eq]⟩
  have rel {a b : BorelDouble.Gen n} (h : BorelDouble.Rel k q n
      (FreeAlgebra.ι k a * FreeAlgebra.ι k b) (FreeAlgebra.ι k b * FreeAlgebra.ι k a)) :
      Commute (BorelDouble.mk k q n (FreeAlgebra.ι k a))
        (BorelDouble.mk k q n (FreeAlgebra.ι k b)) :=
    (map_mul _ _ _).symm.trans ((BorelDouble.mk_rel k q n h).trans (map_mul _ _ _))
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [BorelDouble.E, comul_gen, BorelDouble.comulGen, add_comm, map_add, map_add, mul_add, h1, h2,
      ← add_mul]
    rfl
  · rw [BorelDouble.F, comul_gen, BorelDouble.comulGen, map_add, map_add, mul_add, h3, h4,
      ← add_mul]
    rfl
  · rw [BorelDouble.K, comul_gen]
    exact h _ (fun i => rel (.K_K i j)) fun i => (rel (.K_K' j i)).symm
  · rw [BorelDouble.K', comul_gen]
    exact h _ (fun i => rel (.K_K' i j)) fun i => rel (.K'_K' i j)

end Cartan

section Quasi

variable (k : Type*) [Field k] (q : kˣ) {n : ℕ}

/-- For `n = 1` the quasi R-matrix is the series
`∑ d, q ^ d / ((1 - q²) ⋯ (1 - q ^ (2 d))) E ^ d ⊗ F ^ d`, the term of `d` in the degree `2 d`. -/
theorem quasiR_one (hq : ∀ j : ℕ, 0 < j → (q : k) ^ j ≠ 1) (d : ℕ) :
    (quasiR k q 1).coeff (2 * d) =
      (∏ l ∈ Finset.range d, (q : k) / (1 - (q : k) ^ (2 * (l + 1)))) •
        LogExtension.of q (leftK k q 1) (rightK k q 1)
          ((BorelDouble.E k q 1 0 ^ d) ⊗ₜ (BorelDouble.F k q 1 0 ^ d)) := by
  have hq' : IsGeneric (q : k) := ⟨q.ne_zero, fun m hm => hq _ (by omega)⟩
  have h0 : ((List.finRange 1).filter fun l => (0 : Fin 1) < l ∧ l ≤ 0) = [] := by decide
  have hc : ∀ d : ℕ, NoncommutativeDilog.dilogCoeff (q : k) d =
      (-1) ^ d * ∏ l ∈ Finset.range d, (q : k) / (1 - (q : k) ^ (2 * (l + 1))) := fun d => by
    rw [← dilogCoeff_eq _ hq'.pow_ne_one, dilogCoeff, neg_pow, mul_div_assoc,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  rw [quasiR_eq_ofPowerSeries k q 1 hq', show (2 * d : ℤ) = ((2 * d : ℕ) : ℤ) by push_cast; rfl,
    HahnSeries.ofPowerSeries_apply_coeff, rootSeries, show normalOrdering 1 = [(0, 0)] from rfl,
    List.map_singleton, List.prod_singleton, NoncommutativeDilog.coeff_dilog_monomial _ (by simp)]
  simp only [intervalRootVectorE, intervalRootVectorF, h0, List.map_nil, List.foldl_nil]
  rw [if_pos (by simp), show 2 * d / (2 * ((0 : Fin 1).val - (0 : Fin 1).val + 1)) = d by simp, hc,
    ← neg_one_smul k (leftFactor k q 1 _ * _), smul_pow, smul_smul, mul_right_comm, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul, (commute_factors k q 1 _ _).mul_pow, ← map_pow,
    ← map_pow]
  simp [← map_mul]

/-- For `n = 1` the quasi R-matrix has no terms of other degrees. -/
theorem coeff_quasiR_one_eq_zero (hq : ∀ j : ℕ, 0 < j → (q : k) ^ j ≠ 1) {m : ℤ}
    (hm : ∀ d : ℕ, m ≠ 2 * d) : (quasiR k q 1).coeff m = 0 := by
  have hq' : IsGeneric (q : k) := ⟨q.ne_zero, fun m hm => hq _ (by omega)⟩
  rw [quasiR_eq_ofPowerSeries k q 1 hq']
  by_cases h0 : 0 ≤ m
  · lift m to ℕ using h0
    rw [HahnSeries.ofPowerSeries_apply_coeff, rootSeries, show normalOrdering 1 = [(0, 0)] from rfl,
      List.map_singleton, List.prod_singleton, NoncommutativeDilog.coeff_dilog_monomial _ (by simp)]
    refine if_neg fun h => ?_
    obtain ⟨d, hd⟩ : 2 ∣ m := by simpa using h
    exact hm d (by rw [hd]; push_cast; rfl)
  · rw [HahnSeries.ofPowerSeries_apply]
    exact HahnSeries.embDomain_of_notMem_range fun ⟨d, hd⟩ => h0 (hd ▸ Int.natCast_nonneg d)

/-- For `n = 2` the three roots stand in the normal ordering, with the root vectors of p.10. -/
theorem quasiR_two :
    let E := BorelDouble.E k q 2
    let F := BorelDouble.F k q 2
    quasiR k q 2 = quantumDilog q (ofTensorSquare k q 2 (-(E 0 ⊗ₜ F 0))) *
      quantumDilog q (ofTensorSquare k q 2
        (-((((q : k) - (q⁻¹ : kˣ))⁻¹ • (E 0 * E 1 - (q : k) • (E 1 * E 0))) ⊗ₜ
          (((q : k) - (q⁻¹ : kˣ))⁻¹ • (F 1 * F 0 - ((q⁻¹ : kˣ) : k) • (F 0 * F 1)))))) *
      quantumDilog q (ofTensorSquare k q 2 (-(E 1 ⊗ₜ F 1))) := by
  intro E F
  have h0 : ((List.finRange 2).filter fun l => (0 : Fin 2) < l ∧ l ≤ 0) = [] := by decide
  have h1 : ((List.finRange 2).filter fun l => (0 : Fin 2) < l ∧ l ≤ 1) = [1] := by decide
  have h2 : ((List.finRange 2).filter fun l => (1 : Fin 2) < l ∧ l ≤ 1) = [] := by decide
  rw [quasiR, show normalOrdering 2 = [(0, 0), (0, 1), (1, 1)] from rfl]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    intervalRootVectorE, intervalRootVectorF, h0, h1, h2, List.foldl_cons, List.foldl_nil,
    ← mul_assoc, E, F]

end Quasi

section Universal

variable (k : Type*) [Field k] (q : kˣ) {n : ℕ}

/-- **The universal R-matrix of `U_q(sl_2)`** is
`∑ d, q ^ d / ((1 - q²) ⋯ (1 - q ^ (2 d))) (E ^ d ⊗ F ^ d) q ^ (2 H ⊗ H')`. -/
theorem universalR_one (hq : ∀ j : ℕ, 0 < j → (q : k) ^ j ≠ 1) (d : ℕ) :
    (universalR k q 1).coeff (2 * d) =
      (∏ l ∈ Finset.range d, (q : k) / (1 - (q : k) ^ (2 * (l + 1)))) •
        (LogExtension.of q _ _ ((BorelDouble.E k q 1 0 ^ d) ⊗ₜ (BorelDouble.F k q 1 0 ^ d)) *
          LogExtension.ofFun q _ _ fun h => ((q ^ (2 * h.1 0 * h.2 0) : kˣ) : k)) := by
  have h (h : (Fin 1 → ℤ) × (Fin 1 → ℤ)) : CartanMatrix.A 1 *ᵥ h.1 ⬝ᵥ h.2 = 2 * h.1 0 * h.2 0 := by
    simp [mulVec, dotProduct, CartanMatrix.A]
  rw [universalR, cartanR_eq, HahnSeries.coeff_mul_single, sub_zero, quasiR_one k q hq,
    smul_mul_assoc]
  simp only [h]

/-- The quasi R-matrix commutes with the coproducts of `K j` and `K' j`. -/
theorem quasiR_mul_comul (j : Fin n) :
    Commute (quasiR k q n)
        (ofTensorSquare k q n (BorelDouble.comul k q n (BorelDouble.K k q n j))) ∧
      Commute (quasiR k q n)
        (ofTensorSquare k q n (BorelDouble.comul k q n (BorelDouble.K' k q n j))) := by
  have rel {a b} (h : BorelDouble.Rel k q n a b) := BorelDouble.mk_rel k q n h
  constructor
  · rw [BorelDouble.K, comul_gen]
    exact (commute_quasiR (c := fun l => q ^ CartanMatrix.A n j l)
      (fun l => by simpa only [BorelDouble.E, map_mul, map_smul] using rel (.K_E j l)) fun l => by
        simpa only [BorelDouble.F, map_mul, map_smul, zpow_neg] using rel (.K_F j l)).symm
  · rw [BorelDouble.K', comul_gen]
    exact (commute_quasiR (c := fun l => q ^ (-CartanMatrix.A n j l))
      (fun l => by simpa only [BorelDouble.E, map_mul, map_smul] using rel (.K'_E j l)) fun l => by
        simpa only [BorelDouble.F, map_mul, map_smul, zpow_neg, inv_inv] using rel (.K'_F j l)).symm

variable {k q}

/-- **The defining property of the quasi R-matrix**: it carries `1 ⊗ E j + E j ⊗ K' j` to
`1 ⊗ E j + E j ⊗ K j` and `F j ⊗ 1 + K j ⊗ F j` to `F j ⊗ 1 + K' j ⊗ F j`. -/
theorem quasiR_mul_gen (hq : ∀ j : ℕ, 0 < j → (q : k) ^ j ≠ 1) (j : Fin n) :
    quasiR k q n * ofTensorSquare k q n (1 ⊗ₜ BorelDouble.E k q n j +
          BorelDouble.E k q n j ⊗ₜ BorelDouble.K' k q n j) =
        ofTensorSquare k q n (1 ⊗ₜ BorelDouble.E k q n j +
          BorelDouble.E k q n j ⊗ₜ BorelDouble.K k q n j) * quasiR k q n ∧
      quasiR k q n * ofTensorSquare k q n (BorelDouble.F k q n j ⊗ₜ 1 +
          BorelDouble.K k q n j ⊗ₜ BorelDouble.F k q n j) =
        ofTensorSquare k q n (BorelDouble.F k q n j ⊗ₜ 1 +
          BorelDouble.K' k q n j ⊗ₜ BorelDouble.F k q n j) * quasiR k q n :=
  have hq' : IsGeneric (q : k) := ⟨q.ne_zero, fun m hm => hq _ (by omega)⟩
  ⟨quasiR_mul_E hq' j, quasiR_mul_F hq' j⟩

/-- **The defining property of the universal R-matrix**: it carries the coproduct `Δ` of `D_q(𝔟)` to
the opposite one, `R Δ(x) = Δᵒᵖ(x) R`. -/
theorem universalR_mul_comul (hq : ∀ j : ℕ, 0 < j → (q : k) ^ j ≠ 1) (x : BorelDouble k q n) :
    universalR k q n * ofTensorSquare k q n (BorelDouble.comul k q n x) =
      ofTensorSquare k q n (Algebra.TensorProduct.comm k _ _ (BorelDouble.comul k q n x)) *
        universalR k q n := by
  have hq' : IsGeneric (q : k) := ⟨q.ne_zero, fun m hm => hq _ (by omega)⟩
  have hinv : ∀ {x y : BorelDouble k q n}, x * y = 1 → y * x = 1 →
      universalR k q n * ofTensorSquare k q n (BorelDouble.comul k q n x) =
        ofTensorSquare k q n (Algebra.TensorProduct.comm k _ _ (BorelDouble.comul k q n x)) *
          universalR k q n →
      universalR k q n * ofTensorSquare k q n (BorelDouble.comul k q n y) =
        ofTensorSquare k q n (Algebra.TensorProduct.comm k _ _ (BorelDouble.comul k q n y)) *
          universalR k q n := by
    intro x y hxy hyx h
    have h1 : ofTensorSquare k q n (BorelDouble.comul k q n x) *
        ofTensorSquare k q n (BorelDouble.comul k q n y) = 1 := by
      rw [← map_mul, ← map_mul, hxy, map_one, map_one]
    have h2 :
        ofTensorSquare k q n (Algebra.TensorProduct.comm k _ _ (BorelDouble.comul k q n y)) *
          ofTensorSquare k q n (Algebra.TensorProduct.comm k _ _ (BorelDouble.comul k q n x)) =
        1 := by
      rw [← map_mul, ← map_mul, ← map_mul, hyx, map_one, map_one, map_one]
    rw [← one_mul (universalR k q n * _), ← h2, mul_assoc, ← mul_assoc _ (universalR k q n), ← h,
      mul_assoc, h1, mul_one]
  have rel {a b : BorelDouble.Gen n}
      (h : BorelDouble.Rel k q n (FreeAlgebra.ι k a * FreeAlgebra.ι k b) 1) :
      BorelDouble.mk k q n (FreeAlgebra.ι k a) * BorelDouble.mk k q n (FreeAlgebra.ι k b) = 1 :=
    (map_mul _ _ _).symm.trans ((BorelDouble.mk_rel k q n h).trans (map_one _))
  have hK (a : BorelDouble.Gen n) (ha : BorelDouble.comulGen k q n a =
      BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ BorelDouble.mk k q n (FreeAlgebra.ι k a))
      (h : Commute (cartanR k q n) (ofTensorSquare k q n
        (BorelDouble.comul k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a)))))
      (h' : Commute (quasiR k q n) (ofTensorSquare k q n
        (BorelDouble.comul k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a))))) :
      universalR k q n * ofTensorSquare k q n
          (BorelDouble.comul k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a))) =
        ofTensorSquare k q n (Algebra.TensorProduct.comm k _ _
          (BorelDouble.comul k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a)))) *
          universalR k q n := by
    refine (h'.mul_left h).eq.trans ?_
    rw [comul_gen, ha, Algebra.TensorProduct.comm_tmul]
    rfl
  obtain ⟨x, rfl⟩ : ∃ y, BorelDouble.mk k q n y = x := RingQuot.mkAlgHom_surjective k _ x
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    simp only [AlgHom.commutes, AlgEquiv.commutes]
    exact (Algebra.commutes c _).symm
  | grade1 a =>
    cases a with
    | E j =>
      have h : Algebra.TensorProduct.comm k _ _ (BorelDouble.comul k q n (BorelDouble.E k q n j)) =
          1 ⊗ₜ BorelDouble.E k q n j + BorelDouble.E k q n j ⊗ₜ BorelDouble.K k q n j := by
        rw [BorelDouble.E, comul_gen]
        simp [BorelDouble.comulGen, BorelDouble.E]
      refine Eq.trans ?_ (congrArg (ofTensorSquare k q n · * _) h.symm)
      rw [universalR, mul_assoc]
      refine (congrArg _ (cartanR_mul_comul k q j).1.1).trans ?_
      rw [← mul_assoc, quasiR_mul_E hq', mul_assoc]
    | F j =>
      have h : Algebra.TensorProduct.comm k _ _ (BorelDouble.comul k q n (BorelDouble.F k q n j)) =
          BorelDouble.F k q n j ⊗ₜ 1 + BorelDouble.K' k q n j ⊗ₜ BorelDouble.F k q n j := by
        rw [BorelDouble.F, comul_gen]
        simp [BorelDouble.comulGen, BorelDouble.F, add_comm]
      refine Eq.trans ?_ (congrArg (ofTensorSquare k q n · * _) h.symm)
      rw [universalR, mul_assoc]
      refine (congrArg _ (cartanR_mul_comul k q j).1.2).trans ?_
      rw [← mul_assoc, quasiR_mul_F hq', mul_assoc]
    | K j => exact hK (.K j) rfl (cartanR_mul_comul k q j).2.1 (quasiR_mul_comul k q j).1
    | Kinv j =>
      exact hinv (rel (.K_Kinv j)) (rel (.Kinv_K j))
        (hK (.K j) rfl (cartanR_mul_comul k q j).2.1 (quasiR_mul_comul k q j).1)
    | K' j => exact hK (.K' j) rfl (cartanR_mul_comul k q j).2.2 (quasiR_mul_comul k q j).2
    | K'inv j =>
      exact hinv (rel (.K'_K'inv j)) (rel (.K'inv_K' j))
        (hK (.K' j) rfl (cartanR_mul_comul k q j).2.2 (quasiR_mul_comul k q j).2)
  | mul x y hx hy =>
    simp only [map_mul]
    rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
  | add x y hx hy =>
    simp only [map_add]
    rw [mul_add, hx, hy, add_mul]

/-- The universal R-matrix is invertible, so that conjugation by it carries `Δ` to `Δᵒᵖ`. -/
theorem isUnit_universalR (hq : ∀ j : ℕ, 0 < j → (q : k) ^ j ≠ 1) :
    IsUnit (universalR k q n) := by
  have hq' : IsGeneric (q : k) := ⟨q.ne_zero, fun m hm => hq _ (by omega)⟩
  refine IsUnit.mul ?_ ?_
  · rw [quasiR_eq_ofPowerSeries k q n hq']
    refine (isUnit_of_constantCoeff_eq_one ?_).map (HahnSeries.ofPowerSeries ℤ _)
    rw [rootSeries, map_list_prod, List.map_map]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    exact NoncommutativeDilog.constantCoeff_dilog _
  · exact IsUnit.map HahnSeries.C (IsUnit.map (LogExtension.ofFun q _ _)
      (Pi.isUnit_iff.2 fun h => Units.isUnit _))

end Universal

section Natural

variable {k : Type*} [Field k] (q : kˣ) {n : ℕ}

/-- **Modules with weights in the root lattice are modules over the extension**: an action by
matrices for which the `K i` and `K' i` are diagonal, with the values `w a` of the logarithms at the
basis vector `a`, extends to the functions of the logarithms. -/
theorem exists_diagonal {A ι : Type*} [Ring A] [Algebra k A] [Fintype ι] [DecidableEq ι]
    {K K' : Fin n → A} (hq : ∀ j : ℕ, 0 < j → (q : k) ^ j ≠ 1) (T : A →ₐ[k] Matrix ι ι k)
    (w : ι → (Fin n → ℤ) × (Fin n → ℤ))
    (hK : ∀ i, T (K i) = diagonal fun a => ((q ^ (CartanMatrix.A n *ᵥ (w a).1) i : kˣ) : k))
    (hK' : ∀ i, T (K' i) = diagonal fun a => ((q ^ (CartanMatrix.A n *ᵥ (w a).2) i : kˣ) : k)) :
    ∃ φ : LogExtension q K K' →ₐ[k] Matrix ι ι k,
      (∀ x, φ (LogExtension.of q K K' x) = T x) ∧
        ∀ f, φ (LogExtension.ofFun q K K' f) = diagonal fun a => f (w a) := by
  have hinj : Function.Injective (q ^ · : ℤ → kˣ) := injective_zpow_iff_not_isOfFinOrder.2 fun h =>
    have ⟨j, hj, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    hq j hj (by rw [← Units.val_pow_eq_pow_val, h, Units.val_one])
  have hz {X : k} (hX : X ≠ 0) {a b c : ℤ}
      (h : ((q ^ a : kˣ) : k) * X = ((q ^ b : kˣ) : k) * (X * ((q ^ c : kˣ) : k))) : a = c + b := by
    rw [mul_left_comm, mul_comm, ← Units.val_mul, ← zpow_add] at h
    exact (hinj (Units.ext (mul_left_cancel₀ hX h))).trans (add_comm _ _)
  obtain ⟨φ, ⟨h1, h2⟩, -⟩ := existsUnique_lift (q := q) (K := K) (K' := K') T
    ((diagonalAlgHom k).comp (AlgHom.pi fun a => Pi.evalAlgHom k _ (w a))) hK hK'
    fun f x w' h h' => by
      ext a b
      show (diagonal (fun a => f (w a)) * T x) a b = (T x * diagonal fun a => f (w a + w')) a b
      rw [diagonal_mul, mul_diagonal]
      by_cases hx : T x a b = 0
      · rw [hx, mul_zero, zero_mul]
      · have e : w a = w b + w' := by
          refine Prod.ext (eq_of_mulVec_eq (funext fun i => ?_))
            (eq_of_mulVec_eq (funext fun i => ?_))
          · have h3 := congrFun (congrFun (congrArg T (h i)) a) b
            rw [map_smul, map_mul, map_mul, hK, diagonal_mul, Matrix.smul_apply, mul_diagonal] at h3
            rw [Prod.fst_add, mulVec_add]
            exact hz hx h3
          · have h3 := congrFun (congrFun (congrArg T (h' i)) a) b
            rw [map_smul, map_mul, map_mul, hK', diagonal_mul, Matrix.smul_apply,
              mul_diagonal] at h3
            rw [Prod.snd_add, mulVec_add]
            exact hz hx h3
        rw [e, mul_comm]
  exact ⟨φ, DFunLike.congr_fun h1, DFunLike.congr_fun h2⟩

/-- The values of the generators of `D_q(𝔟)` for `n = 1` in the natural representation on `k²`. -/
def naturalGen : BorelDouble.Gen 1 → Matrix (Fin 2) (Fin 2) k
  | .E _ => !![0, (q : k) - (q⁻¹ : kˣ); 0, 0]
  | .F _ => !![0, 0; (q : k) ^ 2 - 1, 0]
  | .K _ => !![(q : k) ^ 2, 0; 0, 1]
  | .Kinv _ => !![((q ^ 2)⁻¹ : kˣ), 0; 0, 1]
  | .K' _ => !![1, 0; 0, (q : k) ^ 2]
  | .K'inv _ => !![1, 0; 0, ((q ^ 2)⁻¹ : kˣ)]

/-- The natural representation of `D_q(𝔟)` for `n = 1`. -/
theorem exists_natural : ∃ ρ : BorelDouble k q 1 →ₐ[k] Matrix (Fin 2) (Fin 2) k,
    ∀ a, ρ (BorelDouble.mk k q 1 (FreeAlgebra.ι k a)) = naturalGen q a := by
  have hA (i j : Fin 1) : CartanMatrix.A 1 i j = 2 := by
    simp [Subsingleton.elim i j, CartanMatrix.A]
  have h : ∀ ⦃a b⦄, BorelDouble.Rel k q 1 a b →
      FreeAlgebra.lift k (naturalGen q) a = FreeAlgebra.lift k (naturalGen q) b := by
    intro a b h
    cases h
    case E_F_ne i j hij => exact absurd (Subsingleton.elim i j) hij
    case serre_E i j hij => simp [hA] at hij
    case serre_F i j hij => simp [hA] at hij
    case comm_E i j hij => simp [hA] at hij
    case comm_F i j hij => simp [hA] at hij
    all_goals simp only [map_mul, map_sub, map_smul, map_one, FreeAlgebra.lift_ι_apply, hA]
    all_goals ext i j
    all_goals fin_cases i <;> fin_cases j
    all_goals simp [naturalGen, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp
    all_goals ring
  exact ⟨RingQuot.liftAlgHom k ⟨_, h⟩, fun a =>
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ h _).trans (FreeAlgebra.lift_ι_apply _ a)⟩

/-- The matrix on `k² ⊗ k²` that fixes `e₀ ⊗ e₀` and `e₁ ⊗ e₁` and takes `e₀ ⊗ e₁` to `q² e₁ ⊗ e₀`
and `e₁ ⊗ e₀` to `e₀ ⊗ e₁ + (1 - q²) e₁ ⊗ e₀`. -/
def naturalBraiding : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k := of fun i j =>
  if i = (1, 0) then (if j = (0, 1) then (q : k) ^ 2 else if j = (1, 0) then 1 - (q : k) ^ 2 else 0)
  else if j = i.swap then 1 else 0

/-- It satisfies the braid relation. -/
theorem naturalBraiding_braid :
    let B := (naturalBraiding q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
    let B' := (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ naturalBraiding q
    B * B' * B = B' * B * B' := by
  intro B B'
  have h (f : Fin 2 × Fin 2 → k) (i) : ∑ j, naturalBraiding q i j * f j =
      if i = (1, 0) then (q : k) ^ 2 * f (0, 1) + (1 - (q : k) ^ 2) * f (1, 0) else f i.swap := by
    by_cases hi : i = (1, 0)
    · simp [naturalBraiding, hi, Fintype.sum_prod_type]
    · simp [naturalBraiding, hi]
  have h1 (M : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) k) (a b c j) :
      (B * M) (a, b, c) j = if (a, b) = (1, 0) then
        (q : k) ^ 2 * M (0, 1, c) j + (1 - (q : k) ^ 2) * M (1, 0, c) j else M (b, a, c) j := by
    refine Eq.trans ?_ (h (fun i => M (i.1, i.2, c) j) (a, b))
    simp [mul_apply, B, Fintype.sum_prod_type, one_apply]
  have h2 (M : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) k) (a b c j) :
      (B' * M) (a, b, c) j = if (b, c) = (1, 0) then
        (q : k) ^ 2 * M (a, 0, 1) j + (1 - (q : k) ^ 2) * M (a, 1, 0) j else M (a, c, b) j := by
    refine Eq.trans ?_ (h (fun i => M (a, i) j) (b, c))
    simp [mul_apply, B', Fintype.sum_prod_type, one_apply]
  rw [← mul_one (B * _ * _), ← mul_one (B' * _ * _)]
  ext ⟨a, b, c⟩ j
  simp only [mul_assoc, h1, h2]
  generalize (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) k) = M
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;> ring

/-- **The braiding of the natural representation.** For `n = 1` the double `D_q(𝔟)` acts on `k²`,
and its tensor square with the logarithms on `k² ⊗ k²`. There the universal R-matrix has terms of
the degrees `0` and `2` alone, and followed by the flip it is an explicit solution of the braid
relation. -/
theorem exists_universalR_eq_naturalBraiding (hq : ∀ j : ℕ, 0 < j → (q : k) ^ j ≠ 1) :
    ∃ (ρ : BorelDouble k q 1 →ₐ[k] Matrix (Fin 2) (Fin 2) k)
      (φ : LogExtension q (leftK k q 1) (rightK k q 1) →ₐ[k]
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k),
      (∀ a, ρ (BorelDouble.mk k q 1 (FreeAlgebra.ι k a)) = naturalGen q a) ∧
        (∀ x y, φ (LogExtension.of q _ _ (x ⊗ₜ y)) = ρ x ⊗ₖ ρ y) ∧
        (∀ d, d ≠ 0 → d ≠ 2 → φ ((universalR k q 1).coeff d) = 0) ∧
        let B := (φ ((universalR k q 1).coeff 0 + (universalR k q 1).coeff 2)).submatrix
          Prod.swap id
        let B₁ := (B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
        let B₂ := (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ B
        B = naturalBraiding q ∧ B₁ * B₂ * B₁ = B₂ * B₁ * B₂ := by
  have hA (i j : Fin 1) : CartanMatrix.A 1 i j = 2 := by
    simp [Subsingleton.elim i j, CartanMatrix.A]
  have h0 : 1 - (q : k) ^ 2 ≠ 0 := sub_ne_zero.2 (hq 2 two_pos).symm
  obtain ⟨ρ, hρ⟩ := exists_natural q
  let T := (kroneckerAlgEquiv (Fin 2) (Fin 2) k).toAlgHom.comp (Algebra.TensorProduct.map ρ ρ)
  have hT (x y) : T (x ⊗ₜ y) = ρ x ⊗ₖ ρ y := rfl
  obtain ⟨φ, h1, h2⟩ := exists_diagonal (K := leftK k q 1) (K' := rightK k q 1) q hq T
    (fun i => (fun _ => 1 - i.1, fun _ => i.2)) (fun l => by
      ext ⟨i, i'⟩ ⟨j, j'⟩
      rw [hT, map_one, BorelDouble.K, hρ]
      fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
      simp [naturalGen, hA, mulVec, dotProduct]) (fun l => by
      ext ⟨i, i'⟩ ⟨j, j'⟩
      rw [hT, map_one, BorelDouble.K', hρ]
      fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
      simp [naturalGen, hA, mulVec, dotProduct])
  have hE : ρ (BorelDouble.E k q 1 0) ^ 2 = 0 := by
    rw [BorelDouble.E, hρ, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [naturalGen]
  have hB : (φ ((universalR k q 1).coeff 0 + (universalR k q 1).coeff 2)).submatrix Prod.swap id =
      naturalBraiding q := by
    have h4 := universalR_one k q hq 0
    have h5 := universalR_one k q hq 1
    rw [Nat.cast_zero, mul_zero] at h4
    rw [Nat.cast_one, mul_one] at h5
    rw [h4, h5, map_add, map_smul, map_smul, map_mul, map_mul, h1, h1, h2]
    ext ⟨i, i'⟩ ⟨j, j'⟩
    rw [submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, mul_diagonal,
      mul_diagonal, hT, hT, pow_zero, pow_zero, pow_one, pow_one, map_one, BorelDouble.E,
      BorelDouble.F, hρ, hρ]
    simp only [Prod.swap_prod_mk, id_eq]
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
    simp [naturalGen, naturalBraiding]
    field_simp
    ring
  refine ⟨ρ, φ, hρ, fun x y => by rw [h1, hT], fun d hd hd' => ?_, hB, hB ▸ naturalBraiding_braid q⟩
  by_cases h : ∃ m : ℕ, d = 2 * m
  · obtain ⟨m, rfl⟩ := h
    have hm : 2 ≤ m := by omega
    rw [universalR_one k q hq, map_smul, map_mul, h1, hT, map_pow, pow_eq_zero_of_le hm hE,
      zero_kronecker, zero_mul, smul_zero]
  · rw [universalR, cartanR_eq, HahnSeries.coeff_mul_single, sub_zero,
      coeff_quasiR_one_eq_zero k q hq fun m hm => h ⟨m, hm⟩, zero_mul, map_zero]

end Natural

section Torus

variable {k : Type*} [Field k] {v : kˣ} {n : ℕ}

/-- The square of a `v` that is no root of unity. -/
theorem isGeneric_sq (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) : IsGeneric ((v : k) ^ 2) :=
  ⟨pow_ne_zero 2 v.ne_zero, fun m hm => by rw [← pow_mul]; exact hv _ (by omega)⟩

/-- The adjoined logarithms are those of the Cartan elements, the monomials of whole paths in the
two factors: `K i ⊗ 1 = q ^ H i` and `1 ⊗ K' i = q ^ H' i`. -/
theorem ofDoubleTorus_K (z : kˣ) (i : Fin n) :
    ofDoubleTorus v z (firstFactor v (imageK v i)) = LogExtension.ofFun (v ^ 2) _ _
        (fun h => (((v ^ 2) ^ (CartanMatrix.A n *ᵥ h.1) i : kˣ) : k)) ∧
      ofDoubleTorus v z (secondFactor v (imageK' v i)) = LogExtension.ofFun (v ^ 2) _ _
        (fun h => (((v ^ 2) ^ (CartanMatrix.A n *ᵥ h.2) i : kˣ) : k)) := by
  obtain ⟨-, -, hK, hK'⟩ := rescaledEmbedding_values v z i
  constructor
  · rw [← hK, ← tensorEmbedding_tmul_one]
    exact of_K i
  · rw [← hK', ← tensorEmbedding_one_tmul]
    exact of_K' i

/-- **`D_n ⊗ D_n` is contained in its extension** by the logarithms of the images of the `K i ⊗ 1`
and `1 ⊗ K' i`. -/
theorem ofDoubleTorus_injective (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (z : kˣ) :
    Function.Injective (ofDoubleTorus (n := n) v z) :=
  (injective_image hv z).1.1

/-- At `q = 1` it is not: there the Cartan elements become `1`. -/
theorem ofDoubleTorus_not_injective (z : kˣ) :
    ¬ Function.Injective (ofDoubleTorus (n := 1) 1 z) := fun h => by
  have h1 : ofDoubleTorus 1 z (firstFactor 1 (imageK 1 (0 : Fin 1))) = 1 := by
    rw [(ofDoubleTorus_K z 0).1]
    simp only [one_pow, one_zpow]
    exact map_one _
  have h2 := h (h1.trans (map_one _).symm)
  rw [FurtherTheory.ClusterRealisation.firstFactor_imageK, ← QuantumTorus.e_zero] at h2
  exact absurd (congrFun (QuantumTorus.e_injective h2) (.inl (pathVertex false 0 0)))
    (by decide)

/-- An algebra map keeps weights. -/
theorem HasWeight.map {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] {q : kˣ}
    {K K' : Fin n → A} {w : (Fin n → ℤ) × (Fin n → ℤ)} {x : A} (h : HasWeight q K K' w x)
    (φ : A →ₐ[k] B) : HasWeight q (φ ∘ K) (φ ∘ K') w (φ x) :=
  ⟨fun i => by rw [Function.comp_apply, ← map_mul, h.1, map_smul, map_mul],
    fun i => by rw [Function.comp_apply, ← map_mul, h.2, map_smul, map_mul]⟩

/-- The logarithms act on the images of the generators as the Cartan elements of `sl_(n+1)` do:
`[H i, E j ⊗ 1] = a i j E j ⊗ 1` and `[H i, F j ⊗ 1] = -a i j F j ⊗ 1`. -/
theorem commutator_ofDoubleTorus (z : kˣ) (i j : Fin n) :
    let φ := tensorEmbedding (n := n) v (rescaledEmbedding v z).1
    let H := LogExtension.ofFun (v ^ 2) _ _ fun h => (((CartanMatrix.A n *ᵥ h.1) i : ℤ) : k)
    let E := ofDoubleTorus v z (φ (BorelDouble.E k _ n j ⊗ₜ 1))
    let F := ofDoubleTorus v z (φ (BorelDouble.F k _ n j ⊗ₜ 1))
    H * E - E * H = ((CartanMatrix.A n i j : ℤ) : k) • E ∧
      H * F - F * H = -((CartanMatrix.A n i j : ℤ) : k) • F := by
  have h : (CartanMatrix.A n *ᵥ Pi.single j 1) i = CartanMatrix.A n i j := by
    rw [mulVec_single_one]
    rfl
  have h' : (CartanMatrix.A n *ᵥ -Pi.single j 1) i = -CartanMatrix.A n i j := by
    rw [mulVec_neg, Pi.neg_apply, h]
  intro φ H E F
  obtain ⟨hE, -, hF, -⟩ := hasWeight_gen k (v ^ 2) n j
  refine ⟨(commutator_logarithm (HasWeight.map hE φ) i).trans ?_,
    (commutator_logarithm (HasWeight.map hF φ) i).trans ?_⟩
  · exact congrArg (fun m : ℤ => (m : k) • E) h
  · exact (congrArg (fun m : ℤ => (m : k) • F) h').trans (by rw [Int.cast_neg])

/-- The flipped completion contains `D_n ⊗ D_n` too: `P(P(x))` is the image of `x` there. -/
theorem seriesMap_flip_ofDoubleTorus (z : kˣ) (d : ℤ) (x : DoubleTorus k v n) :
    LogExtension.seriesMap (flip v) (HahnSeries.single d (ofDoubleTorus v z (flip v x))) =
      HahnSeries.single d (LogExtension.of (v ^ 2) _ _ x) :=
  (hahnSeriesMap_single _ _ _).trans (congrArg _ ((LogExtension.map_of _ _).trans
    (congrArg _ (QuantumGroup.ClusterRealisation.UniversalRMatrixSanity.flip_flip v x))))

end Torus

section Image

variable {k : Type*} [Field k] {v : kˣ} {n : ℕ}

/-- An element that moves the monomials as the Cartan factor does conjugates by `adCartan`. -/
theorem mul_eq_adCartan_mul {B : Type*} [Ring B] [Algebra k B] (T : DoubleTorus k v n →ₐ[k] B)
    {c : B}
    (h : ∀ a, c * T (QuantumTorus.e v _ a) = T (QuantumTorus.e v _ (cartanShift a)) * c)
    (y : DoubleTorus k v n) : c * T y = T (adCartan v y) * c := by
  refine LinearMap.congr_fun (f := (LinearMap.mulLeft k c).comp T.toLinearMap)
    (g := ((LinearMap.mulRight k c).comp T.toLinearMap).comp (adCartan v))
    ((QuantumTorus.basis v (quiverForm (doubleMatrix n))).ext fun a => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, adCartan, Module.Basis.constr_basis,
    QuantumTorus.basis_apply]
  exact h a

end Image

section Embedding

variable {k : Type*} [Field k] {v : kˣ} {n : ℕ}

/-- The values of an embedding rescaled by `z` on the generators. -/
theorem rescaledEmbedding_gen (z : kˣ) (i : Fin n) :
    (rescaledEmbedding v z).1 (BorelDouble.E k (v ^ 2) n i) = (z : k) • pathImage v false i ∧
      (rescaledEmbedding v z).1 (BorelDouble.F k (v ^ 2) n i) =
        (-((z⁻¹ : kˣ) : k)) • pathImage v true i.rev ∧
      (rescaledEmbedding v z).1 (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      (rescaledEmbedding v z).1 (BorelDouble.K' k (v ^ 2) n i) = imageK' v i := by
  have h := rescaledEmbedding_values v z i.rev
  rw [Fin.rev_rev] at h
  exact ⟨(rescaledEmbedding_values v z i).1, h.2.1, (rescaledEmbedding_values v z i).2.2⟩

/-- The tensor square of the embedding in `D_n` respects the completions: for generators `x` and `y`
the image of `x ⊗ y` stands in the degree of `x ⊗ y`. -/
theorem seriesMap_tensorEmbedding (z : kˣ) (a b : BorelDouble.Gen n) :
    let x := BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k a) ⊗ₜ[k]
      BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k b)
    LogExtension.seriesMap (tensorEmbedding v (rescaledEmbedding v z).1)
        (ofTensorSquare k (v ^ 2) n x) =
      HahnSeries.single (genHeight a - genHeight b)
        (ofDoubleTorus v z (tensorEmbedding v (rescaledEmbedding v z).1 x)) :=
  (congrArg _ ((ofTensorSquare_gen k (v ^ 2) a).2 b)).trans ((hahnSeriesMap_single _ _ _).trans
    (congrArg _ (LogExtension.map_of _ _)))

/-- Nothing is lost in the completion of the tensor square. -/
theorem ofTensorSquare_injective (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    Function.Injective (ofTensorSquare k (v ^ 2) n) := fun x y h => by
  have h' := congrArg (LogExtension.seriesMap (tensorEmbedding v (rescaledEmbedding v 1).1)) h
  rw [seriesMap_ofTensorSquare (rescaledEmbedding_gen 1),
    seriesMap_ofTensorSquare (rescaledEmbedding_gen 1)] at h'
  exact UniversalRMatrixSanity.tensorEmbedding_injective v _
    (FurtherTheory.ClusterRealisation.rescaledEmbedding_injective_of_generic v 1 hv)
    (torusToHahn_injective (HahnSeries.ext (funext fun i =>
      ofDoubleTorus_injective hv 1 (congrArg (HahnSeries.coeff · i) h'))))

/-- The quasi R-matrix is that of `QuantumGroup.ClusterRealisation.quasiRMatrix`: both are the same
formal sum of monomials `c a X ^ a`, there in the order of total degrees and here in that of the
heights of weights. -/
theorem quasiR_eq_quasiRMatrix (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (z : kˣ) :
    ∃ c : (DiscVertex n ⊕ DiscVertex n → ℤ) → k,
      (∀ d, (quasiRMatrix v).coeff d =
        ∑ᶠ (a) (_ : totalDegree n a = d), c a • QuantumTorus.e v _ a) ∧
      ∀ d, (LogExtension.seriesMap (tensorEmbedding v (rescaledEmbedding v z).1)
          (quasiR k (v ^ 2) n)).coeff d =
        LogExtension.of (v ^ 2) _ _
          (∑ᶠ (a) (_ : weightHeight n a = d), c a • QuantumTorus.e v _ a) := by
  have hq := isGeneric_sq hv
  have hcd : (z : k) * -((z⁻¹ : kˣ) : k) = -1 := by simp
  have hold : quasiRMatrix (n := n) v = ((pairExponents n).map
      (hahnDilog v (quiverForm (doubleMatrix n)) (totalDegree n))).prod := by
    rw [quasiRMatrix_image_eq_prod hq]
    exact congrArg List.prod (List.map_congr_left fun c hc =>
      dilogSeries_toCompletion_e hq (totalDegree_pairExponents_pos hc))
  have hnew := seriesMap_quasiR (n := n) (rescaledEmbedding_gen (v := v) z)
  rw [rootVectorProduct_eq_prod isPositiveGrading_weightHeight hq hcd fun i =>
    ⟨(rescaledEmbedding_gen z i).1, (rescaledEmbedding_gen z i).2.1⟩] at hnew
  have hφ : ∀ c ∈ pairExponents n, 0 < totalDegree n c :=
    fun c hc => totalDegree_pairExponents_pos hc
  have hψ : ∀ c ∈ pairExponents n, 0 < weightHeight n c := fun c hc => by
    simp only [pairExponents, List.mem_flatMap, List.mem_map, List.mem_range'_1] at hc
    obtain ⟨p, hp, j, hj, rfl⟩ := hc
    exact isPositiveGrading_weightHeight.pair_pos _ _ (by omega) (mem_pathWord.1 hp)
  refine ⟨fun a => coordinate a ((quasiRMatrix v).coeff (totalDegree n a)), fun d => ?_,
    fun d => ?_⟩
  · rw [hold]
    exact coeff_eq_finsum (fun a => (coordinate_prod_hahnDilog hφ hψ a).1) d
  · rw [hnew, hold]
    refine congrArg (LogExtension.of (v ^ 2) _ _)
      ((coeff_eq_finsum (fun a => (coordinate_prod_hahnDilog hψ hφ a).1) d).trans ?_)
    exact finsum_congr fun a => finsum_congr fun _ => by
      rw [(coordinate_prod_hahnDilog hψ hφ a).2]

/-- Conjugation by the image of the Cartan factor is `QuantumGroup.ClusterRealisation.adCartan` on
`D_n ⊗ D_n`, in every degree. -/
theorem cartanR_mul_ofDoubleTorus (z : kˣ) (d : ℤ) (y : DoubleTorus k v n) :
    let 𝒦 := LogExtension.seriesMap (tensorEmbedding v (rescaledEmbedding v z).1)
      (cartanR k (v ^ 2) n)
    𝒦 * HahnSeries.single d (ofDoubleTorus v z y) =
      HahnSeries.single d (ofDoubleTorus v z (adCartan v y)) * 𝒦 := by
  have hc : LogExtension.seriesMap (tensorEmbedding v (rescaledEmbedding v z).1)
      (cartanR k (v ^ 2) n) = HahnSeries.single 0 (LogExtension.ofFun (v ^ 2) _ _
        fun h => (((v ^ 2) ^ (CartanMatrix.A n *ᵥ h.1 ⬝ᵥ h.2) : kˣ) : k)) := by
    rw [cartanR_eq]
    exact (hahnSeriesMap_single _ _ _).trans (congrArg _ (map_values _ 0 _).2)
  intro 𝒦
  simp only [𝒦, hc, HahnSeries.single_mul_single, zero_add, add_zero]
  exact congrArg _ (mul_eq_adCartan_mul (ofDoubleTorus v z)
    (ofFun_cartan_mul_e (fun i => (tensorEmbedding_K z i).1.1)
      fun i => (tensorEmbedding_K z i).1.2) y)

/-- An element `y` with `x c y = s c y x c` passes the product of the quantum dilogarithms of the
`x c` and multiplies their arguments by the `s c`. -/
theorem prod_quantumDilog_mul_single {A ι : Type*} [Ring A] [Algebra k A] (q : kˣ) {x : ι → A}
    {s : ι → k} {y : A} (h : ∀ c, x c * y = s c • (y * x c)) (d e : ℤ) (l : List ι) :
    (l.map fun c => quantumDilog q (HahnSeries.single d (x c))).prod * HahnSeries.single e y =
      HahnSeries.single e y *
        (l.map fun c => quantumDilog q (HahnSeries.single d (s c • x c))).prod := by
  have h0 (c : ι) : SemiconjBy (HahnSeries.single e y) (HahnSeries.single d (s c • x c))
      (HahnSeries.single d (x c)) := by
    rw [SemiconjBy, HahnSeries.single_mul_single, HahnSeries.single_mul_single, h, mul_smul_comm,
      add_comm]
  have h1 (c : ι) : SemiconjBy (HahnSeries.single e y)
      (quantumDilog q (HahnSeries.single d (s c • x c)))
      (quantumDilog q (HahnSeries.single d (x c))) := by
    ext i
    rw [HahnSeries.coeff_mul_single, HahnSeries.coeff_single_mul]
    show y * (if _ then _ else _) = (if _ then _ else _) * y
    split_ifs
    · rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := congrArg (HahnSeries.coeff · i) ((h0 c).pow_right j)
      simp only [HahnSeries.coeff_mul_single, HahnSeries.coeff_single_mul] at hj
      rw [smul_mul_assoc, mul_smul_comm, hj]
    · rw [zero_mul, mul_zero]
  induction l with
  | nil => simp
  | cons c l hl => exact ((h1 c).mul_right hl.symm).symm

/-- **Conjugation by the image of the quasi R-matrix on `D_n ⊗ D_n`.** The image is a product of
quantum dilogarithms `Ψ^q(X ^ c)`, and a monomial `X ^ a` that passes it multiplies the `X ^ c` by
the powers of `q` with which they commute with it. -/
theorem quasiR_mul_ofDoubleTorus (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (z : kˣ) (d : ℤ)
    (a : DiscVertex n ⊕ DiscVertex n → ℤ) :
    let R := LogExtension.seriesMap (tensorEmbedding v (rescaledEmbedding v z).1)
      (quasiR k (v ^ 2) n)
    let X := fun c => ofDoubleTorus v z (QuantumTorus.e v _ c)
    R = ((pairExponents n).map fun c => quantumDilog (v ^ 2) (HahnSeries.single 2 (X c))).prod ∧
      R * HahnSeries.single d (X a) = HahnSeries.single d (X a) *
        ((pairExponents n).map fun c => quantumDilog (v ^ 2) (HahnSeries.single 2
          ((((v ^ 2) ^ quiverForm (doubleMatrix n) c a : kˣ) : k) • X c))).prod := by
  intro R X
  have hq := isGeneric_sq hv
  have hR : R = ((pairExponents n).map fun c =>
      quantumDilog (v ^ 2) (HahnSeries.single 2 (X c))).prod := by
    have hd : ∀ c ∈ pairExponents n, weightHeight n c = 2 := fun c hc => by
      obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
      rw [List.mem_range'_1] at hj
      exact weightHeight_pair _ _ (by omega) (mem_pathWord.1 hp)
    refine (seriesMap_quasiR (rescaledEmbedding_gen z)).trans ?_
    rw [rootVectorProduct_eq_prod isPositiveGrading_weightHeight hq (by simp) fun i =>
      ⟨(rescaledEmbedding_gen z i).1, (rescaledEmbedding_gen z i).2.1⟩]
    refine Eq.trans (congrArg _ (congrArg List.prod (List.map_congr_left fun c hc => ?_)))
      (hahnSeriesMap_prod_dilogSeries (φ := weightHeight n) fun c hc => ?_)
    · exact (dilogSeries_torusToHahn_e hq ((hd c hc).symm ▸ two_pos)).symm
    · rw [torusToHahn_e, hahnMono, hd c hc]
  refine ⟨hR, hR ▸ prod_quantumDilog_mul_single _ (fun c => ?_) 2 d _⟩
  have h : QuantumTorus.e v (quiverForm (doubleMatrix n)) c * QuantumTorus.e v _ a =
      (((v ^ 2) ^ quiverForm (doubleMatrix n) c a : kˣ) : k) •
        (QuantumTorus.e v _ a * QuantumTorus.e v _ c) := by
    rw [QuantumTorus.e_mul_e_comm, form_doubleMatrix_swap c a, sub_neg_eq_add, ← two_mul, zpow_mul,
      zpow_ofNat]
  exact (map_mul _ _ _).symm.trans ((congrArg _ h).trans ((map_smul _ _ _).trans
    (congrArg _ (map_mul _ _ _))))

end Embedding

end StatementNotions.ClusterRealisation.UniversalRMatrixSanity
