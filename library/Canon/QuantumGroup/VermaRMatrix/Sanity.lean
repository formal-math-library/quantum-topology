/-
Tests of the quasi-R-matrix, the diagonal part, the R-matrix and the braiding on the tensor square
of a Verma module.
-/
import Canon.QuantumGroup.VermaRMatrix
import Canon.Lemmas.QuantumGroup.VermaTypeAOne
import Canon.Lemmas.QuantumGroup.VermaTypeATwo
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.QuantumGroup.VermaRankOne
import Canon.Lemmas.Verlinde.TypeB2

/-!
# Tests of the R-matrix on the tensor square of a Verma module

* In general: the factors of the quasi-R-matrix on all vectors, its value on `y ⊗ η`, the
  diagonal part on the PBW vectors and on all weight vectors, its symmetry, the R-matrix and the
  braiding on `y ⊗ η` and `η ⊗ y`, the case of a symmetrizer equal to `1`, where nothing is
  rounded, and the field `ℚ(s)`.
* In type `A₁`: the values on the vectors `F^a η ⊗ F^b η`, and the failure of the identities
  that the other order of the factors would give.
* In rank one with any symmetrizer `d`: the quasi-R-matrix and the R-matrix on `η ⊗ F η`, which
  are those of type `A₁` at the parameter `q ^ d`.
* In type `A₂`, for the word `[0, 1, 0]`: the value of the quasi-R-matrix on `η ⊗ F₁ F₀ η`, which
  depends on the order of its three factors, and the failure of the other order.
* The values in types `A₁` and `A₂` once more, with names (`vacOne`, `fVacOne`, `vacTwo`, ...) for
  the vectors `η`, `F η`, `F² η`, `F₁ F₀ η`, ..., so that each statement fits in a few lines.
-/

namespace QuantumGroup

namespace VermaRMatrixSanity

open scoped TensorProduct

open VermaModuleB

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]

section Quasi

variable {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w)
  (x : I → ℤ)

/-- The PBW basis consists of the vectors `f^n η`. -/
theorem pbwBasis_apply (n : Fin w.length → ℕ) :
    pbwBasis hq hw x n =
      Uq.negPBWMonomial k q C w n • vermaVac q (RootDatum.rootLattice C) (C.weight x) :=
  Module.Basis.mk_apply _ _ n

/-- The vector `f^n η` of the PBW basis has the weight `pbwWeight C w x n`. -/
theorem pbwBasis_mem_weightSpace (n : Fin w.length → ℕ) :
    pbwBasis hq hw x n ∈ weightSpace q (RootDatum.rootLattice C)
      (VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) (C.weight (pbwWeight C w x n)) := by
  rw [pbwBasis_apply]
  exact negPBWMonomial_smul_vermaVac_mem_weightSpace hq hw x n

/-- The factor `Θ_r` sends every `y ⊗ z` to the finite sum of the `c_n • (f_r^n y ⊗ e_r^n z)`. -/
theorem quasiRFactor_tmul (r : Fin w.length)
    (y z : VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) :
    (Function.support fun n : ℕ => quasiRCoeff (q ^ C.d (w.get r)) n •
      ((Uq.negRootVector k q C w r ^ n • y) ⊗ₜ[k] (Uq.posRootVector k q C w r ^ n • z))).Finite ∧
    quasiRFactor hq hw x r (y ⊗ₜ[k] z) =
      ∑ᶠ n : ℕ, quasiRCoeff (q ^ C.d (w.get r)) n •
        ((Uq.negRootVector k q C w r ^ n • y) ⊗ₜ[k] (Uq.posRootVector k q C w r ^ n • z)) := by
  obtain ⟨L, hL⟩ := exists_end_tmul_eq_finsum_pow_smul (quasiRCoeff (q ^ C.d (w.get r)))
    (Uq.negRootVector k q C w r) (Uq.posRootVector k q C w r)
    (exists_forall_posRootVector_pow_smul_eq_zero hq hw x r)
  have h : quasiRFactor hq hw x r = L := by
    refine ((pbwBasis hq hw x).tensorProduct (pbwBasis hq hw x)).ext fun p => ?_
    rw [quasiRFactor, Module.Basis.constr_basis, Module.Basis.tensorProduct_apply, (hL _ _).2,
      C.zpow_rootNorm_wordRoot_div_two]
  rw [h]
  exact hL y z

/-- The quasi-R-matrix is the composite `Θ_t ⋯ Θ_1`, the factor of the first letter acting
first, of operators `Θ_r` that send every `y ⊗ z` to the sum of the vectors
`c_n • (f_r^n y ⊗ e_r^n z)`, which has finitely many non-zero terms; here `c_n` is taken at
`q ^ d_i` for the letter `i` of the word at position `r`. -/
theorem quasiRMatrix_eq_prod :
    ∃ Θ : Fin w.length → Module.End k
        (VermaModuleB q (RootDatum.rootLattice C) (C.weight x) ⊗[k]
          VermaModuleB q (RootDatum.rootLattice C) (C.weight x)),
      (∀ (r : Fin w.length) (y z : VermaModuleB q (RootDatum.rootLattice C) (C.weight x)),
        (Function.support fun n : ℕ => quasiRCoeff (q ^ C.d (w.get r)) n •
          ((Uq.negRootVector k q C w r ^ n • y) ⊗ₜ[k]
            (Uq.posRootVector k q C w r ^ n • z))).Finite ∧
        Θ r (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, quasiRCoeff (q ^ C.d (w.get r)) n •
          ((Uq.negRootVector k q C w r ^ n • y) ⊗ₜ[k] (Uq.posRootVector k q C w r ^ n • z))) ∧
      quasiRMatrix hq hw x = (List.ofFn Θ).reverse.prod :=
  ⟨fun r => quasiRFactor hq hw x r, fun r y z => quasiRFactor_tmul hq hw x r y z, rfl⟩

/-- The first coefficient is `c_0 = 1`. -/
theorem quasiRCoeff_zero (p : kˣ) : quasiRCoeff p 0 = 1 := by
  simp [quasiRCoeff, qFactorial_zero]

/-- The quasi-R-matrix fixes the vectors `y ⊗ η`: the positive root vectors kill the canonical
generator `η`, so that only the term `n = 0` of each factor remains. -/
theorem quasiRMatrix_tmul_vermaVac (y : VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) :
    quasiRMatrix hq hw x (y ⊗ₜ[k] vermaVac q (RootDatum.rootLattice C) (C.weight x)) =
      y ⊗ₜ[k] vermaVac q (RootDatum.rootLattice C) (C.weight x) := by
  refine list_prod_apply_eq_self _ _ fun f hf => ?_
  rw [List.mem_reverse, List.mem_ofFn] at hf
  obtain ⟨r, rfl⟩ := hf
  rw [(quasiRFactor_tmul hq hw x r y _).2, finsum_eq_single _ 0 fun n hn => by
    rw [posRootVector_pow_smul_vermaVac hq hw x r hn, TensorProduct.tmul_zero, smul_zero]]
  rw [quasiRCoeff_zero, one_smul, pow_zero, one_smul, pow_zero, one_smul]

end Quasi

section Diagonal

variable (s : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {w : List I}
  (hw : C.IsLongestWord w) (x : I → ℤ)

/-- The diagonal part on the tensor basis of the PBW basis. -/
theorem diagonalPart_pbwBasis_tmul (n m : Fin w.length → ℕ) :
    diagonalPart s hq hw x (pbwBasis hq hw x n ⊗ₜ[k] pbwBasis hq hw x m) =
      ((s ^ (-C.scaledWeightForm (pbwWeight C w x n) (pbwWeight C w x m)) : kˣ) :
          k) •
        (pbwBasis hq hw x n ⊗ₜ[k] pbwBasis hq hw x m) := by
  rw [diagonalPart, ← Module.Basis.tensorProduct_apply, Module.Basis.constr_basis,
    Module.Basis.tensorProduct_apply]

/-- The diagonal part multiplies `f^n η ⊗ f^m η` by the power of `s` of exponent `-N (μ, ν)`,
for the weights `μ = λ - ∑ r, n r • γ_r` and `ν = λ - ∑ r, m r • γ_r`, the form `(·, ·)` of the
datum and the determinant `N` of the Cartan matrix. -/
theorem diagonalPart_negPBWMonomial_tmul (n m : Fin w.length → ℕ) :
    diagonalPart s hq hw x
        ((Uq.negPBWMonomial k (s ^ C.index) C w n •
            vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) ⊗ₜ[k]
          (Uq.negPBWMonomial k (s ^ C.index) C w m •
            vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))) =
      ((s ^ (-C.scaledWeightForm (x - ∑ r, (n r : ℤ) • C.toWeight ⇑(C.wordRoot w r))
          (x - ∑ r, (m r : ℤ) • C.toWeight ⇑(C.wordRoot w r))) : kˣ) : k) •
        ((Uq.negPBWMonomial k (s ^ C.index) C w n •
            vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) ⊗ₜ[k]
          (Uq.negPBWMonomial k (s ^ C.index) C w m •
            vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))) := by
  rw [← pbwBasis_apply hq hw x n, ← pbwBasis_apply hq hw x m, diagonalPart_pbwBasis_tmul]
  rfl

/-- The diagonal part on homogeneous vectors: if `y`, `y'` are weight vectors, of the weights
with coordinates `z`, `z'`, then `D (y ⊗ y') = s ^ (-N (z, z')) • (y ⊗ y')`, with `N (z, z')`
the integer `C.scaledWeightForm z z'`.  In particular `D` does not depend on the PBW basis. -/
theorem diagonalPart_tmul_of_mem_weightSpace {z z' : I → ℤ}
    {y y' : VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)}
    (hy : y ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) (C.weight z))
    (hy' : y' ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) (C.weight z')) :
    diagonalPart s hq hw x (y ⊗ₜ[k] y') =
      ((s ^ (-C.scaledWeightForm z z') : kˣ) : k) • (y ⊗ₜ[k] y') := by
  classical
  have key : ∀ n m : Fin w.length → ℕ, (pbwBasis hq hw x).repr y n ≠ 0 →
      (pbwBasis hq hw x).repr y' m ≠ 0 →
      diagonalPart s hq hw x (pbwBasis hq hw x n ⊗ₜ[k] pbwBasis hq hw x m) =
        ((s ^ (-C.scaledWeightForm z z') : kˣ) : k) •
          (pbwBasis hq hw x n ⊗ₜ[k] pbwBasis hq hw x m) := by
    intro n m hn hm
    rw [diagonalPart_pbwBasis_tmul,
      eq_of_repr_ne_zero_of_mem_weightSpace hq (pbwBasis hq hw x) (pbwWeight C w x)
        (pbwBasis_mem_weightSpace hq hw x) hy hn,
      eq_of_repr_ne_zero_of_mem_weightSpace hq (pbwBasis hq hw x) (pbwWeight C w x)
        (pbwBasis_mem_weightSpace hq hw x) hy' hm]
  have hy1 : y = ∑ n ∈ ((pbwBasis hq hw x).repr y).support,
      (pbwBasis hq hw x).repr y n • pbwBasis hq hw x n := by
    conv_lhs => rw [← (pbwBasis hq hw x).linearCombination_repr y]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have hy2 : y' = ∑ m ∈ ((pbwBasis hq hw x).repr y').support,
      (pbwBasis hq hw x).repr y' m • pbwBasis hq hw x m := by
    conv_lhs => rw [← (pbwBasis hq hw x).linearCombination_repr y']
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have h1 : diagonalPart s hq hw x (y ⊗ₜ[k] y') =
      ∑ n ∈ ((pbwBasis hq hw x).repr y).support, ∑ m ∈ ((pbwBasis hq hw x).repr y').support,
        ((pbwBasis hq hw x).repr y n * (pbwBasis hq hw x).repr y' m) •
          diagonalPart s hq hw x (pbwBasis hq hw x n ⊗ₜ[k] pbwBasis hq hw x m) := by
    conv_lhs => rw [hy1, hy2]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
      TensorProduct.smul_tmul_smul, map_smul]
    rw [Finset.sum_comm]
  have h2 : y ⊗ₜ[k] y' =
      ∑ n ∈ ((pbwBasis hq hw x).repr y).support, ∑ m ∈ ((pbwBasis hq hw x).repr y').support,
        ((pbwBasis hq hw x).repr y n * (pbwBasis hq hw x).repr y' m) •
          (pbwBasis hq hw x n ⊗ₜ[k] pbwBasis hq hw x m) := by
    conv_lhs => rw [hy1, hy2]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
    rw [Finset.sum_comm]
  rw [h1]
  conv_rhs => rw [h2]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [key n m (Finsupp.mem_support_iff.mp hn) (Finsupp.mem_support_iff.mp hm), smul_comm]

/-- The diagonal part multiplies `η ⊗ η` by `s ^ (-N (λ, λ))`, with `N (λ, λ)` the integer
`C.scaledWeightForm x x`. -/
theorem diagonalPart_vermaVac_tmul_vermaVac :
    diagonalPart s hq hw x
        (vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗ₜ[k]
          vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) =
      ((s ^ (-C.scaledWeightForm x x) : kˣ) : k) •
        (vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗ₜ[k]
          vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) :=
  diagonalPart_tmul_of_mem_weightSpace s hq hw x
    (K_smul_vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))
    (K_smul_vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))

/-- The diagonal part and the symmetrizers, for every Cartan datum: a generator `E_i` on the
second factor passes through `D` at the cost of `K_i⁻¹` on the first factor,
`D (y ⊗ E_i y') = (K_i⁻¹ ⊗ E_i) (D (y ⊗ y'))` for weight vectors `y`, `y'`.  As `K_i` multiplies
a vector of weight `μ` by `q ^ (α_i, μ) = q ^ (d_i ⟨μ, α_i^∨⟩)`, the form in `D` is the form
`(α_i, α_j) = d_i a_ij` of the quantum group, with its symmetrizers. -/
theorem diagonalPart_tmul_E_smul (i : I) {z z' : I → ℤ}
    {y y' : VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)}
    (hy : y ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) (C.weight z))
    (hy' : y' ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) (C.weight z')) :
    diagonalPart s hq hw x
        (y ⊗ₜ[k] (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i • y')) =
      ((s ^ (-C.scaledWeightForm z z') : kˣ) : k) •
        ((Uq.K k (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) • y) ⊗ₜ[k]
          (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i • y')) := by
  have hE := Uq.smul_mem_weightSpace_of_mem_gradedPart
    (Uq.E_mem_gradedPart k (s ^ C.index) (RootDatum.rootLattice C) i) hy'
  have hroot : C.toWeight ⇑((RootDatum.rootLattice C).root i) = C.simpleRoot i := by
    rw [← C.toWeight_single]
    congr 1
    funext j
    simp [RootDatum.rootLattice, Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [hroot] at hE
  have hK : (C.weight z) (-Finsupp.single i 1) = -((C.d i : ℤ) * z i) := by
    rw [map_neg, CartanDatum.weight_single, one_mul]
  rw [diagonalPart_tmul_of_mem_weightSpace s hq hw x hy hE, hy (-Finsupp.single i 1), hK,
    ← TensorProduct.smul_tmul', smul_smul, C.scaledWeightForm_add_right,
    C.scaledWeightForm_simpleRoot_right, ← Units.val_mul, ← zpow_mul, ← zpow_add]
  congr 3
  ring

/-- The same for a generator `F_i`: `D (y ⊗ F_i y') = (K_i ⊗ F_i) (D (y ⊗ y'))` for weight
vectors `y`, `y'`, for every Cartan datum. -/
theorem diagonalPart_tmul_F_smul (i : I) {z z' : I → ℤ}
    {y y' : VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)}
    (hy : y ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) (C.weight z))
    (hy' : y' ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) (C.weight z')) :
    diagonalPart s hq hw x
        (y ⊗ₜ[k] (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i • y')) =
      ((s ^ (-C.scaledWeightForm z z') : kˣ) : k) •
        ((Uq.K k (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1) • y) ⊗ₜ[k]
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i • y')) := by
  have hF := Uq.smul_mem_weightSpace_of_mem_gradedPart
    (Uq.F_mem_gradedPart k (s ^ C.index) (RootDatum.rootLattice C) i) hy'
  have hroot : C.toWeight ⇑(-(RootDatum.rootLattice C).root i) = -C.simpleRoot i := by
    rw [Finsupp.coe_neg, CartanDatum.toWeight_neg, ← C.toWeight_single]
    congr 2
    funext j
    simp [RootDatum.rootLattice, Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [hroot] at hF
  have hK : (C.weight z) (Finsupp.single i 1) = (C.d i : ℤ) * z i := by
    rw [CartanDatum.weight_single, one_mul]
  rw [diagonalPart_tmul_of_mem_weightSpace s hq hw x hy hF, hy (Finsupp.single i 1), hK,
    ← TensorProduct.smul_tmul', smul_smul, C.scaledWeightForm_add_right,
    C.scaledWeightForm_neg_right, C.scaledWeightForm_simpleRoot_right, ← Units.val_mul,
    ← zpow_mul, ← zpow_add]
  congr 3
  ring

/-- The pairing of two simple roots in the diagonal part, for every Cartan datum, simple or not:
`D` multiplies `F_i η ⊗ F_j η`, whose factors have the weights `λ - α_i` and `λ - α_j`, by
`s ^ (-N ((λ, λ) - (α_i, λ) - (α_j, λ) + (α_i, α_j)))` with `(α_i, λ) = d_i x_i` and
`(α_i, α_j) = d_j a_ji`: the symmetrized Cartan matrix of the datum, with `(α_i, α_i) = 2 d_i`, and
`(α_i, α_j) = 0` for two simple roots that are not joined. -/
theorem diagonalPart_F_smul_vermaVac_tmul_F_smul_vermaVac (i j : I) :
    diagonalPart s hq hw x
        ((Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i •
            vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) ⊗ₜ[k]
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) j •
            vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))) =
      ((s ^ (-(C.scaledWeightForm x x -
          C.index * (C.d i * x i + C.d j * x j - C.d j * C.cartan j i))) : kˣ) : k) •
        ((Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i •
            vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) ⊗ₜ[k]
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) j •
            vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))) := by
  have hF : ∀ l : I, Uq.F k (s ^ C.index) (RootDatum.rootLattice C) l •
      vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ∈
        weightSpace (s ^ C.index) (RootDatum.rootLattice C)
          (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))
          (C.weight (x + -C.simpleRoot l)) := by
    intro l
    have h := F_smul_mem_weightSpace
      (K_smul_vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) l
    rwa [LatticeDatum.rootLattice_pairing C, ← C.weight_sub, sub_eq_add_neg] at h
  rw [diagonalPart_tmul_of_mem_weightSpace s hq hw x (hF i) (hF j)]
  congr 4
  rw [C.scaledWeightForm_add_left, C.scaledWeightForm_add_right, C.scaledWeightForm_add_right,
    C.scaledWeightForm_neg_left, C.scaledWeightForm_neg_left, C.scaledWeightForm_neg_right,
    C.scaledWeightForm_neg_right, C.scaledWeightForm_simpleRoot_right,
    C.scaledWeightForm_simpleRoot_right, C.scaledWeightForm_comm (C.simpleRoot i) x,
    C.scaledWeightForm_simpleRoot_right, CartanDatum.simpleRoot]
  ring

/-- The form of the diagonal part is the form of the quasi-R-matrix, for every Cartan datum: on
two vectors of the same weight `λ - γ`, with `γ` in the root lattice, the exponent of the diagonal
part is `N (λ, λ) - N (2 (γ, λ) - (γ, γ))`, where `(γ, λ) = ∑ i, γ i * d i * x i` is `C.form γ x`
and `(γ, γ)` is `C.rootNorm γ`, the square length by which the root `γ` enters the parameter
`v_γ = q^((γ, γ)/2)` of the quasi-R-matrix. -/
theorem diagonalPart_tmul_of_mem_weightSpace_sub_toWeight {γ : I → ℤ}
    {y y' : VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)}
    (hy : y ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))
      (C.weight (x - C.toWeight γ)))
    (hy' : y' ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))
      (C.weight (x - C.toWeight γ))) :
    diagonalPart s hq hw x (y ⊗ₜ[k] y') =
      ((s ^ (-(C.scaledWeightForm x x - C.index * (2 * C.form γ x - C.rootNorm γ))) : kˣ) : k) •
        (y ⊗ₜ[k] y') := by
  rw [diagonalPart_tmul_of_mem_weightSpace s hq hw x hy hy', CartanDatum.rootNorm]
  congr 4
  rw [sub_eq_add_neg x, C.scaledWeightForm_add_left,
    C.scaledWeightForm_add_right, C.scaledWeightForm_add_right, C.scaledWeightForm_neg_left,
    C.scaledWeightForm_neg_left, C.scaledWeightForm_neg_right, C.scaledWeightForm_neg_right,
    C.scaledWeightForm_toWeight_left, C.scaledWeightForm_toWeight_left,
    C.scaledWeightForm_comm x (C.toWeight γ), C.scaledWeightForm_toWeight_left]
  ring

/-- Rank one with any symmetrizer `d`: the diagonal part multiplies `η ⊗ η` by `s ^ (-d x²)`, that
is by `(q ^ d) ^ (-x²/2)` as `q = s²`.  The quantum group of the datum is that of type `A₁` at
the parameter `q ^ d`, and this is its diagonal part; the form with short roots of square length
`2` at the parameter `q` would give `s ^ (-x²)`, for every `d`. -/
theorem diagonalPart_vermaVac_tmul_vermaVac_of_unique [Unique I] :
    diagonalPart s hq hw x
        (vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗ₜ[k]
          vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) =
      ((s ^ (-((C.d default : ℤ) * (x default * x default))) : kˣ) : k) •
        (vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗ₜ[k]
          vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) := by
  rw [diagonalPart_vermaVac_tmul_vermaVac, C.scaledWeightForm_of_unique]

/-- When a symmetrizer is `1`, the normalisation of the source, the form of the datum is the form
`C.weightForm` on weights for which the short roots have the square length `2`: for weight
vectors `y`, `y'` of the weights with coordinates `z`, `z'` the number `N (z, z')`, with `N` the
determinant of the Cartan matrix, is an integer, and the diagonal part multiplies `y ⊗ y'` by
`s ^ (-N (z, z'))`. -/
theorem diagonalPart_tmul_of_exists_d_eq_one (hd : ∃ i, C.d i = 1) {z z' : I → ℤ}
    {y y' : VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)}
    (hy : y ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) (C.weight z))
    (hy' : y' ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) (C.weight z')) :
    ∃ N : ℤ, (N : ℚ) = C.index * C.weightForm z z' ∧
      diagonalPart s hq hw x (y ⊗ₜ[k] y') = ((s ^ (-N) : kˣ) : k) • (y ⊗ₜ[k] y') := by
  have hD : (C.index : ℚ) ≠ 0 := by
    exact_mod_cast (C.index_pos (CartanDatum.IsLongestWord.isFiniteType C hw)).ne'
  have hN : ((C.scaledWeightForm z z' : ℤ) : ℚ) = C.index * C.weightForm z z' := by
    rw [C.weightForm_eq_div hd, mul_div_cancel₀ _ hD]
  exact ⟨_, hN, diagonalPart_tmul_of_mem_weightSpace s hq hw x hy hy'⟩

/-- The form of the source for every choice of the symmetrizers: with `m` the least symmetrizer
and `(z, z')'` the form `C.weightForm` on weights for which the short roots have the square
length `2`, the diagonal part multiplies `y ⊗ y'` by `s ^ (-M)` with `M = m * (N * (z, z')')`, for
weight vectors `y`, `y'` of the weights with coordinates `z`, `z'`: by the power
`v ^ (-(z, z')')` of `v = q ^ m`, the parameter for which `K_i E_i K_i⁻¹ = v² E_i` at the simple
roots `α_i` with the least symmetrizer. -/
theorem diagonalPart_tmul_eq_zpow_iInf_d_mul_weightForm {z z' : I → ℤ}
    {y y' : VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)}
    (hy : y ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) (C.weight z))
    (hy' : y' ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) (C.weight z')) :
    ∃ M : ℤ, (M : ℚ) = ((⨅ i, C.d i : ℕ) : ℚ) * (C.index * C.weightForm z z') ∧
      diagonalPart s hq hw x (y ⊗ₜ[k] y') = ((s ^ (-M) : kˣ) : k) • (y ⊗ₜ[k] y') := by
  have hD : (C.index : ℚ) ≠ 0 := by
    exact_mod_cast (C.index_pos (CartanDatum.IsLongestWord.isFiniteType C hw)).ne'
  refine ⟨C.scaledWeightForm z z', ?_, diagonalPart_tmul_of_mem_weightSpace s hq hw x hy hy'⟩
  rw [CartanDatum.weightForm]
  rcases Nat.eq_zero_or_pos (⨅ i, C.d i) with h0 | h0
  · rcases isEmpty_or_nonempty I with hI | hI
    · have : C.scaledWeightForm z z' = 0 := by
        simp [CartanDatum.scaledWeightForm, dotProduct]
      rw [this, h0]
      simp
    · exact absurd h0 (C.iInf_d_pos).ne'
  · have hm : (((⨅ i, C.d i : ℕ)) : ℚ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp

/-- The diagonal part commutes with the flip of the two factors, the form being symmetric. -/
theorem comm_comp_diagonalPart :
    (TensorProduct.comm k (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))
        (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))).toLinearMap ∘ₗ
      diagonalPart s hq hw x =
    diagonalPart s hq hw x ∘ₗ
      (TensorProduct.comm k (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))
        (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))).toLinearMap := by
  refine ((pbwBasis hq hw x).tensorProduct (pbwBasis hq hw x)).ext fun p => ?_
  rw [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    diagonalPart_pbwBasis_tmul, LinearEquiv.coe_coe, map_smul, TensorProduct.comm_tmul,
    diagonalPart_pbwBasis_tmul, C.scaledWeightForm_comm]

/-- The R-matrix applies the diagonal part first and the quasi-R-matrix second. -/
theorem rMatrix_apply
    (t : VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗[k]
      VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) :
    rMatrix s hq hw x t = quasiRMatrix hq hw x (diagonalPart s hq hw x t) :=
  rfl

/-- The R-matrix multiplies `y ⊗ η`, for a vector `y` of the weight with coordinates `z`, by
`s ^ (-N (z, λ))`, with `N (z, λ)` the integer `C.scaledWeightForm z x`. -/
theorem rMatrix_tmul_vermaVac {z : I → ℤ}
    {y : VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)}
    (hy : y ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) (C.weight z)) :
    rMatrix s hq hw x
        (y ⊗ₜ[k] vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) =
      ((s ^ (-C.scaledWeightForm z x) : kˣ) : k) •
        (y ⊗ₜ[k] vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) := by
  rw [rMatrix_apply, diagonalPart_tmul_of_mem_weightSpace s hq hw x hy
    (K_smul_vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)), map_smul,
    quasiRMatrix_tmul_vermaVac]

/-- The braiding applies the flip first and the R-matrix second. -/
theorem braiding_tmul (y z : VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) :
    braiding s hq hw x (y ⊗ₜ[k] z) = rMatrix s hq hw x (z ⊗ₜ[k] y) :=
  rfl

/-- The braiding sends `η ⊗ y`, for a vector `y` of the weight with coordinates `z`, to
`s ^ (-N (z, λ)) • (y ⊗ η)`. -/
theorem braiding_vermaVac_tmul {z : I → ℤ}
    {y : VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)}
    (hy : y ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) (C.weight z)) :
    braiding s hq hw x
        (vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗ₜ[k] y) =
      ((s ^ (-C.scaledWeightForm z x) : kˣ) : k) •
        (y ⊗ₜ[k] vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) := by
  rw [braiding_tmul, rMatrix_tmul_vermaVac s hq hw x hy]

end Diagonal

/-! ### Type `A₁` -/

section TypeAOneQuasi

open CartanDatum

variable {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x : Fin 1 → ℤ)

/-- The second coefficient is `c_1 = -(p - p⁻¹)`. -/
theorem quasiRCoeff_one (p : kˣ) : quasiRCoeff p 1 = -((p : k) - ((p⁻¹ : kˣ) : k)) := by
  simp [quasiRCoeff, qFactorial_one]

/-- The third coefficient: `[2] c_2 = p⁻¹ (p - p⁻¹)^2`. -/
theorem quasiRCoeff_two_mul (p : kˣ) (hp : qInt p 2 ≠ 0) :
    quasiRCoeff p 2 * qInt p 2 = ((p⁻¹ : kˣ) : k) * ((p : k) - ((p⁻¹ : kˣ) : k)) ^ 2 := by
  have h : qFactorial p 2 = qInt p 2 := by
    rw [qFactorial_two, qInt_two]
  rw [quasiRCoeff, h, div_mul_cancel₀ _ hp]
  simp

/-- In type `A₁` the quasi-R-matrix on the vectors `F^a η ⊗ F^b η` of the Verma module of highest
weight `x`: the term `n` of the sum moves `n` factors `F` from the right to the left, with the
coefficient `c_n ∏_{j < n} [b - j] [x - b + 1 + j]`. -/
theorem quasiRMatrix_typeAOne_tmul (a b : ℕ) :
    quasiRMatrix hq isLongestWord_typeA_one x
        ((Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ a •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ b •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) =
      ∑ n ∈ Finset.range (b + 1),
        (quasiRCoeff q n *
            ∏ j ∈ Finset.range n, qInt q ((b - j : ℕ) : ℤ) * qInt q (x 0 - b + 1 + j)) •
          ((Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ (a + n) •
              vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k]
            (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ (b - n) •
              vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) := by
  have h0 : quasiRMatrix hq isLongestWord_typeA_one x =
      quasiRFactor hq isLongestWord_typeA_one x (0 : Fin 1) := by
    simp [quasiRMatrix, List.ofFn_succ]
  have hd : (typeA 1).d ([(0 : Fin 1)].get (0 : Fin 1)) = 1 := rfl
  rw [h0, (quasiRFactor_tmul hq isLongestWord_typeA_one x (0 : Fin 1) _ _).2]
  simp only [Uq.posRootVector_singleton, Uq.negRootVector_singleton]
  rw [hd, pow_one]
  exact typeAOne_finsum_F_pow_smul_tmul_E_pow_smul q x hq _ a b

/-- In type `A₁`, `Θ (η ⊗ F η) = η ⊗ F η - (q^x - q^(-x)) • (F η ⊗ η)` in the Verma module of
highest weight `x`. -/
theorem quasiRMatrix_typeAOne_vermaVac_tmul_F :
    quasiRMatrix hq isLongestWord_typeA_one x
        (vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) =
      vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) -
        (((q ^ x 0 : kˣ) : k) - ((q ^ (-x 0) : kˣ) : k)) •
          ((Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 •
              vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k]
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) := by
  have h := quasiRMatrix_typeAOne_tmul hq x 0 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_zero, one_smul, pow_one, zero_add, Finset.prod_range_zero,
    Finset.prod_range_one, quasiRCoeff_zero, quasiRCoeff_one, mul_one, Nat.sub_zero,
    Nat.sub_self, Nat.cast_one, Nat.cast_zero, qInt_one, one_mul, add_zero, sub_add_cancel] at h
  rw [h, neg_mul, neg_smul, sub_inv_mul_qInt, ← sub_eq_add_neg]

/-- In type `A₁`, in the Verma module of highest weight `x`,
`Θ (η ⊗ F² η) = η ⊗ F² η - (q - q⁻¹) [2] [x - 1] • (F η ⊗ F η)
  + q⁻¹ (q - q⁻¹)² [x - 1] [x] • (F² η ⊗ η)`. -/
theorem quasiRMatrix_typeAOne_vermaVac_tmul_F_sq :
    quasiRMatrix hq isLongestWord_typeA_one x
        (vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ 2 •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) =
      vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ 2 •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) -
        (((q : k) - ((q⁻¹ : kˣ) : k)) * qInt q 2 * qInt q (x 0 - 1)) •
          ((Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 •
              vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k]
            (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 •
              vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) +
        (((q⁻¹ : kˣ) : k) * ((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2 * qInt q (x 0 - 1) * qInt q (x 0)) •
          ((Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ 2 •
              vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k]
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) := by
  have h2 : qInt q 2 ≠ 0 := by
    have := qInt_pow_ne_zero hq (d := 1) one_pos (m := 2) two_ne_zero
    rwa [pow_one] at this
  have h := quasiRMatrix_typeAOne_tmul hq x 0 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_zero, one_smul, pow_one, zero_add, Finset.prod_range_zero,
    Finset.prod_range_succ, quasiRCoeff_zero, quasiRCoeff_one, mul_one, Nat.sub_zero,
    Nat.sub_self, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, one_mul, add_zero] at h
  have e1 : x 0 - 2 + 1 = x 0 - 1 := by ring
  have e2 : x 0 - 1 + 1 = x 0 := by ring
  have e3 : (2 - 1 : ℕ) = 1 := rfl
  rw [e1, e2, e3] at h
  simp only [Nat.cast_one, qInt_one, one_mul, pow_one] at h
  have hc : quasiRCoeff q 2 * (qInt q 2 * qInt q (x 0 - 1) * qInt q (x 0)) =
      ((q⁻¹ : kˣ) : k) * ((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2 * qInt q (x 0 - 1) * qInt q (x 0) := by
    rw [← quasiRCoeff_two_mul q h2]
    ring
  rw [h, hc, neg_mul, neg_smul, ← sub_eq_add_neg]
  simp only [mul_assoc]

/-- In type `A₁` the quasi-R-matrix is not the identity: it moves `η ⊗ F η` as soon as the
highest weight is not `0`. -/
theorem quasiRMatrix_typeAOne_vermaVac_tmul_F_ne (hx : x 0 ≠ 0) :
    quasiRMatrix hq isLongestWord_typeA_one x
        (vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) ≠
      vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗ₜ[k]
        (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 •
          vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) := by
  intro h
  rw [quasiRMatrix_typeAOne_vermaVac_tmul_F, sub_eq_self] at h
  obtain ⟨φ, hφ⟩ := typeAOne_exists_tmul_coord q x 1 0
  have h1 := hφ 1 0
  simp only [pow_one, pow_zero, one_smul, and_self, if_true] at h1
  have h2 := congrArg φ h
  rw [map_smul, h1, map_zero, smul_eq_mul, mul_one, sub_eq_zero] at h2
  have h3 := val_zpow_injective hq h2
  omega

/-- The highest weight vector `η` of the Verma module of highest weight `x` in type `A₁`. -/
noncomputable def vacOne (q : kˣ) (x : Fin 1 → ℤ) :=
  vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)

/-- The vector `F η` of the Verma module of highest weight `x` in type `A₁`. -/
noncomputable def fVacOne (q : kˣ) (x : Fin 1 → ℤ) :=
  Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 •
    vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)

/-- The vector `F² η` of the Verma module of highest weight `x` in type `A₁`. -/
noncomputable def fSqVacOne (q : kˣ) (x : Fin 1 → ℤ) :=
  Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ 2 •
    vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)

/-- The value of `Θ` on `η ⊗ F η` in type `A₁` once more, with the vectors named: the statement of
`quasiRMatrix_typeAOne_vermaVac_tmul_F` for `η = vacOne q x` and `F η = fVacOne q x`. -/
theorem quasiRMatrix_typeAOne_vac_tmul_fVac :
    quasiRMatrix hq isLongestWord_typeA_one x (vacOne q x ⊗ₜ[k] fVacOne q x) =
      vacOne q x ⊗ₜ[k] fVacOne q x -
        (((q ^ x 0 : kˣ) : k) - ((q ^ (-x 0) : kˣ) : k)) • (fVacOne q x ⊗ₜ[k] vacOne q x) :=
  quasiRMatrix_typeAOne_vermaVac_tmul_F hq x

/-- The value of `Θ` on `η ⊗ F² η` in type `A₁` once more, with the vectors named: the statement of
`quasiRMatrix_typeAOne_vermaVac_tmul_F_sq` for `η = vacOne q x`, `F η = fVacOne q x` and
`F² η = fSqVacOne q x`. -/
theorem quasiRMatrix_typeAOne_vac_tmul_fSqVac :
    quasiRMatrix hq isLongestWord_typeA_one x (vacOne q x ⊗ₜ[k] fSqVacOne q x) =
      vacOne q x ⊗ₜ[k] fSqVacOne q x -
        (((q : k) - ((q⁻¹ : kˣ) : k)) * qInt q 2 * qInt q (x 0 - 1)) •
          (fVacOne q x ⊗ₜ[k] fVacOne q x) +
        (((q⁻¹ : kˣ) : k) * ((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2 * qInt q (x 0 - 1) * qInt q (x 0)) •
          (fSqVacOne q x ⊗ₜ[k] vacOne q x) :=
  quasiRMatrix_typeAOne_vermaVac_tmul_F_sq hq x

end TypeAOneQuasi

/-! ### Type `A₂`: the order of the factors -/

section TypeATwoQuasi

open CartanDatum

variable {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x : Fin 2 → ℤ)

/-- In type `A₂` with the word `[0, 1, 0]`, all of whose roots have the square length `2`, the
factor `Θ_r` of the quasi-R-matrix has its coefficients `c_n` at `q`. -/
theorem quasiRFactor_typeATwo_tmul (r : Fin 3)
    (y z : VermaModuleB q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) :
    quasiRFactor hq isLongestWord_typeA_two x r (y ⊗ₜ[k] z) =
      ∑ᶠ n : ℕ, quasiRCoeff q n •
        ((Uq.negRootVector k q (typeA 2) [0, 1, 0] r ^ n • y) ⊗ₜ[k]
          (Uq.posRootVector k q (typeA 2) [0, 1, 0] r ^ n • z)) := by
  have hd : ∀ i, (typeA 2).d i = 1 := fun _ => rfl
  rw [(quasiRFactor_tmul hq isLongestWord_typeA_two x r y z).2, hd, pow_one]

/-- In type `A₂` with the word `[0, 1, 0]` the quasi-R-matrix is the composite `Θ₂ Θ₁ Θ₀` of
its three factors, that of the first letter acting first. -/
theorem quasiRMatrix_typeATwo_eq :
    quasiRMatrix hq isLongestWord_typeA_two x =
      quasiRFactor hq isLongestWord_typeA_two x (2 : Fin 3) *
        (quasiRFactor hq isLongestWord_typeA_two x (1 : Fin 3) *
          quasiRFactor hq isLongestWord_typeA_two x (0 : Fin 3)) := by
  simp [quasiRMatrix, List.ofFn_succ]

/-- In type `A₂` with the word `[0, 1, 0]`, whose root vectors are `F₀`, `F₁ F₀ - q F₀ F₁`, `F₁`
and `E₀`, `E₀ E₁ - q⁻¹ E₁ E₀`, `E₁`, the quasi-R-matrix sends the vector `η ⊗ F₁ F₀ η` of the
Verma module of highest weight `x` to the sum of five vectors.  With `c = -(q - q⁻¹)`: the factor
of the first letter adds `c [x 0] • (F₀ η ⊗ F₁ η)`; the factor of the non-simple root adds a
multiple of `(F₁ F₀ - q F₀ F₁) η ⊗ η`; the factor of the last letter adds
`c [x 1 + 1] • (F₁ η ⊗ F₀ η)` and, acting after the first one on the vector that it added,
`c² [x 0] [x 1] • (F₁ F₀ η ⊗ η)`. -/
theorem quasiRMatrix_typeATwo_vermaVac_tmul :
    quasiRMatrix hq isLongestWord_typeA_two x
        (vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
            Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
              vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))) =
      vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ⊗ₜ[k]
            (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
              Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) +
          (-((q : k) - ((q⁻¹ : kˣ) : k)) * qInt q (x 1 + 1)) •
            ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
              (Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))) +
          (-((q : k) - ((q⁻¹ : kˣ) : k)) * (qInt q (x 1 + 1) * qInt q (x 0) -
              ((q⁻¹ : kˣ) : k) * (qInt q (x 0) * qInt q (x 1)))) •
            (((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 *
                  Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 -
                (q : k) • (Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 *
                  Uq.F k q (RootDatum.rootLattice (typeA 2)) 1)) •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
              vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) +
          (-((q : k) - ((q⁻¹ : kˣ) : k)) * qInt q (x 0)) •
            ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
              (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))) +
        (-((q : k) - ((q⁻¹ : kˣ) : k)) * qInt q (x 0) *
            (-((q : k) - ((q⁻¹ : kˣ) : k)) * qInt q (x 1))) •
          ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
              Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
            vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) := by
  have h := typeATwo_rootVector_prod_apply q x hq (quasiRCoeff_zero q)
    (quasiRFactor_typeATwo_tmul hq x)
  rw [quasiRCoeff_one] at h
  rw [quasiRMatrix_typeATwo_eq]
  exact h

/-- The order of the factors matters: in type `A₂`, in the Verma module of highest weight
`(1, -1)`, the product `Θ₀ Θ₁ Θ₂` of the three factors in the other order, in which the factor
of the last letter acts first, is not the quasi-R-matrix. -/
theorem quasiRFactor_typeATwo_mul_ne (hx0 : x 0 = 1) (hx1 : x 1 = -1) :
    quasiRFactor hq isLongestWord_typeA_two x (0 : Fin 3) *
        (quasiRFactor hq isLongestWord_typeA_two x (1 : Fin 3) *
          quasiRFactor hq isLongestWord_typeA_two x (2 : Fin 3)) ≠
      quasiRMatrix hq isLongestWord_typeA_two x := by
  intro h
  have hc : quasiRCoeff q 1 ≠ 0 := by
    rw [quasiRCoeff_one, neg_ne_zero]
    have h1 := val_pow_sub_inv_ne_zero hq (d := 1) one_pos
    rwa [pow_one] at h1
  rw [quasiRMatrix_typeATwo_eq] at h
  exact typeATwo_rootVector_prod_apply_rev_ne q x hq (quasiRCoeff_zero q) hc hx0 hx1
    (quasiRFactor_typeATwo_tmul hq x) (LinearMap.congr_fun h _)

/-- The highest weight vector `η` of the Verma module of highest weight `x` in type `A₂`. -/
noncomputable def vacTwo (q : kˣ) (x : Fin 2 → ℤ) :=
  vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)

/-- The vector `F₀ η` of the Verma module of highest weight `x` in type `A₂`. -/
noncomputable def f0VacTwo (q : kˣ) (x : Fin 2 → ℤ) :=
  Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
    vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)

/-- The vector `F₁ η` of the Verma module of highest weight `x` in type `A₂`. -/
noncomputable def f1VacTwo (q : kˣ) (x : Fin 2 → ℤ) :=
  Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
    vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)

/-- The vector `F₁ F₀ η` of the Verma module of highest weight `x` in type `A₂`. -/
noncomputable def f10VacTwo (q : kˣ) (x : Fin 2 → ℤ) :=
  Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 • Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
    vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)

/-- The vector `(F₁ F₀ - q F₀ F₁) η` of the Verma module of highest weight `x` in type `A₂`: the
root vector of the non-simple root for the word `[0, 1, 0]`, applied to `η`. -/
noncomputable def rootVacTwo (q : kˣ) (x : Fin 2 → ℤ) :=
  (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 * Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 -
      (q : k) • (Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 *
        Uq.F k q (RootDatum.rootLattice (typeA 2)) 1)) •
    vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)

/-- The value of `Θ` on `η ⊗ F₁ F₀ η` in type `A₂` once more, with the vectors named: the statement
of `quasiRMatrix_typeATwo_vermaVac_tmul` for `η = vacTwo q x`, `F₀ η = f0VacTwo q x`,
`F₁ η = f1VacTwo q x`, `F₁ F₀ η = f10VacTwo q x` and `(F₁ F₀ - q F₀ F₁) η = rootVacTwo q x`. -/
theorem quasiRMatrix_typeATwo_vac_tmul_f10Vac :
    quasiRMatrix hq isLongestWord_typeA_two x (vacTwo q x ⊗ₜ[k] f10VacTwo q x) =
      vacTwo q x ⊗ₜ[k] f10VacTwo q x +
          (-((q : k) - ((q⁻¹ : kˣ) : k)) * qInt q (x 1 + 1)) •
            (f1VacTwo q x ⊗ₜ[k] f0VacTwo q x) +
          (-((q : k) - ((q⁻¹ : kˣ) : k)) * (qInt q (x 1 + 1) * qInt q (x 0) -
              ((q⁻¹ : kˣ) : k) * (qInt q (x 0) * qInt q (x 1)))) •
            (rootVacTwo q x ⊗ₜ[k] vacTwo q x) +
          (-((q : k) - ((q⁻¹ : kˣ) : k)) * qInt q (x 0)) • (f0VacTwo q x ⊗ₜ[k] f1VacTwo q x) +
        (-((q : k) - ((q⁻¹ : kˣ) : k)) * qInt q (x 0) *
            (-((q : k) - ((q⁻¹ : kˣ) : k)) * qInt q (x 1))) •
          (f10VacTwo q x ⊗ₜ[k] vacTwo q x) :=
  quasiRMatrix_typeATwo_vermaVac_tmul hq x

end TypeATwoQuasi

section TypeAOneDiagonal

open CartanDatum

variable (s : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) (x : Fin 1 → ℤ)

/-- In type `A₁`, where the determinant of the Cartan matrix is `2` and `q = s²`, the diagonal
part multiplies `F^a η ⊗ F^b η` by `s ^ (-(x - 2a)(x - 2b))`, that is by
`q ^ (-(x - 2a)(x - 2b)/2)`, in the Verma module of highest weight `x`. -/
theorem diagonalPart_typeAOne_tmul (a b : ℕ) :
    diagonalPart s hq isLongestWord_typeA_one x
        ((Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ a •
            vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x)) ⊗ₜ[k]
          (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ b •
            vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x))) =
      ((s ^ (-((x 0 - 2 * (a : ℤ)) * (x 0 - 2 * (b : ℤ)))) : kˣ) : k) •
        ((Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ a •
            vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x)) ⊗ₜ[k]
          (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ b •
            vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x))) := by
  have h := diagonalPart_negPBWMonomial_tmul s hq isLongestWord_typeA_one x (fun _ => a)
    (fun _ => b)
  rw [typeAOne_negPBWMonomial, typeAOne_negPBWMonomial, typeAOne_sub_sum_toWeight_wordRoot,
    typeAOne_sub_sum_toWeight_wordRoot, typeAOne_scaledWeightForm] at h
  exact h

/-- In type `A₁` the R-matrix on `F^a η ⊗ F^b η`: the diagonal part contributes the factor
`s ^ (-(x - 2a)(x - 2b))`, and the quasi-R-matrix then moves factors `F` to the left. -/
theorem rMatrix_typeAOne_tmul (a b : ℕ) :
    rMatrix s hq isLongestWord_typeA_one x
        ((Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ a •
            vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x)) ⊗ₜ[k]
          (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ b •
            vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x))) =
      ((s ^ (-((x 0 - 2 * (a : ℤ)) * (x 0 - 2 * (b : ℤ)))) : kˣ) : k) •
        ∑ n ∈ Finset.range (b + 1),
          (quasiRCoeff (s ^ (typeA 1).index) n *
              ∏ j ∈ Finset.range n, qInt (s ^ (typeA 1).index) ((b - j : ℕ) : ℤ) *
                qInt (s ^ (typeA 1).index) (x 0 - b + 1 + j)) •
            ((Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ (a + n) •
                vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
                  ((typeA 1).weight x)) ⊗ₜ[k]
              (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ (b - n) •
                vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
                  ((typeA 1).weight x))) := by
  rw [rMatrix_apply, diagonalPart_typeAOne_tmul, map_smul, quasiRMatrix_typeAOne_tmul]

/-- In type `A₁`, with `q = s²`:
`R (η ⊗ F η) = s ^ (-x (x - 2)) • (η ⊗ F η - (q^x - q^(-x)) • (F η ⊗ η))`. -/
theorem rMatrix_typeAOne_vermaVac_tmul_F :
    rMatrix s hq isLongestWord_typeA_one x
        (vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
            ((typeA 1).weight x) ⊗ₜ[k]
          (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 •
            vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x))) =
      ((s ^ (-(x 0 * (x 0 - 2))) : kˣ) : k) •
        (vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x) ⊗ₜ[k]
            (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 •
              vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
                ((typeA 1).weight x)) -
          (((s ^ (2 * x 0) : kˣ) : k) - ((s ^ (-(2 * x 0)) : kˣ) : k)) •
            ((Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 •
                vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
                  ((typeA 1).weight x)) ⊗ₜ[k]
              vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
                ((typeA 1).weight x))) := by
  have h := diagonalPart_typeAOne_tmul s hq x 0 1
  simp only [pow_zero, one_smul, pow_one, Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero,
    mul_one] at h
  rw [rMatrix_apply, h, map_smul, quasiRMatrix_typeAOne_vermaVac_tmul_F]
  have e1 : (s ^ (typeA 1).index) ^ x 0 = s ^ (2 * x 0) := by
    rw [typeAOne_index, ← zpow_mul]
  have e2 : (s ^ (typeA 1).index) ^ (-x 0) = s ^ (-(2 * x 0)) := by
    rw [typeAOne_index, ← zpow_mul, mul_neg]
  rw [e1, e2]

/-- In type `A₁`, with `q = s²`: `R (η ⊗ F² η)` is `s ^ (-x (x - 4))` times
`η ⊗ F² η - (q - q⁻¹) [2] [x - 1] • (F η ⊗ F η) + q⁻¹ (q - q⁻¹)² [x - 1] [x] • (F² η ⊗ η)`. -/
theorem rMatrix_typeAOne_vermaVac_tmul_F_sq :
    rMatrix s hq isLongestWord_typeA_one x
        (vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
            ((typeA 1).weight x) ⊗ₜ[k]
          (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ 2 •
            vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x))) =
      ((s ^ (-(x 0 * (x 0 - 4))) : kˣ) : k) •
        (vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x) ⊗ₜ[k]
            (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ 2 •
              vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
                ((typeA 1).weight x)) -
          ((((s ^ (typeA 1).index : kˣ) : k) - (((s ^ (typeA 1).index)⁻¹ : kˣ) : k)) *
              qInt (s ^ (typeA 1).index) 2 * qInt (s ^ (typeA 1).index) (x 0 - 1)) •
            ((Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 •
                vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
                  ((typeA 1).weight x)) ⊗ₜ[k]
              (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 •
                vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
                  ((typeA 1).weight x))) +
          ((((s ^ (typeA 1).index)⁻¹ : kˣ) : k) *
              (((s ^ (typeA 1).index : kˣ) : k) - (((s ^ (typeA 1).index)⁻¹ : kˣ) : k)) ^ 2 *
              qInt (s ^ (typeA 1).index) (x 0 - 1) * qInt (s ^ (typeA 1).index) (x 0)) •
            ((Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ 2 •
                vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
                  ((typeA 1).weight x)) ⊗ₜ[k]
              vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
                ((typeA 1).weight x))) := by
  have h := diagonalPart_typeAOne_tmul s hq x 0 2
  simp only [pow_zero, one_smul, Nat.cast_zero, Nat.cast_ofNat, mul_zero, sub_zero] at h
  have e : x 0 - 2 * 2 = x 0 - 4 := by ring
  rw [e] at h
  rw [rMatrix_apply, h, map_smul, quasiRMatrix_typeAOne_vermaVac_tmul_F_sq]

/-- The order of the two factors of the R-matrix matters: in type `A₁`, for a highest weight
`x ≠ 1`, the composite `D Θ` is not the R-matrix `Θ D`. -/
theorem diagonalPart_mul_quasiRMatrix_typeAOne_ne (hx : x 0 ≠ 1) :
    diagonalPart s hq isLongestWord_typeA_one x * quasiRMatrix hq isLongestWord_typeA_one x ≠
      rMatrix s hq isLongestWord_typeA_one x := by
  intro h
  have h1 := LinearMap.congr_fun h
    (vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗ₜ[k]
      (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ 2 •
        vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)))
  rw [Module.End.mul_apply, quasiRMatrix_typeAOne_vermaVac_tmul_F_sq,
    rMatrix_typeAOne_vermaVac_tmul_F_sq, map_add, map_sub, map_smul, map_smul] at h1
  have d02 := diagonalPart_typeAOne_tmul s hq x 0 2
  have d11 := diagonalPart_typeAOne_tmul s hq x 1 1
  have d20 := diagonalPart_typeAOne_tmul s hq x 2 0
  simp only [pow_zero, one_smul, pow_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero,
    mul_one, sub_zero] at d02 d11 d20
  rw [d02, d11, d20] at h1
  obtain ⟨φ, hφ⟩ := typeAOne_exists_tmul_coord (s ^ (typeA 1).index) x 1 1
  have c02 := hφ 0 2
  have c11 := hφ 1 1
  have c20 := hφ 2 0
  simp only [pow_zero, one_smul, zero_ne_one, false_and, if_false] at c02
  simp only [pow_one, and_self, if_true] at c11
  simp only [pow_zero, one_smul, OfNat.ofNat_ne_one, false_and, if_false] at c20
  have h2 := congrArg φ h1
  simp only [map_add, map_sub, map_smul, c02, c11, c20, smul_eq_mul, mul_zero, mul_one, zero_sub,
    add_zero] at h2
  have hq' : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1 := fun n hn h => hq n hn (by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow])
  have hne1 : ((s ^ (typeA 1).index : kˣ) : k) - (((s ^ (typeA 1).index)⁻¹ : kˣ) : k) ≠ 0 := by
    have := val_pow_sub_inv_ne_zero hq (d := 1) one_pos
    rwa [pow_one] at this
  have hne2 : qInt (s ^ (typeA 1).index) 2 ≠ 0 := by
    have := qInt_pow_ne_zero hq (d := 1) one_pos (m := 2) two_ne_zero
    rwa [pow_one] at this
  have hne3 : qInt (s ^ (typeA 1).index) (x 0 - 1) ≠ 0 := by
    have := qInt_pow_ne_zero hq (d := 1) one_pos (m := x 0 - 1) (sub_ne_zero.mpr hx)
    rwa [pow_one] at this
  have h3 : ((s ^ (-((x 0 - 2) * (x 0 - 2))) : kˣ) : k) =
      ((s ^ (-(x 0 * (x 0 - 4))) : kˣ) : k) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hne1 hne2) hne3)
    linear_combination (-1 : k) * h2
  have h4 := val_zpow_injective hq' h3
  nlinarith

/-- In type `A₁`, with `q = s²`: the braiding sends `F η ⊗ η` to
`s ^ (-x (x - 2)) • (η ⊗ F η - (q^x - q^(-x)) • (F η ⊗ η))`. -/
theorem braiding_typeAOne_F_tmul_vermaVac :
    braiding s hq isLongestWord_typeA_one x
        ((Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 •
            vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x)) ⊗ₜ[k]
          vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
            ((typeA 1).weight x)) =
      ((s ^ (-(x 0 * (x 0 - 2))) : kˣ) : k) •
        (vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x) ⊗ₜ[k]
            (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 •
              vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
                ((typeA 1).weight x)) -
          (((s ^ (2 * x 0) : kˣ) : k) - ((s ^ (-(2 * x 0)) : kˣ) : k)) •
            ((Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 •
                vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
                  ((typeA 1).weight x)) ⊗ₜ[k]
              vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
                ((typeA 1).weight x))) := by
  rw [braiding_tmul, rMatrix_typeAOne_vermaVac_tmul_F]

/-- In type `A₁` the braiding sends `η ⊗ F η` to `s ^ (-(x - 2) x) • (F η ⊗ η)`. -/
theorem braiding_typeAOne_vermaVac_tmul_F :
    braiding s hq isLongestWord_typeA_one x
        (vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
            ((typeA 1).weight x) ⊗ₜ[k]
          (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 •
            vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x))) =
      ((s ^ (-((x 0 - 2) * x 0)) : kˣ) : k) •
        ((Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 •
            vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x)) ⊗ₜ[k]
          vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
            ((typeA 1).weight x)) := by
  have h := rMatrix_typeAOne_tmul s hq x 1 0
  rw [Finset.sum_range_one] at h
  simp only [pow_zero, one_smul, pow_one, add_zero, Nat.sub_zero, Finset.prod_range_zero,
    quasiRCoeff_zero, mul_one, Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero] at h
  rw [braiding_tmul, h]

/-- The order of the flip and the R-matrix matters: in type `A₁`, for a highest weight `x ≠ 0`,
the composite `σ R` is not the braiding `R σ`. -/
theorem comm_mul_rMatrix_typeAOne_ne (hx : x 0 ≠ 0) :
    (TensorProduct.comm k
        (VermaModuleB (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
          ((typeA 1).weight x))
        (VermaModuleB (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
          ((typeA 1).weight x))).toLinearMap * rMatrix s hq isLongestWord_typeA_one x ≠
      braiding s hq isLongestWord_typeA_one x := by
  intro h
  have h1 := LinearMap.congr_fun h
    ((Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 •
        vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
          ((typeA 1).weight x)) ⊗ₜ[k]
      vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))
  have hR := rMatrix_typeAOne_tmul s hq x 1 0
  rw [Finset.sum_range_one] at hR
  simp only [pow_zero, one_smul, pow_one, add_zero, Nat.sub_zero, Finset.prod_range_zero,
    quasiRCoeff_zero, mul_one, Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero] at hR
  rw [Module.End.mul_apply, hR, braiding_typeAOne_F_tmul_vermaVac, map_smul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul] at h1
  obtain ⟨φ, hφ⟩ := typeAOne_exists_tmul_coord (s ^ (typeA 1).index) x 1 0
  have c01 := hφ 0 1
  have c10 := hφ 1 0
  simp only [pow_zero, one_smul, pow_one, zero_ne_one, false_and, if_false] at c01
  simp only [pow_zero, one_smul, pow_one, and_self, if_true] at c10
  have h2 := congrArg φ h1
  simp only [map_sub, map_smul, c01, c10, smul_eq_mul, mul_zero, mul_one, zero_sub] at h2
  have hq' : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1 := fun n hn h => hq n hn (by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow])
  have h3 : ((s ^ (2 * x 0) : kˣ) : k) = ((s ^ (-(2 * x 0)) : kˣ) : k) := by
    have h4 := h2.symm
    rw [mul_neg, neg_eq_zero, mul_eq_zero] at h4
    rcases h4 with h4 | h4
    · exact absurd h4 (Units.ne_zero _)
    · exact sub_eq_zero.mp h4
  have h5 := val_zpow_injective hq' h3
  omega

/-- The parameter `q = s ^ 2` of type `A₁`: the power of `s` by the index of the weight lattice. -/
noncomputable def qOne (s : kˣ) : kˣ := s ^ (typeA 1).index

/-- The highest weight vector `η` of the Verma module of highest weight `x` in type `A₁`, at
`q = s²`. -/
noncomputable def vacOneS (s : kˣ) (x : Fin 1 → ℤ) :=
  vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)

/-- The vector `F^n η` of the Verma module of highest weight `x` in type `A₁`, at `q = s²`. -/
noncomputable def fPowVacOneS (s : kˣ) (x : Fin 1 → ℤ) (n : ℕ) :=
  Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ n •
    vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)

/-- The vector `F η` of the Verma module of highest weight `x` in type `A₁`, at `q = s²`. -/
noncomputable def fVacOneS (s : kˣ) (x : Fin 1 → ℤ) :=
  Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 •
    vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)

/-- The vector `F² η` of the Verma module of highest weight `x` in type `A₁`, at `q = s²`. -/
noncomputable def fSqVacOneS (s : kˣ) (x : Fin 1 → ℤ) :=
  Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ 2 •
    vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)

/-- The diagonal part on `F^a η ⊗ F^b η` in type `A₁` once more, with the vectors named: the
statement of `diagonalPart_typeAOne_tmul` for `F^n η = fPowVacOneS s x n`. -/
theorem diagonalPart_typeAOne_fPowVac_tmul (a b : ℕ) :
    diagonalPart s hq isLongestWord_typeA_one x (fPowVacOneS s x a ⊗ₜ[k] fPowVacOneS s x b) =
      ((s ^ (-((x 0 - 2 * (a : ℤ)) * (x 0 - 2 * (b : ℤ)))) : kˣ) : k) •
        (fPowVacOneS s x a ⊗ₜ[k] fPowVacOneS s x b) :=
  diagonalPart_typeAOne_tmul s hq x a b

/-- The value of `R` on `η ⊗ F² η` in type `A₁` once more, with the vectors and `q = s²` named: the
statement of `rMatrix_typeAOne_vermaVac_tmul_F_sq` for `η = vacOneS s x`, `F η = fVacOneS s x`,
`F² η = fSqVacOneS s x` and `q = qOne s`. -/
theorem rMatrix_typeAOne_vac_tmul_fSqVac :
    rMatrix s hq isLongestWord_typeA_one x (vacOneS s x ⊗ₜ[k] fSqVacOneS s x) =
      ((s ^ (-(x 0 * (x 0 - 4))) : kˣ) : k) •
        (vacOneS s x ⊗ₜ[k] fSqVacOneS s x -
          ((((qOne s : kˣ) : k) - (((qOne s)⁻¹ : kˣ) : k)) * qInt (qOne s) 2 *
              qInt (qOne s) (x 0 - 1)) •
            (fVacOneS s x ⊗ₜ[k] fVacOneS s x) +
          ((((qOne s)⁻¹ : kˣ) : k) * (((qOne s : kˣ) : k) - (((qOne s)⁻¹ : kˣ) : k)) ^ 2 *
              qInt (qOne s) (x 0 - 1) * qInt (qOne s) (x 0)) •
            (fSqVacOneS s x ⊗ₜ[k] vacOneS s x)) :=
  rMatrix_typeAOne_vermaVac_tmul_F_sq s hq x

/-- The value of the braiding on `F η ⊗ η` in type `A₁` once more, with the vectors named: the
statement of `braiding_typeAOne_F_tmul_vermaVac` for `η = vacOneS s x` and `F η = fVacOneS s x`. -/
theorem braiding_typeAOne_fVac_tmul_vac :
    braiding s hq isLongestWord_typeA_one x (fVacOneS s x ⊗ₜ[k] vacOneS s x) =
      ((s ^ (-(x 0 * (x 0 - 2))) : kˣ) : k) •
        (vacOneS s x ⊗ₜ[k] fVacOneS s x -
          (((s ^ (2 * x 0) : kˣ) : k) - ((s ^ (-(2 * x 0)) : kˣ) : k)) •
            (fVacOneS s x ⊗ₜ[k] vacOneS s x)) :=
  braiding_typeAOne_F_tmul_vermaVac s hq x

end TypeAOneDiagonal

/-! ### Rank one with any symmetrizer: the values of type `A₁` at the parameter `q ^ d` -/

section RankOne

section Quasi

variable {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x : I → ℤ)

/-- The symmetrizer in the quasi-R-matrix: for a datum of rank one with the symmetrizer `d`,
where the simple root has the square length `2 d` and `v_γ = q ^ d`,
`Θ (η ⊗ F η) = η ⊗ F η - (v^x - v^(-x)) • (F η ⊗ η)` with `v = q ^ d`: the value
`quasiRMatrix_typeAOne_vermaVac_tmul_F` of type `A₁`, at the parameter `q ^ d` and not at `q`. -/
theorem quasiRMatrix_vermaVac_tmul_F_of_unique [Unique I] :
    quasiRMatrix hq C.isLongestWord_of_unique x
        (vermaVac q (RootDatum.rootLattice C) (C.weight x) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice C) default •
            vermaVac q (RootDatum.rootLattice C) (C.weight x))) =
      vermaVac q (RootDatum.rootLattice C) (C.weight x) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice C) default •
            vermaVac q (RootDatum.rootLattice C) (C.weight x)) -
        ((((q ^ C.d default) ^ x default : kˣ) : k) -
            (((q ^ C.d default) ^ (-x default) : kˣ) : k)) •
          ((Uq.F k q (RootDatum.rootLattice C) default •
              vermaVac q (RootDatum.rootLattice C) (C.weight x)) ⊗ₜ[k]
            vermaVac q (RootDatum.rootLattice C) (C.weight x)) := by
  have hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0 :=
    val_pow_sub_inv_ne_zero hq (C.d_pos default)
  have hEF := Uq.E_smul_F_pow_succ_smul
    (K_smul_vermaVac q (RootDatum.rootLattice C) (C.weight x))
    (E_smul_vermaVac q (RootDatum.rootLattice C) (C.weight x) default) hv
    (LatticeDatum.weight_rootLattice_root C x default) 0
  simp only [zero_add, pow_one, pow_zero, one_smul, Nat.cast_one, qInt_one, one_mul,
    Nat.cast_zero, sub_zero] at hEF
  have hE2 : ∀ n : ℕ, 2 ≤ n →
      Uq.E k q (RootDatum.rootLattice C) default ^ n •
        Uq.F k q (RootDatum.rootLattice C) default •
          vermaVac q (RootDatum.rootLattice C) (C.weight x) = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 2 m, pow_add, mul_smul, pow_two, mul_smul, hEF,
      smul_comm (Uq.E k q (RootDatum.rootLattice C) default) (qInt (q ^ C.d default) (x default)),
      E_smul_vermaVac, smul_zero, smul_zero]
  have h1 : quasiRMatrix hq C.isLongestWord_of_unique x =
      quasiRFactor hq C.isLongestWord_of_unique x ⟨0, by simp⟩ := by
    simp [quasiRMatrix, List.ofFn_succ]
  rw [h1, (quasiRFactor_tmul hq C.isLongestWord_of_unique x ⟨0, by simp⟩ _ _).2]
  simp only [Uq.posRootVector_singleton, Uq.negRootVector_singleton]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_smul, pow_one, quasiRCoeff_zero, quasiRCoeff_one, hEF,
      TensorProduct.tmul_smul, smul_smul, List.get_eq_getElem, List.getElem_cons_zero]
    rw [neg_mul, neg_smul, sub_inv_mul_qInt, ← sub_eq_add_neg, one_mul]
  · intro n hn
    rw [Function.mem_support] at hn
    by_contra hn2
    rw [Finset.coe_range, Set.mem_Iio, not_lt] at hn2
    exact hn (by rw [hE2 n hn2, TensorProduct.tmul_zero, smul_zero])

end Quasi

variable (s : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (x : I → ℤ)

/-- The quasi-R-matrix and the diagonal part agree on the symmetrizer: for a datum of rank one
with the symmetrizer `d`, where `q = s²`,
`R (η ⊗ F η) = t ^ (-x (x - 2)) • (η ⊗ F η - (t^(2 x) - t^(-2 x)) • (F η ⊗ η))` with `t = s ^ d`:
the value `rMatrix_typeAOne_vermaVac_tmul_F` of type `A₁` with `s ^ d` in place of `s`, that is,
the R-matrix of type `A₁` at the parameter `q ^ d`. -/
theorem rMatrix_vermaVac_tmul_F_of_unique [Unique I] :
    rMatrix s hq C.isLongestWord_of_unique x
        (vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗ₜ[k]
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) default •
            vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))) =
      (((s ^ C.d default) ^ (-(x default * (x default - 2))) : kˣ) : k) •
        (vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗ₜ[k]
            (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) default •
              vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) -
          ((((s ^ C.d default) ^ (2 * x default) : kˣ) : k) -
              (((s ^ C.d default) ^ (-(2 * x default)) : kˣ) : k)) •
            ((Uq.F k (s ^ C.index) (RootDatum.rootLattice C) default •
                vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) ⊗ₜ[k]
              vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))) := by
  have hη := K_smul_vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)
  have hK : (C.weight x) (Finsupp.single default 1) = (C.d default : ℤ) * x default := by
    rw [CartanDatum.weight_single, one_mul]
  have e0 : s ^ (-C.scaledWeightForm x x) * (s ^ C.index) ^ ((C.d default : ℤ) * x default) =
      (s ^ C.d default) ^ (-(x default * (x default - 2))) := by
    rw [C.scaledWeightForm_of_unique, C.index_of_unique, ← zpow_natCast s (C.d default),
      ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 1
    ring
  have e1 : ((s ^ C.index) ^ C.d default) ^ x default = (s ^ C.d default) ^ (2 * x default) := by
    rw [C.index_of_unique, ← zpow_natCast _ (C.d default), ← zpow_natCast s (C.d default),
      ← zpow_mul, ← zpow_mul, ← zpow_mul]
    congr 1
    ring
  have e2 : ((s ^ C.index) ^ C.d default) ^ (-x default) =
      (s ^ C.d default) ^ (-(2 * x default)) := by
    rw [C.index_of_unique, ← zpow_natCast _ (C.d default), ← zpow_natCast s (C.d default),
      ← zpow_mul, ← zpow_mul, ← zpow_mul]
    congr 1
    ring
  rw [rMatrix_apply, diagonalPart_tmul_F_smul s hq C.isLongestWord_of_unique x default hη hη,
    hη (Finsupp.single default 1), hK, ← TensorProduct.smul_tmul', smul_smul, ← Units.val_mul, e0,
    map_smul, quasiRMatrix_vermaVac_tmul_F_of_unique, e1, e2]

end RankOne

/-! ### Type `B₂`: two root lengths -/

section TypeBTwoDiagonal

open CartanDatum

variable (s : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ typeB2.index) ^ n ≠ 1) (x : Fin 2 → ℤ)

/-- In type `B₂`, with the short simple root `α_0` and the long one `α_1` (symmetrizers `1`, `2`)
and `q = s²`: the form of the weight `λ = x_0 ϖ_0 + x_1 ϖ_1` is
`(λ, λ) = x_0² + 2 x_0 x_1 + 2 x_1²`, and the diagonal part multiplies `η ⊗ η` by
`s ^ (-2 (λ, λ)) = q ^ (-(λ, λ))`. -/
theorem diagonalPart_typeBTwo_vermaVac_tmul_vermaVac :
    diagonalPart s hq isLongestWord_typeB2 x
        (vermaVac (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (typeB2.weight x) ⊗ₜ[k]
          vermaVac (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (typeB2.weight x)) =
      ((s ^ (-(2 * (x 0 * x 0 + 2 * (x 0 * x 1) + 2 * (x 1 * x 1)))) : kˣ) : k) •
        (vermaVac (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (typeB2.weight x) ⊗ₜ[k]
          vermaVac (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (typeB2.weight x)) := by
  rw [diagonalPart_vermaVac_tmul_vermaVac, Verlinde.TypeB2.scaledWeightForm_eq]
  congr 4
  ring

end TypeBTwoDiagonal

/-! ### The source's ground field -/

section RatFunc

variable {w : List I} (hw : C.IsLongestWord w) (x : I → ℤ)

/-- Over the field `ℚ(s)` of rational functions, with `s` the indeterminate, which is the
source's `v^(1/d)`: the parameter `q = s ^ d` is not a root of unity, and the braiding sends
`η ⊗ η` to `s ^ (-N (λ, λ)) • (η ⊗ η)`. -/
theorem braiding_ratFunc_vermaVac_tmul_vermaVac :
    ∃ hq : ∀ n : ℕ, n ≠ 0 →
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.index) ^ n ≠ 1,
      braiding (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) hq hw x
          (vermaVac (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.index)
              (RootDatum.rootLattice C) (C.weight x) ⊗ₜ[RatFunc ℚ]
            vermaVac (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.index)
              (RootDatum.rootLattice C) (C.weight x)) =
        (RatFunc.X : RatFunc ℚ) ^ (-C.scaledWeightForm x x) •
          (vermaVac (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.index)
              (RootDatum.rootLattice C) (C.weight x) ⊗ₜ[RatFunc ℚ]
            vermaVac (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.index)
              (RootDatum.rootLattice C) (C.weight x)) := by
  have hq : ∀ n : ℕ, n ≠ 0 →
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.index) ^ n ≠ 1 := by
    intro n hn h
    rw [← zpow_natCast, ← zpow_mul] at h
    have h1 := ratFuncX_zpow_eq_one _ h
    have h2 := C.index_pos (CartanDatum.IsLongestWord.isFiniteType C hw)
    rcases mul_eq_zero.mp h1 with h3 | h3
    · omega
    · exact hn (by exact_mod_cast h3)
  refine ⟨hq, ?_⟩
  rw [braiding_vermaVac_tmul _ hq hw x (K_smul_vermaVac _ (RootDatum.rootLattice C) (C.weight x)),
    Units.val_zpow_eq_zpow_val, Units.val_mk0]

end RatFunc

end VermaRMatrixSanity

end QuantumGroup
