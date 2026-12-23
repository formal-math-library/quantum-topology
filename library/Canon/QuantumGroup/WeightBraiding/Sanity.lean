/-
Tests for `Canon.QuantumGroup.WeightBraiding`: the braid elements, the R-matrix and the ribbon
twist on the natural modules of quantum `sl₂` and quantum `sl₃` and on the three-dimensional
module of quantum `sl₂`.
-/
import Canon.QuantumGroup.WeightBraiding
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.QuantumGroup.WeightData
import Canon.Lemmas.QuantumGroup.WeightDataDual
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Tests: braid elements, R-matrix and ribbon twist

In every ribbon Hopf algebra the ribbon twist of the balancing element and the universal
R-matrix is the inverse of the ribbon element (`ribbonTwist_balancingElement`).  Everything else
is computed over an arbitrary field `K`, with matrices as the algebras.

* Quantum `sl₂`, natural module (`nat2E`, `nat2F`, `nat2P`): the braid element is
  `x₀ ↦ -v x₁`, `x₁ ↦ x₀`; conjugation by it sends `E` to `-F K`; the R-matrix is the standard
  `4 × 4` matrix `s⁻¹ (v ∑ E_ii ⊗ E_ii + ∑_{i ≠ j} E_ii ⊗ E_jj + (v - v⁻¹) E₀₁ ⊗ E₁₀)` for
  `v = s²`; it intertwines the coproduct `Δ E = E ⊗ K + 1 ⊗ E` with its opposite; the ribbon
  twist is the scalar `s³ = q^(3/2)`.
* Quantum `sl₂`, three-dimensional module (`adj2E`, `adj2F`, `adj2P`), where the second divided
  powers act: the braid element is `x₀ ↦ v² x₂`, `x₁ ↦ -v² x₁`, `x₂ ↦ x₀`; conjugation by it
  again sends `E` to `-F K`; the R-matrix has the coefficient `v⁻¹ (v - v⁻¹) (v² - v⁻²)` at
  `E^(2) ⊗ F^(2)`; the ribbon twist is the scalar `s⁸ = q⁴`.
* Quantum `sl₃`, natural module (`nat3E`, `nat3F`, `nat3W`): the root vectors of the word
  `0, 1, 0` are the matrix units `E₀₁`, `E₀₂`, `E₁₂` (and their transposes); the R-matrix is the
  standard one of the vector representation; the ribbon twist is the scalar `s⁸ = q^(8/3)`.
* Quantum `sl₃`, the natural module and its dual (`dual3E`, `dual3F`, `dual3W`): here the factors
  of the three positive roots do not commute, and the R-matrix along `0, 1, 0` has the coefficient
  `-s⁻² v⁻¹ (v - v⁻¹)` at `E₀₂ ⊗ E₂₀` (the product in the opposite order would give
  `-s⁻² v (v - v⁻¹)`); it intertwines the coproduct of `E₀` and of `E₁` with its opposite.
-/

namespace QuantumGroup

namespace WeightBraiding

open TensorProduct QuantumGroup.WeightData

variable {K : Type*} [Field K]

/-! ### General evaluation -/

/-- When the divided powers vanish from `N` on, the braid element is a finite sum. -/
theorem braidElt_eq_sum {A : Type*} [Ring A] [Algebra K A] (v : Kˣ) (e f : ℕ → A) (P : ℤ → A)
    (N : ℕ) (he : ∀ n, N ≤ n → e n = 0) (hf : ∀ n, N ≤ n → f n = 0) :
    braidElt v e f P = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
      braidTerm v e f P a b c := by
  rw [braidElt]
  refine finsum_nat3_eq_sum_range (fun x : ℕ × ℕ × ℕ => braidTerm v e f P x.1 x.2.1 x.2.2) N ?_
  rintro a b c (h | h | h)
  · simp [braidTerm, he a h]
  · simp [braidTerm, hf b h]
  · simp [braidTerm, he c h]

/-- Conjugation by braid elements sends `0` to `0`. -/
theorem braidConj_zero {A : Type*} [Ring A] [Algebra K A] {I : Type*} (v : I → Kˣ)
    (e f : I → ℕ → A) (P : (I → ℤ) → A) (w : List I) : braidConj v e f P w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [braidConj] at ih ⊢
    rw [List.foldr_cons, ih, mul_zero, zero_mul]

/-- The element `∑ β g α` of an algebra, for a two-tensor `R = ∑ α ⊗ β` and an element `g`: the
formula of the twist `QuantumGroup.RestrictedUq.twist`, where `R` is the R-matrix of a module with
itself and `g` the action of `K_{2ρ}`.  It is written out here to compute it on matrices. -/
def ribbonTwist {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] (g : A)
    (R : A ⊗[k] A) : A :=
  LinearMap.mul' k A (TensorProduct.comm k A A ((g ⊗ₜ[k] (1 : A)) * R))

/-- The ribbon twist of a pure tensor `a ⊗ b` and a pivot `g` is `b g a`. -/
theorem ribbonTwist_tmul {A : Type*} [Ring A] [Algebra K A] (g a b : A) :
    ribbonTwist g (a ⊗ₜ[K] b) = b * g * a := by
  rw [ribbonTwist, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.comm_tmul,
    LinearMap.mul'_apply, one_mul, mul_assoc]

/-- In a ribbon Hopf algebra with universal R-matrix `R = ∑ α ⊗ β`, ribbon element `v` and
balancing element `g = u v⁻¹`, where `u = ∑ S(β) α` is the Drinfeld element, the ribbon twist
`∑ β g α` of `g` and `R` is the inverse of the ribbon element. -/
theorem ribbonTwist_balancingElement {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} {v : A} (hv : Hopf.IsRibbonElement k R v) :
    ribbonTwist (Hopf.balancingElement k R v) R = Ring.inverse v := by
  have hR := hv.toIsUniversalRMatrix
  have key : ∀ X : A ⊗[k] A, ribbonTwist (Hopf.balancingElement k R v) X =
      Hopf.drinfeldInvMap k X * Hopf.balancingElement k R v := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp [ribbonTwist]
    | tmul a b =>
      rw [ribbonTwist, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.comm_tmul,
        LinearMap.mul'_apply, one_mul, Hopf.drinfeldInvMap_tmul, mul_assoc]
      congr 1
      rw [Hopf.balancingElement, ← mul_assoc, hR.antipode_antipode_mul_drinfeldElement, mul_assoc,
        mul_assoc, Hopf.ringInverse_central hv.isUnit_ribbon hv.central a]
    | add x y hx hy =>
      rw [ribbonTwist] at hx hy ⊢
      rw [mul_add, map_add, map_add, hx, hy, map_add, add_mul]
  rw [key, Hopf.balancingElement, ← mul_assoc, Hopf.drinfeldElement_eq,
    hR.drinfeldInvMap_mul_drinfeldMap, one_mul]

/-! ### Quantum `sl₂`: the natural module -/

/-- The braid element of the natural module of quantum `sl₂`: `x₀ ↦ -v x₁`, `x₁ ↦ x₀`.  On the
highest weight vector `x₀`, of weight `1`, this is `(-1)^1 v^1 F x₀`. -/
theorem braidElt_nat2 (v : Kˣ) :
    braidElt v (nat2E K) (nat2F K) (nat2P K) =
      Matrix.single 0 1 1 - (v : K) • Matrix.single 1 0 1 := by
  rw [braidElt_eq_sum v _ _ _ 2 (fun n h => nat2E_of_two_le K h) (fun n h => nat2F_of_two_le K h)]
  simp [Finset.sum_range_succ, braidTerm, nat2E, nat2F, nat2P]
  abel

/-- The element written by the same formula for the exchanged data is `x₀ ↦ x₁`,
`x₁ ↦ -v⁻¹ x₀`. -/
theorem braidElt_inv_nat2 (v : Kˣ) :
    braidElt v⁻¹ (nat2F K) (nat2E K) (fun n => nat2P K (-n)) =
      Matrix.single 1 0 1 - (v : K)⁻¹ • Matrix.single 0 1 1 := by
  rw [braidElt_eq_sum v⁻¹ _ _ _ 2 (fun n h => nat2F_of_two_le K h)
    (fun n h => nat2E_of_two_le K h)]
  simp [Finset.sum_range_succ, braidTerm, nat2E, nat2F, nat2P]
  abel

/-- The two elements are inverse to each other on the natural module of quantum `sl₂`. -/
theorem braidElt_mul_inv_nat2 (v : Kˣ) :
    braidElt v (nat2E K) (nat2F K) (nat2P K) *
      braidElt v⁻¹ (nat2F K) (nat2E K) (fun n => nat2P K (-n)) = 1 := by
  rw [braidElt_nat2, braidElt_inv_nat2, one_eq_single_two]
  simp [sub_mul, mul_sub]

/-- The coordinate projections of the natural module of quantum `sl₂`. -/
theorem coordProj_nat2 (n : ℤ) : coordProj (nat2W K) 0 n = nat2P K n := by
  rw [coordProj, finsum_mem_eq_sum_filter _ nat2Weights _ (fun μ h => nat2W_of_notMem K h)]
  rw [Finset.sum_filter, nat2Weights, Finset.sum_pair (by decide)]
  simp only [nat2W, nat2P, Matrix.cons_val_zero]
  by_cases h1 : n = 1
  · subst h1
    simp
  · by_cases h2 : n = -1
    · subst h2
      simp
    · have h1' : ¬ (1 : ℤ) = n := fun h => h1 h.symm
      have h2' : ¬ (-1 : ℤ) = n := fun h => h2 h.symm
      simp [h1, h2, h1', h2']

/-- Conjugation by the braid element sends `E` to `-F K`: on the natural module of quantum
`sl₂`, where `K = diag(v, v⁻¹)`, this is `-v F`. -/
theorem braidConj_nat2_E (v : Kˣ) :
    braidConj (fun _ : Fin 1 => v) (fun _ => nat2E K) (fun _ => nat2F K) (nat2W K) [0]
        (nat2E K 1) =
      -(nat2F K 1 * ((v : K) • Matrix.single 0 0 1 + (v : K)⁻¹ • Matrix.single 1 1 1)) := by
  have hP : coordProj (nat2W K) 0 = nat2P K := funext coordProj_nat2
  simp only [braidConj, List.foldr_cons, List.foldr_nil, hP, braidElt_nat2, braidElt_inv_nat2]
  simp [nat2E, nat2F, sub_mul, mul_sub, mul_add]

/-- Conjugation by the braid element sends `F` to `-K⁻¹ E`: on the natural module of quantum
`sl₂` this is `-v⁻¹ E`. -/
theorem braidConj_nat2_F (v : Kˣ) :
    braidConj (fun _ : Fin 1 => v) (fun _ => nat2E K) (fun _ => nat2F K) (nat2W K) [0]
        (nat2F K 1) =
      -(((v : K)⁻¹ • Matrix.single 0 0 1 + (v : K) • Matrix.single 1 1 1) * nat2E K 1) := by
  have hP : coordProj (nat2W K) 0 = nat2P K := funext coordProj_nat2
  simp only [braidConj, List.foldr_cons, List.foldr_nil, hP, braidElt_nat2, braidElt_inv_nat2]
  simp [nat2E, nat2F, sub_mul, mul_sub, add_mul]

/-- The R-matrix of the natural module of quantum `sl₂` at `q = v = s²`, with `q^⟨λ, μ⟩` read
as `s^(λ μ)`: it is `s⁻¹ (v ∑ E_ii ⊗ E_ii + ∑_{i ≠ j} E_ii ⊗ E_jj + (v - v⁻¹) E₀₁ ⊗ E₁₀)`. -/
theorem rMatrix_nat2 (s : Kˣ) :
    rMatrixFormula (fun μ ν => ((s ^ (μ 0 * ν 0) : Kˣ) : K)) (fun _ : Fin 1 => s ^ 2)
      (fun _ => nat2E K) (fun _ => nat2F K) (nat2W K)
      (fun _ => nat2E K) (fun _ => nat2F K) (nat2W K) [0] =
    (s : K)⁻¹ • ((s : K) ^ 2 • (Matrix.single 0 0 1 ⊗ₜ[K] Matrix.single 0 0 1) +
      Matrix.single 0 0 1 ⊗ₜ[K] Matrix.single 1 1 1 +
      Matrix.single 1 1 1 ⊗ₜ[K] Matrix.single 0 0 1 +
      (s : K) ^ 2 • (Matrix.single 1 1 1 ⊗ₜ[K] Matrix.single 1 1 1) +
      ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) • (Matrix.single 0 1 1 ⊗ₜ[K] Matrix.single 1 0 1)) := by
  have hC := cartan_nat2 K (fun μ ν => ((s ^ (μ 0 * ν 0) : Kˣ) : K))
  beta_reduce at hC
  rw [rMatrixFormula, hC]
  simp only [List.length_singleton, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one]
  rw [finsum_nat_eq_sum_range _ 2]
  · simp [Finset.sum_range_succ, braidConj, nat2E, nat2F, qFactorial, qInt]
    simp only [Algebra.TensorProduct.one_def.symm, mul_add, mul_one,
      Algebra.TensorProduct.tmul_mul_tmul, smul_mul_assoc, mul_smul_comm, add_mul]
    simp [-Matrix.smul_single]
    match_scalars <;> field_simp
  · intro t ht
    simp [braidConj, nat2E_of_two_le K ht]

/-- The R-matrix of the natural module of quantum `sl₂` satisfies `R Δ(E) = Δᵒᵖ(E) R` for the
coproduct `Δ E = E ⊗ K + 1 ⊗ E`, where `K = diag(v, v⁻¹)`. -/
theorem rMatrix_nat2_mul_comul_E (s : Kˣ) :
    rMatrixFormula (fun μ ν => ((s ^ (μ 0 * ν 0) : Kˣ) : K)) (fun _ : Fin 1 => s ^ 2)
        (fun _ => nat2E K) (fun _ => nat2F K) (nat2W K)
        (fun _ => nat2E K) (fun _ => nat2F K) (nat2W K) [0] *
      (nat2E K 1 ⊗ₜ[K] ((s : K) ^ 2 • Matrix.single 0 0 1 + ((s : K) ^ 2)⁻¹ • Matrix.single 1 1 1) +
        1 ⊗ₜ[K] nat2E K 1) =
    (((s : K) ^ 2 • Matrix.single 0 0 1 + ((s : K) ^ 2)⁻¹ • Matrix.single 1 1 1) ⊗ₜ[K] nat2E K 1 +
        nat2E K 1 ⊗ₜ[K] 1) *
      rMatrixFormula (fun μ ν => ((s ^ (μ 0 * ν 0) : Kˣ) : K)) (fun _ : Fin 1 => s ^ 2)
        (fun _ => nat2E K) (fun _ => nat2F K) (nat2W K)
        (fun _ => nat2E K) (fun _ => nat2F K) (nat2W K) [0] := by
  rw [rMatrix_nat2, one_eq_single_two]
  simp only [nat2E, TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, smul_add]
  simp [-Matrix.smul_single]
  match_scalars <;> first | ring1 | (field_simp; ring1)

/-- The R-matrix of the natural module of quantum `sl₂` satisfies `R Δ(F) = Δᵒᵖ(F) R` for the
coproduct `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`. -/
theorem rMatrix_nat2_mul_comul_F (s : Kˣ) :
    rMatrixFormula (fun μ ν => ((s ^ (μ 0 * ν 0) : Kˣ) : K)) (fun _ : Fin 1 => s ^ 2)
        (fun _ => nat2E K) (fun _ => nat2F K) (nat2W K)
        (fun _ => nat2E K) (fun _ => nat2F K) (nat2W K) [0] *
      (nat2F K 1 ⊗ₜ[K] 1 +
        (((s : K) ^ 2)⁻¹ • Matrix.single 0 0 1 + (s : K) ^ 2 • Matrix.single 1 1 1) ⊗ₜ[K] nat2F K 1) =
    (1 ⊗ₜ[K] nat2F K 1 +
        nat2F K 1 ⊗ₜ[K] (((s : K) ^ 2)⁻¹ • Matrix.single 0 0 1 + (s : K) ^ 2 • Matrix.single 1 1 1)) *
      rMatrixFormula (fun μ ν => ((s ^ (μ 0 * ν 0) : Kˣ) : K)) (fun _ : Fin 1 => s ^ 2)
        (fun _ => nat2E K) (fun _ => nat2F K) (nat2W K)
        (fun _ => nat2E K) (fun _ => nat2F K) (nat2W K) [0] := by
  rw [rMatrix_nat2, one_eq_single_two]
  simp only [nat2F, TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, smul_add]
  simp [-Matrix.smul_single]
  match_scalars <;> first | ring1 | (field_simp; ring1)

/-- The ribbon twist of the natural module of quantum `sl₂`, for the pivot
`K_{2ρ} = diag(v, v⁻¹)`, is the scalar `s³ = q^(3/2) = q^⟨λ, λ + 2ρ⟩` for the highest weight
`λ` of the module. -/
theorem ribbonTwist_nat2 (s : Kˣ) :
    ribbonTwist ((s : K) ^ 2 • Matrix.single 0 0 1 + ((s : K) ^ 2)⁻¹ • Matrix.single 1 1 1)
      (rMatrixFormula (fun μ ν => ((s ^ (μ 0 * ν 0) : Kˣ) : K)) (fun _ : Fin 1 => s ^ 2)
        (fun _ => nat2E K) (fun _ => nat2F K) (nat2W K)
        (fun _ => nat2E K) (fun _ => nat2F K) (nat2W K) [0]) = (s : K) ^ 3 • 1 := by
  rw [rMatrix_nat2, ribbonTwist, one_eq_single_two]
  simp only [TensorProduct.tmul_add, TensorProduct.add_tmul,
    ← TensorProduct.smul_tmul', mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, smul_add, map_add, map_smul, TensorProduct.comm_tmul,
    LinearMap.mul'_apply]
  simp [-Matrix.smul_single]
  match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp

/-! ### Quantum `sl₂`: the three-dimensional module -/

/-- The braid element of the three-dimensional module of quantum `sl₂`: `x₀ ↦ v² x₂`,
`x₁ ↦ -v² x₁`, `x₂ ↦ x₀`.  On the highest weight vector `x₀`, of weight `2`, this is
`(-1)^2 v^2 F^(2) x₀`. -/
theorem braidElt_adj2 (v : Kˣ) :
    braidElt v (adj2E K ((v : K) + (v : K)⁻¹)) (adj2F K ((v : K) + (v : K)⁻¹)) (adj2P K) =
      (v : K) ^ 2 • Matrix.single 2 0 1 - (v : K) ^ 2 • Matrix.single 1 1 1 +
        Matrix.single 0 2 1 := by
  rw [braidElt_eq_sum v _ _ _ 3 (fun n h => adj2E_of_three_le K _ h)
    (fun n h => adj2F_of_three_le K _ h)]
  simp [Finset.sum_range_succ, braidTerm, adj2E, adj2F, adj2P, -Matrix.smul_single, add_mul,
    mul_add]
  match_scalars <;> first | ring1 | (field_simp; ring1)

/-- The element written by the same formula for the exchanged data, on the three-dimensional
module of quantum `sl₂`: `x₀ ↦ x₂`, `x₁ ↦ -v⁻² x₁`, `x₂ ↦ v⁻² x₀`. -/
theorem braidElt_inv_adj2 (v : Kˣ) :
    braidElt v⁻¹ (adj2F K ((v : K) + (v : K)⁻¹)) (adj2E K ((v : K) + (v : K)⁻¹))
        (fun n => adj2P K (-n)) =
      ((v : K) ^ 2)⁻¹ • Matrix.single 0 2 1 - ((v : K) ^ 2)⁻¹ • Matrix.single 1 1 1 +
        Matrix.single 2 0 1 := by
  rw [braidElt_eq_sum v⁻¹ _ _ _ 3 (fun n h => adj2F_of_three_le K _ h)
    (fun n h => adj2E_of_three_le K _ h)]
  simp [Finset.sum_range_succ, braidTerm, adj2E, adj2F, adj2P, -Matrix.smul_single, add_mul,
    mul_add]
  match_scalars <;> first | ring1 | (field_simp; ring1)

/-- The two elements are inverse to each other on the three-dimensional module of quantum
`sl₂`. -/
theorem braidElt_mul_inv_adj2 (v : Kˣ) :
    braidElt v (adj2E K ((v : K) + (v : K)⁻¹)) (adj2F K ((v : K) + (v : K)⁻¹)) (adj2P K) *
      braidElt v⁻¹ (adj2F K ((v : K) + (v : K)⁻¹)) (adj2E K ((v : K) + (v : K)⁻¹))
        (fun n => adj2P K (-n)) = 1 := by
  rw [braidElt_adj2, braidElt_inv_adj2, one_eq_single_three]
  simp [sub_mul, mul_sub, add_mul, mul_add]
  abel

/-- The coordinate projections of the three-dimensional module of quantum `sl₂`. -/
theorem coordProj_adj2 (n : ℤ) : coordProj (adj2W K) 0 n = adj2P K n := by
  rw [coordProj, finsum_mem_eq_sum_filter _ adj2Weights _ (fun μ h => adj2W_of_notMem K h)]
  rw [Finset.sum_filter, adj2Weights, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [adj2W, adj2P, Matrix.cons_val_zero]
  by_cases h1 : n = 2
  · subst h1
    simp
  · by_cases h2 : n = 0
    · subst h2
      simp
    · by_cases h3 : n = -2
      · subst h3
        simp
      · have h1' : ¬ (2 : ℤ) = n := fun h => h1 h.symm
        have h2' : ¬ (0 : ℤ) = n := fun h => h2 h.symm
        have h3' : ¬ (-2 : ℤ) = n := fun h => h3 h.symm
        simp [h1, h2, h3, h1', h2', h3']

/-- Conjugation by the braid element sends `E` to `-F K` on the three-dimensional module of
quantum `sl₂`, where `K = diag(v², 1, v⁻²)`.  Here the square of the braid element is not a
scalar, so the side on which the inverse stands matters. -/
theorem braidConj_adj2_E (v : Kˣ) :
    braidConj (fun _ : Fin 1 => v) (fun _ => adj2E K ((v : K) + (v : K)⁻¹))
        (fun _ => adj2F K ((v : K) + (v : K)⁻¹)) (adj2W K) [0]
        (adj2E K ((v : K) + (v : K)⁻¹) 1) =
      -(adj2F K ((v : K) + (v : K)⁻¹) 1 *
        ((v : K) ^ 2 • Matrix.single 0 0 1 + Matrix.single 1 1 1 +
          ((v : K) ^ 2)⁻¹ • Matrix.single 2 2 1)) := by
  have hP : coordProj (adj2W K) 0 = adj2P K := funext coordProj_adj2
  simp only [braidConj, List.foldr_cons, List.foldr_nil, hP, braidElt_adj2, braidElt_inv_adj2]
  simp [adj2E, adj2F, sub_mul, mul_sub, mul_add, add_mul, -Matrix.smul_single]
  match_scalars
  field_simp

/-- The R-matrix of the three-dimensional module of quantum `sl₂` at `q = v = s²`.  The second
divided powers contribute the term `v³ (1 - v⁻²)² [2]_v E^(2) ⊗ F^(2)`, which the diagonal factor,
standing on the left, multiplies by `s^(2 · (-2)) = v⁻²`: the coefficient of `E₀₂ ⊗ E₂₀` is
`v⁻¹ (v - v⁻¹) (v² - v⁻²)`. -/
theorem rMatrix_adj2 (s : Kˣ) :
    rMatrixFormula (fun μ ν => ((s ^ (μ 0 * ν 0) : Kˣ) : K)) (fun _ : Fin 1 => s ^ 2)
      (fun _ => adj2E K ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹))
      (fun _ => adj2F K ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹)) (adj2W K)
      (fun _ => adj2E K ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹))
      (fun _ => adj2F K ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹)) (adj2W K) [0] =
    (s : K) ^ 4 • (Matrix.single 0 0 1 ⊗ₜ[K] Matrix.single 0 0 1 +
      Matrix.single 2 2 1 ⊗ₜ[K] Matrix.single 2 2 1) +
    ((s : K) ^ 4)⁻¹ • (Matrix.single 0 0 1 ⊗ₜ[K] Matrix.single 2 2 1 +
      Matrix.single 2 2 1 ⊗ₜ[K] Matrix.single 0 0 1) +
    (Matrix.single 0 0 1 ⊗ₜ[K] Matrix.single 1 1 1 + Matrix.single 1 1 1 ⊗ₜ[K] Matrix.single 0 0 1 +
      Matrix.single 1 1 1 ⊗ₜ[K] Matrix.single 1 1 1 + Matrix.single 1 1 1 ⊗ₜ[K] Matrix.single 2 2 1 +
      Matrix.single 2 2 1 ⊗ₜ[K] Matrix.single 1 1 1) +
    ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) •
      (((s : K) ^ 2 + ((s : K) ^ 2)⁻¹) • (Matrix.single 0 1 1 ⊗ₜ[K] Matrix.single 1 0 1) +
      (((s : K) ^ 4)⁻¹ * ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹) ^ 2) •
        (Matrix.single 0 1 1 ⊗ₜ[K] Matrix.single 2 1 1) +
      Matrix.single 1 2 1 ⊗ₜ[K] Matrix.single 1 0 1 +
      ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹) • (Matrix.single 1 2 1 ⊗ₜ[K] Matrix.single 2 1 1)) +
    (((s : K) ^ 2)⁻¹ * ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) * ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹)) •
      (Matrix.single 0 2 1 ⊗ₜ[K] Matrix.single 2 0 1) := by
  have hC := cartan_adj2 K (fun μ ν => ((s ^ (μ 0 * ν 0) : Kˣ) : K))
  beta_reduce at hC
  rw [rMatrixFormula, hC]
  simp only [List.length_singleton, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one]
  rw [finsum_nat_eq_sum_range _ 3]
  · simp [Finset.sum_range_succ, braidConj, adj2E, adj2F, qFactorial_two, qFactorial_one,
      qFactorial_zero, -Matrix.smul_single]
    simp only [Algebra.TensorProduct.one_def.symm, mul_add, mul_one, TensorProduct.tmul_add,
      TensorProduct.add_tmul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      Algebra.TensorProduct.tmul_mul_tmul, smul_mul_assoc, mul_smul_comm, add_mul, smul_add]
    simp [-Matrix.smul_single]
    match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp
  · intro t ht
    simp [braidConj, adj2E_of_three_le K _ ht]

/-- The ribbon twist of the three-dimensional module of quantum `sl₂`, for the pivot
`K_{2ρ} = diag(v², 1, v⁻²)`, is the scalar `s⁸ = q⁴ = q^⟨λ, λ + 2ρ⟩` for the highest weight
`λ` of the module. -/
theorem ribbonTwist_adj2 (s : Kˣ) :
    ribbonTwist ((s : K) ^ 4 • Matrix.single 0 0 1 + Matrix.single 1 1 1 +
        ((s : K) ^ 4)⁻¹ • Matrix.single 2 2 1)
      (rMatrixFormula (fun μ ν => ((s ^ (μ 0 * ν 0) : Kˣ) : K)) (fun _ : Fin 1 => s ^ 2)
        (fun _ => adj2E K ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹))
        (fun _ => adj2F K ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹)) (adj2W K)
        (fun _ => adj2E K ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹))
        (fun _ => adj2F K ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹)) (adj2W K) [0]) =
      (s : K) ^ 8 • 1 := by
  rw [rMatrix_adj2, ribbonTwist, one_eq_single_three]
  simp only [TensorProduct.tmul_add, TensorProduct.add_tmul,
    ← TensorProduct.smul_tmul', mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, smul_add, map_add, map_smul, TensorProduct.comm_tmul,
    LinearMap.mul'_apply]
  simp [-Matrix.smul_single]
  match_scalars <;> first | ring1 | (field_simp; ring1)

/-! ### Quantum `sl₃`: the natural module -/

/-- The coordinate projections of the natural module of quantum `sl₃`. -/
theorem coordProj_nat3 (i : Fin 2) (n : ℤ) :
    coordProj (nat3W K) i n = ∑ μ ∈ nat3Weights with μ i = n, nat3W K μ := by
  rw [coordProj, finsum_mem_eq_sum_filter _ nat3Weights _ (fun μ h => nat3W_of_notMem K h)]

/-- The first braid element of the natural module of quantum `sl₃`: `x₀ ↦ -v x₁`, `x₁ ↦ x₀`,
`x₂ ↦ x₂`. -/
theorem braidElt_nat3_zero (v : Kˣ) :
    braidElt v (nat3E K 0) (nat3F K 0) (coordProj (nat3W K) 0) =
      Matrix.single 2 2 1 + Matrix.single 0 1 1 - (v : K) • Matrix.single 1 0 1 := by
  rw [braidElt_eq_sum v _ _ _ 2 (fun n h => nat3E_of_two_le K 0 h)
    (fun n h => nat3F_of_two_le K 0 h)]
  simp [Finset.sum_range_succ, braidTerm, nat3E, nat3F, coordProj_nat3, nat3Weights,
    Finset.sum_filter, nat3W, -Matrix.smul_single]
  abel

/-- The second braid element of the natural module of quantum `sl₃`: `x₀ ↦ x₀`, `x₁ ↦ -v x₂`,
`x₂ ↦ x₁`. -/
theorem braidElt_nat3_one (v : Kˣ) :
    braidElt v (nat3E K 1) (nat3F K 1) (coordProj (nat3W K) 1) =
      Matrix.single 0 0 1 + Matrix.single 1 2 1 - (v : K) • Matrix.single 2 1 1 := by
  rw [braidElt_eq_sum v _ _ _ 2 (fun n h => nat3E_of_two_le K 1 h)
    (fun n h => nat3F_of_two_le K 1 h)]
  simp [Finset.sum_range_succ, braidTerm, nat3E, nat3F, coordProj_nat3, nat3Weights,
    Finset.sum_filter, nat3W, -Matrix.smul_single]
  abel

/-- The inverse of the first braid element of the natural module of quantum `sl₃`. -/
theorem braidElt_inv_nat3_zero (v : Kˣ) :
    braidElt v⁻¹ (nat3F K 0) (nat3E K 0) (fun n => coordProj (nat3W K) 0 (-n)) =
      Matrix.single 2 2 1 + Matrix.single 1 0 1 - (v : K)⁻¹ • Matrix.single 0 1 1 := by
  rw [braidElt_eq_sum v⁻¹ _ _ _ 2 (fun n h => nat3F_of_two_le K 0 h)
    (fun n h => nat3E_of_two_le K 0 h)]
  simp [Finset.sum_range_succ, braidTerm, nat3E, nat3F, coordProj_nat3, nat3Weights,
    Finset.sum_filter, nat3W, -Matrix.smul_single]
  abel

/-- The inverse of the second braid element of the natural module of quantum `sl₃`. -/
theorem braidElt_inv_nat3_one (v : Kˣ) :
    braidElt v⁻¹ (nat3F K 1) (nat3E K 1) (fun n => coordProj (nat3W K) 1 (-n)) =
      Matrix.single 0 0 1 + Matrix.single 2 1 1 - (v : K)⁻¹ • Matrix.single 1 2 1 := by
  rw [braidElt_eq_sum v⁻¹ _ _ _ 2 (fun n h => nat3F_of_two_le K 1 h)
    (fun n h => nat3E_of_two_le K 1 h)]
  simp [Finset.sum_range_succ, braidTerm, nat3E, nat3F, coordProj_nat3, nat3Weights,
    Finset.sum_filter, nat3W, -Matrix.smul_single]
  abel

/-- Conjugation along a word on the natural module of quantum `sl₃`, through the explicit braid
elements. -/
theorem braidConj_nat3 (v : Kˣ) (w : List (Fin 2)) (x : Matrix (Fin 3) (Fin 3) K) :
    braidConj (fun _ => v) (nat3E K) (nat3F K) (nat3W K) w x =
      w.foldr (fun i y =>
        (if i = 0 then Matrix.single 2 2 1 + Matrix.single 0 1 1 - (v : K) • Matrix.single 1 0 1
          else Matrix.single 0 0 1 + Matrix.single 1 2 1 - (v : K) • Matrix.single 2 1 1) * y *
        (if i = 0 then Matrix.single 2 2 1 + Matrix.single 1 0 1 - (v : K)⁻¹ • Matrix.single 0 1 1
          else Matrix.single 0 0 1 + Matrix.single 2 1 1 - (v : K)⁻¹ • Matrix.single 1 2 1)) x := by
  rw [braidConj]
  congr 1
  funext i y
  fin_cases i
  · simp [braidElt_nat3_zero, braidElt_inv_nat3_zero]
  · simp [braidElt_nat3_one, braidElt_inv_nat3_one]

/-- Conjugation along any word fixes the identity on the natural module of quantum `sl₃`: the
two elements of each index are inverse to each other. -/
theorem braidConj_nat3_one (v : Kˣ) (w : List (Fin 2)) :
    braidConj (fun _ => v) (nat3E K) (nat3F K) (nat3W K) w 1 = 1 := by
  rw [braidConj_nat3]
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [List.foldr_cons, ih, mul_one]
    fin_cases j
    · simp [one_eq_single_three, sub_mul, mul_sub, add_mul, mul_add]
      abel
    · simp [one_eq_single_three, sub_mul, mul_sub, add_mul, mul_add]

/-- The root vector `T₀(E₁)` of the non-simple positive root of `sl₃` is the matrix unit
`E₀₂` on the natural module. -/
theorem braidConj_nat3_E (v : Kˣ) :
    braidConj (fun _ => v) (nat3E K) (nat3F K) (nat3W K) [0] (nat3E K 1 1) =
      Matrix.single 0 2 1 := by
  rw [braidConj_nat3]
  simp [nat3E, sub_mul, mul_sub, add_mul, mul_add, -Matrix.smul_single]

/-- The root vector `T₀(F₁)` of the non-simple negative root of `sl₃` is the matrix unit
`E₂₀` on the natural module. -/
theorem braidConj_nat3_F (v : Kˣ) :
    braidConj (fun _ => v) (nat3E K) (nat3F K) (nat3W K) [0] (nat3F K 1 1) =
      Matrix.single 2 0 1 := by
  rw [braidConj_nat3]
  simp [nat3F, sub_mul, mul_sub, add_mul, mul_add, -Matrix.smul_single]

/-- The last root vector of the word `0, 1, 0`: `T₀ T₁ (E₀) = E₁`, the matrix unit `E₁₂` on
the natural module of quantum `sl₃`. -/
theorem braidConj_nat3_E_last (v : Kˣ) :
    braidConj (fun _ => v) (nat3E K) (nat3F K) (nat3W K) [0, 1] (nat3E K 0 1) =
      Matrix.single 1 2 1 := by
  rw [braidConj_nat3]
  simp [nat3E, sub_mul, mul_sub, add_mul, mul_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The last negative root vector of the word `0, 1, 0`: `T₀ T₁ (F₀) = F₁`, the matrix unit
`E₂₁` on the natural module of quantum `sl₃`. -/
theorem braidConj_nat3_F_last (v : Kˣ) :
    braidConj (fun _ => v) (nat3E K) (nat3F K) (nat3W K) [0, 1] (nat3F K 0 1) =
      Matrix.single 2 1 1 := by
  rw [braidConj_nat3]
  simp [nat3F, sub_mul, mul_sub, add_mul, mul_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The R-matrix of the natural module of quantum `sl₃` at `q = v = s³`, along the reduced
word `0, 1, 0` of the longest element, with `q^⟨λ, μ⟩` read as
`s^(2 λ₀ μ₀ + λ₀ μ₁ + λ₁ μ₀ + 2 λ₁ μ₁)`: it is the standard R-matrix of the vector
representation, `s⁻¹ (v ∑ E_ii ⊗ E_ii + ∑_{i ≠ j} E_ii ⊗ E_jj + (v - v⁻¹) ∑_{i < j} E_ij ⊗ E_ji)`. -/
theorem rMatrix_nat3 (s : Kˣ) :
    rMatrixFormula (fun μ ν =>
        ((s ^ (2 * μ 0 * ν 0 + μ 0 * ν 1 + μ 1 * ν 0 + 2 * μ 1 * ν 1) : Kˣ) : K))
      (fun _ : Fin 2 => s ^ 3)
      (nat3E K) (nat3F K) (nat3W K) (nat3E K) (nat3F K) (nat3W K) [0, 1, 0] =
    (s : K)⁻¹ • ((s : K) ^ 3 • (Matrix.single 0 0 1 ⊗ₜ[K] Matrix.single 0 0 1 +
        Matrix.single 1 1 1 ⊗ₜ[K] Matrix.single 1 1 1 +
        Matrix.single 2 2 1 ⊗ₜ[K] Matrix.single 2 2 1) +
      (Matrix.single 0 0 1 ⊗ₜ[K] Matrix.single 1 1 1 +
        Matrix.single 0 0 1 ⊗ₜ[K] Matrix.single 2 2 1 +
        Matrix.single 1 1 1 ⊗ₜ[K] Matrix.single 0 0 1 +
        Matrix.single 1 1 1 ⊗ₜ[K] Matrix.single 2 2 1 +
        Matrix.single 2 2 1 ⊗ₜ[K] Matrix.single 0 0 1 +
        Matrix.single 2 2 1 ⊗ₜ[K] Matrix.single 1 1 1) +
      ((s : K) ^ 3 - ((s : K) ^ 3)⁻¹) • (Matrix.single 0 1 1 ⊗ₜ[K] Matrix.single 1 0 1 +
        Matrix.single 0 2 1 ⊗ₜ[K] Matrix.single 2 0 1 +
        Matrix.single 1 2 1 ⊗ₜ[K] Matrix.single 2 1 1)) := by
  have hC := cartan_nat3 K (fun μ ν =>
    ((s ^ (2 * μ 0 * ν 0 + μ 0 * ν 1 + μ 1 * ν 0 + 2 * μ 1 * ν 1) : Kˣ) : K))
  beta_reduce at hC
  rw [rMatrixFormula, hC]
  have hsum : ∀ (w : List (Fin 2)) (i : Fin 2),
      (∑ᶠ t : ℕ, ((((s ^ 3) ^ (t * (t + 1) / 2) : Kˣ) : K) *
          (1 - (((s ^ 3) ^ (-2 : ℤ) : Kˣ) : K)) ^ t * qFactorial (s ^ 3) t) •
        (braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) w (nat3E K i t) ⊗ₜ[K]
          braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) w (nat3F K i t))) =
      ∑ t ∈ Finset.range 2, ((((s ^ 3) ^ (t * (t + 1) / 2) : Kˣ) : K) *
          (1 - (((s ^ 3) ^ (-2 : ℤ) : Kˣ) : K)) ^ t * qFactorial (s ^ 3) t) •
        (braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) w (nat3E K i t) ⊗ₜ[K]
          braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) w (nat3F K i t)) := by
    intro w i
    refine finsum_nat_eq_sum_range _ 2 ?_
    intro t ht
    rw [nat3E_of_two_le K i ht, braidConj_zero, TensorProduct.zero_tmul, smul_zero]
  simp only [List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, hsum]
  clear hsum hC
  have e1 : braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) [0] (nat3E K 1 1) =
      Matrix.single 0 2 1 := braidConj_nat3_E (s ^ 3)
  have f1 : braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) [0] (nat3F K 1 1) =
      Matrix.single 2 0 1 := braidConj_nat3_F (s ^ 3)
  have e2 : braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) [0, 1] (nat3E K 0 1) =
      Matrix.single 1 2 1 := braidConj_nat3_E_last (s ^ 3)
  have f2 : braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) [0, 1] (nat3F K 0 1) =
      Matrix.single 2 1 1 := braidConj_nat3_F_last (s ^ 3)
  have one1 : ∀ w : List (Fin 2),
      braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) w 1 = 1 :=
    braidConj_nat3_one (s ^ 3)
  have e0 : ∀ i, nat3E K i 0 = 1 := fun _ => rfl
  have f0 : ∀ i, nat3F K i 0 = 1 := fun _ => rfl
  have e01 : nat3E K 0 1 = Matrix.single 0 1 1 := rfl
  have f01 : nat3F K 0 1 = Matrix.single 1 0 1 := rfl
  have hnil : ∀ x, braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) [] x = x :=
    fun _ => rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fin.val_zero, Fin.val_succ,
    List.take_zero, List.take_succ_cons, List.get_eq_getElem, List.getElem_cons_zero,
    List.getElem_cons_succ, Nat.reduceAdd, e0, f0, one1, e1, f1, e2, f2, hnil]
  simp only [e01, f01]
  simp [qFactorial, qInt, -Matrix.smul_single]
  simp only [Algebra.TensorProduct.one_def.symm, mul_add, add_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, smul_mul_assoc, mul_smul_comm, smul_add]
  simp [-Matrix.smul_single]
  match_scalars <;> field_simp

/-- The ribbon twist of the natural module of quantum `sl₃`, for the pivot
`K_{2ρ} = diag(v², 1, v⁻²)`, is the scalar `s⁸ = q^(8/3) = q^⟨λ, λ + 2ρ⟩` for the highest
weight `λ` of the module. -/
theorem ribbonTwist_nat3 (s : Kˣ) :
    ribbonTwist ((s : K) ^ 6 • Matrix.single 0 0 1 + Matrix.single 1 1 1 +
        ((s : K) ^ 6)⁻¹ • Matrix.single 2 2 1)
      (rMatrixFormula (fun μ ν =>
          ((s ^ (2 * μ 0 * ν 0 + μ 0 * ν 1 + μ 1 * ν 0 + 2 * μ 1 * ν 1) : Kˣ) : K))
        (fun _ : Fin 2 => s ^ 3)
        (nat3E K) (nat3F K) (nat3W K) (nat3E K) (nat3F K) (nat3W K) [0, 1, 0]) =
      (s : K) ^ 8 • 1 := by
  rw [rMatrix_nat3, ribbonTwist, one_eq_single_three]
  simp only [TensorProduct.tmul_add, TensorProduct.add_tmul,
    ← TensorProduct.smul_tmul', mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, smul_add, map_add, map_smul, TensorProduct.comm_tmul,
    LinearMap.mul'_apply]
  simp [-Matrix.smul_single]
  match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp

/-! ### Quantum `sl₃`: the natural module and its dual -/

/-- The coordinate projections of the dual are those of the natural module for the other
index. -/
theorem coordProj_dual3 (i : Fin 2) (n : ℤ) :
    coordProj (dual3W K) i n = coordProj (nat3W K) i.rev n := by
  rw [coordProj, coordProj]
  refine finsum_mem_eq_of_bijOn (fun μ : Fin 2 → ℤ => μ ∘ Fin.rev) ⟨?_, ?_, ?_⟩ fun μ _ => rfl
  · intro μ hμ
    simpa using hμ
  · intro μ _ ν _ h
    funext j
    simpa using congrFun h j.rev
  · intro ν hν
    refine ⟨ν ∘ Fin.rev, ?_, ?_⟩
    · simpa using hν
    · funext j
      simp

/-- Conjugation by the braid elements of the dual along a word is conjugation by the braid
elements of the natural module along the word with the two indices exchanged. -/
theorem braidConj_dual3 (v : Kˣ) (w : List (Fin 2)) (x : Matrix (Fin 3) (Fin 3) K) :
    braidConj (fun _ => v) (dual3E K) (dual3F K) (dual3W K) w x =
      braidConj (fun _ => v) (nat3E K) (nat3F K) (nat3W K) (w.map Fin.rev) x := by
  rw [braidConj, braidConj, List.foldr_map]
  congr 1
  funext i y
  have h1 : coordProj (dual3W K) i = coordProj (nat3W K) i.rev :=
    funext fun n => coordProj_dual3 i n
  rw [h1]
  rfl

/-- The root vector `T₀(F₁)` of the dual: `-v` times the matrix unit `E₂₀`. -/
theorem braidConj_dual3_F (v : Kˣ) :
    braidConj (fun _ => v) (dual3E K) (dual3F K) (dual3W K) [0] (dual3F K 1 1) =
      -((v : K) • Matrix.single 2 0 1) := by
  rw [braidConj_dual3, braidConj_nat3]
  simp [dual3F, nat3F, sub_mul, mul_sub, add_mul, mul_add, -Matrix.smul_single]

/-- The last negative root vector of the word `0, 1, 0` on the dual: `T₀ T₁ (F₀) = F₁`, the
matrix unit `E₁₀`. -/
theorem braidConj_dual3_F_last (v : Kˣ) :
    braidConj (fun _ => v) (dual3E K) (dual3F K) (dual3W K) [0, 1] (dual3F K 0 1) =
      Matrix.single 1 0 1 := by
  rw [braidConj_dual3, braidConj_nat3]
  simp [dual3F, nat3F, sub_mul, mul_sub, add_mul, mul_add]

/-- Conjugation along any word fixes the identity on the dual. -/
theorem braidConj_dual3_one (v : Kˣ) (w : List (Fin 2)) :
    braidConj (fun _ => v) (dual3E K) (dual3F K) (dual3W K) w 1 = 1 := by
  rw [braidConj_dual3, braidConj_nat3_one]

/-- The R-matrix of the natural module of quantum `sl₃` and its dual at `q = v = s³`, along the
reduced word `0, 1, 0`.  Here the root vector factors do not commute: the factors of the first
and of the last root multiply to `c² E₀₂ ⊗ E₂₀`, `c = v - v⁻¹`, which with the term `-v c` of the
middle root gives the coefficient `-v⁻¹ c`; the product in the opposite order would give
`-v c`. -/
theorem rMatrix_nat3_dual3 (s : Kˣ) :
    rMatrixFormula (fun μ ν =>
        ((s ^ (2 * μ 0 * ν 0 + μ 0 * ν 1 + μ 1 * ν 0 + 2 * μ 1 * ν 1) : Kˣ) : K))
      (fun _ : Fin 2 => s ^ 3)
      (nat3E K) (nat3F K) (nat3W K) (dual3E K) (dual3F K) (dual3W K) [0, 1, 0] =
    (s : K) • (Matrix.single 0 0 1 ⊗ₜ[K] Matrix.single 0 0 1 +
        Matrix.single 0 0 1 ⊗ₜ[K] Matrix.single 1 1 1 +
        Matrix.single 1 1 1 ⊗ₜ[K] Matrix.single 0 0 1 +
        Matrix.single 1 1 1 ⊗ₜ[K] Matrix.single 2 2 1 +
        Matrix.single 2 2 1 ⊗ₜ[K] Matrix.single 1 1 1 +
        Matrix.single 2 2 1 ⊗ₜ[K] Matrix.single 2 2 1) +
      ((s : K) ^ 2)⁻¹ • (Matrix.single 0 0 1 ⊗ₜ[K] Matrix.single 2 2 1 +
        Matrix.single 1 1 1 ⊗ₜ[K] Matrix.single 1 1 1 +
        Matrix.single 2 2 1 ⊗ₜ[K] Matrix.single 0 0 1) +
      (((s : K) ^ 2)⁻¹ * ((s : K) ^ 3 - ((s : K) ^ 3)⁻¹)) •
        (Matrix.single 0 1 1 ⊗ₜ[K] Matrix.single 2 1 1 +
          Matrix.single 1 2 1 ⊗ₜ[K] Matrix.single 1 0 1) -
      (((s : K) ^ 2)⁻¹ * ((s : K) ^ 3)⁻¹ * ((s : K) ^ 3 - ((s : K) ^ 3)⁻¹)) •
        (Matrix.single 0 2 1 ⊗ₜ[K] Matrix.single 2 0 1) := by
  have hC := cartan_nat3_dual3 K (fun μ ν =>
    ((s ^ (2 * μ 0 * ν 0 + μ 0 * ν 1 + μ 1 * ν 0 + 2 * μ 1 * ν 1) : Kˣ) : K))
  beta_reduce at hC
  rw [rMatrixFormula, hC]
  have hsum : ∀ (w : List (Fin 2)) (i : Fin 2),
      (∑ᶠ t : ℕ, ((((s ^ 3) ^ (t * (t + 1) / 2) : Kˣ) : K) *
          (1 - (((s ^ 3) ^ (-2 : ℤ) : Kˣ) : K)) ^ t * qFactorial (s ^ 3) t) •
        (braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) w (nat3E K i t) ⊗ₜ[K]
          braidConj (fun _ => s ^ 3) (dual3E K) (dual3F K) (dual3W K) w (dual3F K i t))) =
      ∑ t ∈ Finset.range 2, ((((s ^ 3) ^ (t * (t + 1) / 2) : Kˣ) : K) *
          (1 - (((s ^ 3) ^ (-2 : ℤ) : Kˣ) : K)) ^ t * qFactorial (s ^ 3) t) •
        (braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) w (nat3E K i t) ⊗ₜ[K]
          braidConj (fun _ => s ^ 3) (dual3E K) (dual3F K) (dual3W K) w (dual3F K i t)) := by
    intro w i
    refine finsum_nat_eq_sum_range _ 2 ?_
    intro t ht
    rw [nat3E_of_two_le K i ht, braidConj_zero, TensorProduct.zero_tmul, smul_zero]
  simp only [List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, hsum]
  clear hsum hC
  have e1 : braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) [0] (nat3E K 1 1) =
      Matrix.single 0 2 1 := braidConj_nat3_E (s ^ 3)
  have f1 : braidConj (fun _ => s ^ 3) (dual3E K) (dual3F K) (dual3W K) [0] (dual3F K 1 1) =
      -(((s ^ 3 : Kˣ) : K) • Matrix.single 2 0 1) := braidConj_dual3_F (s ^ 3)
  have e2 : braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) [0, 1] (nat3E K 0 1) =
      Matrix.single 1 2 1 := braidConj_nat3_E_last (s ^ 3)
  have f2 : braidConj (fun _ => s ^ 3) (dual3E K) (dual3F K) (dual3W K) [0, 1] (dual3F K 0 1) =
      Matrix.single 1 0 1 := braidConj_dual3_F_last (s ^ 3)
  have one1 : ∀ w : List (Fin 2),
      braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) w 1 = 1 :=
    braidConj_nat3_one (s ^ 3)
  have one2 : ∀ w : List (Fin 2),
      braidConj (fun _ => s ^ 3) (dual3E K) (dual3F K) (dual3W K) w 1 = 1 :=
    braidConj_dual3_one (s ^ 3)
  have e0 : ∀ i, nat3E K i 0 = 1 := fun _ => rfl
  have f0 : ∀ i, dual3F K i 0 = 1 := fun _ => rfl
  have e01 : nat3E K 0 1 = Matrix.single 0 1 1 := rfl
  have f01 : dual3F K 0 1 = Matrix.single 2 1 1 := rfl
  have hnil : ∀ x, braidConj (fun _ => s ^ 3) (nat3E K) (nat3F K) (nat3W K) [] x = x :=
    fun _ => rfl
  have hnil' : ∀ x, braidConj (fun _ => s ^ 3) (dual3E K) (dual3F K) (dual3W K) [] x = x :=
    fun _ => rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fin.val_zero, Fin.val_succ,
    List.take_zero, List.take_succ_cons, List.get_eq_getElem, List.getElem_cons_zero,
    List.getElem_cons_succ, Nat.reduceAdd, e0, f0, one1, one2, e1, f1, e2, f2, hnil, hnil']
  simp only [e01, f01]
  simp [qFactorial, qInt, -Matrix.smul_single]
  simp only [Algebra.TensorProduct.one_def.symm, mul_add, add_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, smul_mul_assoc, mul_smul_comm, smul_add,
    TensorProduct.tmul_neg, TensorProduct.tmul_smul, mul_neg, neg_mul, smul_neg]
  simp [-Matrix.smul_single]
  match_scalars <;> first | (field_simp; ring1) | field_simp

/-- The R-matrix of the natural module of quantum `sl₃` and its dual satisfies
`R Δ(E₀) = Δᵒᵖ(E₀) R` for the coproduct `Δ E = E ⊗ K + 1 ⊗ E`, where `K₀` is `diag(v, v⁻¹, 1)` on
the natural module and `diag(1, v, v⁻¹)` on its dual. -/
theorem rMatrix_nat3_dual3_mul_comul_E_zero (s : Kˣ) :
    rMatrixFormula (fun μ ν =>
          ((s ^ (2 * μ 0 * ν 0 + μ 0 * ν 1 + μ 1 * ν 0 + 2 * μ 1 * ν 1) : Kˣ) : K))
        (fun _ : Fin 2 => s ^ 3)
        (nat3E K) (nat3F K) (nat3W K) (dual3E K) (dual3F K) (dual3W K) [0, 1, 0] *
      (nat3E K 0 1 ⊗ₜ[K] (Matrix.single 0 0 1 + (s : K) ^ 3 • Matrix.single 1 1 1 +
          ((s : K) ^ 3)⁻¹ • Matrix.single 2 2 1) + 1 ⊗ₜ[K] dual3E K 0 1) =
    (((s : K) ^ 3 • Matrix.single 0 0 1 + ((s : K) ^ 3)⁻¹ • Matrix.single 1 1 1 +
          Matrix.single 2 2 1) ⊗ₜ[K] dual3E K 0 1 + nat3E K 0 1 ⊗ₜ[K] 1) *
      rMatrixFormula (fun μ ν =>
          ((s ^ (2 * μ 0 * ν 0 + μ 0 * ν 1 + μ 1 * ν 0 + 2 * μ 1 * ν 1) : Kˣ) : K))
        (fun _ : Fin 2 => s ^ 3)
        (nat3E K) (nat3F K) (nat3W K) (dual3E K) (dual3F K) (dual3W K) [0, 1, 0] := by
  have e01 : nat3E K 0 1 = Matrix.single 0 1 1 := rfl
  have e01' : dual3E K 0 1 = Matrix.single 1 2 1 := rfl
  rw [rMatrix_nat3_dual3, one_eq_single_three, e01, e01']
  simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, smul_add]
  simp [-Matrix.smul_single]
  match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp

/-- The R-matrix of the natural module of quantum `sl₃` and its dual satisfies
`R Δ(E₁) = Δᵒᵖ(E₁) R`, where `K₁` is `diag(1, v, v⁻¹)` on the natural module and
`diag(v, v⁻¹, 1)` on its dual. -/
theorem rMatrix_nat3_dual3_mul_comul_E_one (s : Kˣ) :
    rMatrixFormula (fun μ ν =>
          ((s ^ (2 * μ 0 * ν 0 + μ 0 * ν 1 + μ 1 * ν 0 + 2 * μ 1 * ν 1) : Kˣ) : K))
        (fun _ : Fin 2 => s ^ 3)
        (nat3E K) (nat3F K) (nat3W K) (dual3E K) (dual3F K) (dual3W K) [0, 1, 0] *
      (nat3E K 1 1 ⊗ₜ[K] ((s : K) ^ 3 • Matrix.single 0 0 1 +
          ((s : K) ^ 3)⁻¹ • Matrix.single 1 1 1 + Matrix.single 2 2 1) + 1 ⊗ₜ[K] dual3E K 1 1) =
    ((Matrix.single 0 0 1 + (s : K) ^ 3 • Matrix.single 1 1 1 +
          ((s : K) ^ 3)⁻¹ • Matrix.single 2 2 1) ⊗ₜ[K] dual3E K 1 1 + nat3E K 1 1 ⊗ₜ[K] 1) *
      rMatrixFormula (fun μ ν =>
          ((s ^ (2 * μ 0 * ν 0 + μ 0 * ν 1 + μ 1 * ν 0 + 2 * μ 1 * ν 1) : Kˣ) : K))
        (fun _ : Fin 2 => s ^ 3)
        (nat3E K) (nat3F K) (nat3W K) (dual3E K) (dual3F K) (dual3W K) [0, 1, 0] := by
  have e11 : nat3E K 1 1 = Matrix.single 1 2 1 := rfl
  have e11' : dual3E K 1 1 = Matrix.single 0 1 1 := rfl
  rw [rMatrix_nat3_dual3, one_eq_single_three, e11, e11']
  simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, smul_add]
  simp [-Matrix.smul_single]
  match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp

end WeightBraiding

end QuantumGroup
