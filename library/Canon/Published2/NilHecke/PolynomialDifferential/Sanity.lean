import Canon.Lemmas.Links2.NilHecke.PolynomialDifferential
import Canon.Published2.NilHecke.PolynomialDifferential
import Canon.RingTheory.NilHecke.PDG.Categorification
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Tests for the balanced polynomial modules

Values of the differentials on monomials, the Leibniz rule over the polynomial ring, the degrees,
and the agreement with the polynomial modules of the p-DG nilHecke algebras.
-/

namespace Published2.NilHecke.PolynomialDifferentialSanity

open MvPolynomial

variable {k : Type*} [CommRing k] {n : ℕ}

/-- Value. The derivation takes `x₀ x₁` to `x₀² x₁ + x₀ x₁²`. -/
theorem squareDerivation_X_mul_X :
    squareDerivation ℤ (Fin 2) (X 0 * X 1) = X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 := by
  simp [squareDerivation_X]
  ring

/-- Value. A power goes to `m` times the next one. -/
theorem squareDerivation_X_pow {σ : Type*} (i : σ) (m : ℕ) :
    squareDerivation k σ (X i ^ m) = m • X i ^ (m + 1) := by
  rcases m with - | m
  · simp
  · rw [Derivation.leibniz_pow, squareDerivation_X, Nat.add_sub_cancel, smul_eq_mul]
    ring

/-- Property. The derivation commutes with permutations of the variables, so it preserves the
symmetric polynomials. -/
theorem squareDerivation_rename {σ τ : Type*} (e : σ → τ) (f : MvPolynomial σ k) :
    squareDerivation k τ (rename e f) = rename e (squareDerivation k σ f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, squareDerivation_X]

/-- Value. In one variable the differential of `P_1(2)` takes `1` to `2 x` and `x` to `3 x²`. -/
theorem twistedDifferential_two :
    twistedDifferential (fun _ : Fin 1 => (2 : ℚ)) 1 = (2 : ℚ) • X 0 ∧
      twistedDifferential (fun _ : Fin 1 => (2 : ℚ)) (X 0) = (3 : ℚ) • X 0 ^ 2 := by
  refine ⟨by simp [twistedDifferential_one], ?_⟩
  rw [← mul_one (X 0), twistedDifferential_mul, twistedDifferential_one, squareDerivation_X,
    Fin.sum_univ_one]
  simp only [mul_one, mul_smul_comm, ← pow_two]
  module

/-- Property. The differential of `P_n(α)` is characterised by the Leibniz rule over the polynomial
ring and the value `∑ α_i x_i` at `1`. -/
theorem eq_twistedDifferential_iff (α : Fin n → k) (D : Module.End k (MvPolynomial (Fin n) k)) :
    D = twistedDifferential α ↔ D 1 = ∑ i, α i • X i ∧
      ∀ f g, D (f * g) = squareDerivation k (Fin n) f * g + f * D g := by
  refine ⟨?_, fun h => LinearMap.ext fun f => ?_⟩
  · rintro rfl
    exact ⟨twistedDifferential_one α, twistedDifferential_mul α⟩
  · rw [← mul_one f, h.2, twistedDifferential_mul, h.1, twistedDifferential_one]

/-- Property. In characteristic `p` the `p`-th iterate of the differential of `P_n(α)` is zero if
the `α_i` are residues modulo `p`. -/
theorem twistedDifferential_pow_eq_zero {p : ℕ} [Fact p.Prime] [CharP k p] (a : Fin n → ℕ) :
    twistedDifferential (fun i => (a i : k)) ^ p = 0 :=
  twistedDifferential_pow_char p a

/-- Value. In two variables the differential of `P_2⁺` takes `1` to `-x₀`. -/
theorem balancedDifferential_one : balancedDifferential ℚ 2 1 = -X 0 := by
  rw [balancedDifferential, twistedDifferential_one, Fin.sum_univ_two]
  norm_num

/-- Property. A polynomial has degree `d` when all its monomials have, the degree of a monomial
being twice its usual degree minus `n (n - 1) / 2`. -/
theorem mem_balancedGrading {d : ℤ} {f : MvPolynomial (Fin n) k} :
    f ∈ balancedGrading k n d ↔
      ∀ b ∈ f.support, 2 * (b.sum fun _ r => (r : ℤ)) - (n.choose 2 : ℤ) = d := by
  rw [balancedGrading, mem_weightedHomogeneousSubmodule, IsWeightedHomogeneous]
  refine forall_congr' fun b => ?_
  rw [mem_support_iff, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum,
    sub_eq_iff_eq_add]
  simp [mul_comm]

/-- Value. The polynomials `1` and `x₀` in two variables have the degrees `-1` and `1`. -/
theorem mem_balancedGrading_two : (1 : MvPolynomial (Fin 2) ℚ) ∈ balancedGrading ℚ 2 (-1) ∧
    (X 0 : MvPolynomial (Fin 2) ℚ) ∈ balancedGrading ℚ 2 1 :=
  ⟨isWeightedHomogeneous_one ℚ _, isWeightedHomogeneous_X ℚ _ 0⟩

/-- Non-example. The polynomial `1` in two variables has not the degree `0`. -/
theorem one_notMem_balancedGrading : (1 : MvPolynomial (Fin 2) ℚ) ∉ balancedGrading ℚ 2 0 :=
  fun h => absurd (mem_balancedGrading.1 h 0 (by simp)) (by simp)

/-- Property. Multiplication by a variable raises the degree by `2`. -/
theorem X_mul_mem_balancedGrading {d : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ balancedGrading k n d) (i : Fin n) : X i * f ∈ balancedGrading k n (d + 2) := by
  have h := (isWeightedHomogeneous_X k (fun _ : Fin n => (2 : ℤ)) i).mul hf
  rwa [add_comm, add_right_comm] at h

/-- Property. The polynomials are the direct sum of the pieces. -/
theorem isInternal_balancedGrading (k : Type*) [CommRing k] (n : ℕ) :
    DirectSum.IsInternal (balancedGrading k n) := by
  let _ := weightedGradedAlgebra k fun _ : Fin n => (2 : ℤ)
  have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    (DirectSum.Decomposition.isInternal
      (weightedHomogeneousSubmodule k fun _ : Fin n => (2 : ℤ)))
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (h.1.comp (add_left_injective (n.choose 2 : ℤ))) ?_
  rw [← h.2]
  exact (Equiv.addRight (n.choose 2 : ℤ)).iSup_comp
    (g := weightedHomogeneousSubmodule k fun _ : Fin n => (2 : ℤ))

/-- The derivation is `∑ x_i² ∂/∂x_i`. -/
theorem squareDerivation_eq_sum (f : MvPolynomial (Fin n) k) :
    squareDerivation k (Fin n) f = ∑ i, X i ^ 2 * pderiv i f := by
  have h (D : Fin n → Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) (f) :
      (∑ i, D i) f = ∑ i, D i f := by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have h1 : squareDerivation k (Fin n) =
      ∑ i, (X i ^ 2 : MvPolynomial (Fin n) k) • pderiv i := derivation_ext fun i => by
    simp [h, squareDerivation_X, pderiv_X, Pi.single_apply]
  simp [h1, h]

/-- Property. The differential of `P_n(α)` has degree `2`. -/
theorem twistedDifferential_mem_balancedGrading (α : Fin n → k) {d : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ balancedGrading k n d) : twistedDifferential α f ∈ balancedGrading k n (d + 2) := by
  have h1 (i : Fin n) : X i ^ 2 * pderiv i f ∈ balancedGrading k n (d + 2) := by
    have h := ((isWeightedHomogeneous_X k (fun _ : Fin n => (2 : ℤ)) i).pow 2).mul
      (IsWeightedHomogeneous.pderiv (i := i) hf (sub_add_cancel _ (2 : ℤ)))
    rwa [show 2 • (2 : ℤ) + (d + n.choose 2 - 2) = d + 2 + n.choose 2 by
      rw [two_nsmul]; ring] at h
  simp only [twistedDifferential, LinearMap.add_apply, LinearMap.mul_apply', Finset.sum_mul,
    smul_mul_assoc]
  exact add_mem ((squareDerivation_eq_sum f).symm ▸ sum_mem fun i _ => h1 i)
    (sum_mem fun i _ => Submodule.smul_mem _ _ (X_mul_mem_balancedGrading hf i))

/-- Agreement. In the polynomial module of a p-DG nilHecke algebra the differential is that of
`P_n(α)` and the grading is the balanced one. -/
theorem agrees_isPolynomialModule {p : ℕ} {A : PDG.Alg k p 2}
    {φ : _root_.NilHecke.StrandAlgebra k n ≃ₐ[k] A.carrier} {α : Fin n → k} {P : PDG.Mod A}
    {e : P.carrier ≃ₗ[k] MvPolynomial (Fin n) k}
    (h : _root_.NilHecke.IsPolynomialModule φ α P e) (v : P.carrier) :
    e (P.d v) = twistedDifferential α (e v) ∧ ∀ d, v ∈ P.grading d ↔ e v ∈ balancedGrading k n d := by
  refine ⟨?_, fun d => (h.mem_grading d v).trans mem_balancedGrading.symm⟩
  rw [h.d_eq]
  simp [twistedDifferential, squareDerivation, smul_eq_C_mul, Finset.sum_mul]

end Published2.NilHecke.PolynomialDifferentialSanity
