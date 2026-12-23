import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Ordinary
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

open MvPolynomial

namespace RT.Witnesses.AlgebraicTopology.Quasicategory.TwoCategory.Ordinary

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable (k : Type*) [CommRing k]

/-- The weights of the coordinates `x = X 0`, `y = X 1`, both `1`. -/
def planeWeight : Fin 2 → ℤ := fun _ => 1

/-- Partial derivatives of polynomials commute. -/
theorem pderiv_pderiv_comm {σ : Type*} (i j : σ) (f : MvPolynomial σ k) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  have h : ⁅(pderiv i : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)), pderiv j⁆ = 0 :=
    derivation_ext fun l => by
      classical
      rw [Derivation.commutator_apply, pderiv_X, pderiv_X, Derivation.zero_apply]
      by_cases hj : j = l <;> by_cases hi : i = l <;> simp [hi, hj]
  have := congrArg (fun D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k) => D f) h
  rw [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at this
  exact this

/-- `∂ᵢ` lowers the weighted degree by the weight of the `i`-th variable. -/
theorem pderiv_mem_weighted {σ : Type*} (w : σ → ℤ) (i : σ) {m : ℤ} {f : MvPolynomial σ k}
    (hf : f ∈ weightedHomogeneousSubmodule k w m) :
    pderiv i f ∈ weightedHomogeneousSubmodule k w (m - w i) := by
  rw [mem_weightedHomogeneousSubmodule] at hf
  rw [← support_sum_monomial_coeff f, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [pderiv_monomial, mem_weightedHomogeneousSubmodule]
  by_cases h0 : s i = 0
  · simp [h0, isWeightedHomogeneous_zero]
  · refine isWeightedHomogeneous_monomial _ _ _ ?_
    have hw := Finsupp.weight_sub_single_add (w := w) h0
    have hs' := hf (mem_support_iff.mp hs)
    rw [← hs', ← hw]
    ring

/-- The canonical Poisson bracket `{f, g} = ∂ₓf ∂ᵧg - ∂ᵧf ∂ₓg` of `k[x, y]`. -/
noncomputable def planeBracket :
    MvPolynomial (Fin 2) k →ₗ[k] MvPolynomial (Fin 2) k →ₗ[k] MvPolynomial (Fin 2) k :=
  LinearMap.mk₂ k (fun f g => pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g)
    (fun _ _ _ => by simp only [map_add]; ring)
    (fun _ _ _ => by simp only [Derivation.map_smul, smul_mul_assoc, smul_sub])
    (fun _ _ _ => by simp only [map_add]; ring)
    (fun _ _ _ => by simp only [Derivation.map_smul, mul_smul_comm, smul_sub])

theorem planeBracket_apply (f g : MvPolynomial (Fin 2) k) :
    planeBracket k f g = pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g := rfl

/-- The symplectic plane `k[x, y]` (`x`, `y` of weight `1`, `{x, y} = 1`) as an unsheared
Poisson algebra: its bracket has weight `-2`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Example 6.8.2, pp. 144-145
(the model); the notion is from §D.3, p. 423.
Catalogue: rt-con-shifted-poisson-bracket-en-algebra. -/
noncomputable def symplecticPlane :
    UnshearedPoissonAlgebra k (weightedHomogeneousSubmodule k planeWeight) where
  bracket := planeBracket k
  bracket_self a := by rw [planeBracket_apply]; ring
  jacobi a b c := by
    simp only [planeBracket_apply, map_sub, LinearMap.sub_apply, Derivation.leibniz, smul_eq_mul]
    rw [pderiv_pderiv_comm k 1 0 a, pderiv_pderiv_comm k 1 0 b, pderiv_pderiv_comm k 1 0 c]
    ring
  leibniz a b c := by
    simp only [planeBracket_apply, Derivation.leibniz, smul_eq_mul]
    ring
  bracket_mem {i j a b} ha hb := by
    rw [planeBracket_apply, show i + j - 2 = (i - 1) + (j - 1) by ring]
    have h0a := pderiv_mem_weighted k planeWeight 0 ha
    have h1a := pderiv_mem_weighted k planeWeight 1 ha
    have h0b := pderiv_mem_weighted k planeWeight 0 hb
    have h1b := pderiv_mem_weighted k planeWeight 1 hb
    simp only [planeWeight] at h0a h1a h0b h1b
    exact Submodule.sub_mem _ (SetLike.GradedMul.mul_mem h0a h1b)
      (SetLike.GradedMul.mul_mem h1a h0b)

/-- The symplectic plane `ℚ[x, y]` (`x`, `y` of weight `1`, `{x, y} = 1`) as an unsheared
Poisson algebra, the bracket of weight `-2`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Example 6.8.2, pp. 144-145
(the model); the notion is from §D.3, p. 423.
Catalogue: rt-con-shifted-poisson-bracket-en-algebra. -/
noncomputable def symplecticPlaneRat :
    UnshearedPoissonAlgebra ℚ (weightedHomogeneousSubmodule ℚ planeWeight) :=
  symplecticPlane ℚ

/-- Check: the bracket is non-degenerate, `{x, y} = 1`. -/
theorem symplecticPlaneRat_bracket_X_X :
    symplecticPlaneRat.bracket (X 0) (X 1) = 1 := by
  simp [symplecticPlaneRat, symplecticPlane, planeBracket_apply, pderiv_X]

end RT.Witnesses.AlgebraicTopology.Quasicategory.TwoCategory.Ordinary
