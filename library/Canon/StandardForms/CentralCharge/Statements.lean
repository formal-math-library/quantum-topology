import Canon.FrobeniusSchur.Indicator
import Canon.NumberTheory.TotallyPositive
import Canon.StandardForms.CentralCharge
import Canon.TensorCat.DimensionSignature
import Canon.TensorCat.HigherGaussSum
import Canon.TensorCat.ModularRep
import Canon.TensorCat.TwistPivotal
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Basic

/-!
# Higher central charges of a modular category: statement

The Gauss sums of degree prime to the Frobenius–Schur exponent of a modular category, with an
arbitrary spherical structure, are Galois conjugates of the first one up to a twist and a
ratio of dimensions; the higher central charges are then given by the first one and the sign
of the conjugate of the square root of the dimension.
-/

universe v u

namespace StandardForms.CentralCharge

open CategoryTheory MonoidalCategory TensorCat

/-- **Higher central charges of a modular category.**  Let `C` be modular with ribbon structure
`θ`, let `o` be the class of `𝟙`, so `s_{oo} = 1` and `s_{io} = s_{oi} = d_i`, and let `N` be the
Frobenius–Schur exponent, which is the order of the T-matrix; put `ζ = exp(2πi/N)`.  The
dimension `dim C = ∑ d_i²` is totally positive and is the global dimension, and `ε_σ` is the sign
of the nonzero real number `σ(√dim C)`.  For every `σ` exactly one permutation `π` is the Galois
permutation `σ̂`, `σ(s_{ij}/s_{oj}) = s_{i,π j}/s_{o,π j}`, and `k = π o` is the only index with
`σ(d_i) = s_{ik}/s_{ok}` for all `i`.  If `n` is prime to `N`, `m n ≡ 1` modulo `N` and
`σ ζ = ζ^m`, then `τ_n ≠ 0`, `τ_n = (dim C/σ(dim C)) θ_k^n σ(τ_1)`, and for every cube root `γ`
of `ξ_1` one has `θ_k = γ/σ²(γ)` and `ξ_n = ε_σ σ(ξ_1) γ^n/σ²(γ)^n`.

Convention: a spherical structure on the braided category is given by its ribbon structure `θ`, and the pivotal structure of the exponent is `u ∘ θ`; the S-matrix is `s_{ab} = Tr(c_{b,a*} ∘ c_{a*,b})`.

Catalogue: qt-thm-w-std-higher-central-charges-of-pseudounitary-modular -/
theorem higherCentralCharge_formula {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModular ℂ θ)
    (N : ℕ) (hN : letI : PivotalCategoryB C := twistPivotal θ hC.1.2.1
      N = FrobeniusSchur.exponent ℂ C)
    (ζ : ℂ) (hζ : ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    letI : IsFusion ℂ C := hC.1.1
    0 < N ∧ N = orderOf (twistMatrix ℂ θ) ∧
    dualSMatrix ℂ θ (SimpleClass.unit ℂ C) (SimpleClass.unit ℂ C) = 1 ∧
    (∀ i : SimpleClass C,
      dualSMatrix ℂ θ i (SimpleClass.unit ℂ C) = ribbonScalarDim ℂ θ i.out ∧
      dualSMatrix ℂ θ (SimpleClass.unit ℂ C) i = ribbonScalarDim ℂ θ i.out) ∧
    IsTotallyPositiveB (premodularDim ℂ θ) ∧
    globalDim ℂ C = premodularDim ℂ θ ∧
    ∃ (hd : ∀ i : SimpleClass C, ribbonScalarDim ℂ θ i.out ∈ algebraicClosure ℚ ℂ)
      (hD : premodularDim ℂ θ ∈ algebraicClosure ℚ ℂ)
      (hroot : ((Real.sqrt (premodularDim ℂ θ).re : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ)
      (hτ : higherGaussSum ℂ θ 1 ∈ algebraicClosure ℚ ℂ)
      (hξ : higherCentralCharge θ 1 ∈ algebraicClosure ℚ ℂ)
      (hζ' : ζ ∈ algebraicClosure ℚ ℂ),
      ∀ σ : Gal(algebraicClosure ℚ ℂ/ℚ),
        ((σ ⟨_, hroot⟩ : algebraicClosure ℚ ℂ) : ℂ).im = 0 ∧
        0 < ((dimensionSignature σ C : ℤ) : ℝ) *
          ((σ ⟨_, hroot⟩ : algebraicClosure ℚ ℂ) : ℂ).re ∧
        (∃! π : Equiv.Perm (SimpleClass C), IsGaloisPermutation θ σ π) ∧
        ∀ π : Equiv.Perm (SimpleClass C), IsGaloisPermutation θ σ π →
          (∀ k : SimpleClass C, (∀ i, ((σ ⟨_, hd i⟩ : algebraicClosure ℚ ℂ) : ℂ) =
              dualSMatrix ℂ θ i k / dualSMatrix ℂ θ (SimpleClass.unit ℂ C) k) ↔
            k = π (SimpleClass.unit ℂ C)) ∧
          ∀ n m : ℤ, IsCoprime n (N : ℤ) → m * n ≡ 1 [ZMOD (N : ℤ)] →
            ((σ ⟨ζ, hζ'⟩ : algebraicClosure ℚ ℂ) : ℂ) = ζ ^ m →
            higherGaussSum ℂ θ n ≠ 0 ∧
            higherGaussSum ℂ θ n =
              premodularDim ℂ θ / ((σ ⟨_, hD⟩ : algebraicClosure ℚ ℂ) : ℂ) *
                twistScalar ℂ θ (π (SimpleClass.unit ℂ C)).out ^ n *
                ((σ ⟨_, hτ⟩ : algebraicClosure ℚ ℂ) : ℂ) ∧
            ∀ γ : ℂ, γ ^ 3 = higherCentralCharge θ 1 →
              ∃ hγ : γ ∈ algebraicClosure ℚ ℂ,
                twistScalar ℂ θ (π (SimpleClass.unit ℂ C)).out =
                  γ / ((σ (σ ⟨γ, hγ⟩) : algebraicClosure ℚ ℂ) : ℂ) ∧
                higherCentralCharge θ n =
                  ((dimensionSignature σ C : ℤ) : ℂ) *
                    ((σ ⟨_, hξ⟩ : algebraicClosure ℚ ℂ) : ℂ) *
                    (γ ^ n / ((σ (σ ⟨γ, hγ⟩) : algebraicClosure ℚ ℂ) : ℂ) ^ n) :=
  sorry

end StandardForms.CentralCharge
