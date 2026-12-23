/-
The commutative R-matrices of the Yangian.
-/
import Canon.QuantumGroup.QuantumAffine
import Canon.QuantumGroup.TCartanInverse
import Canon.QuantumGroup.Yangian.Poles
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Topology.DiscreteSubset

/-!
# The commutative R-matrices of the Yangian

On two finite-dimensional modules the commutative part of the universal R-matrix of the Yangian
formally solves a difference equation `R(s + lħ) = A(s) R(s)` whose coefficient is a rational
function with `A(s) = 1 + O(s⁻²)`.  Its two canonical solutions, normalised at `Re(s/ħ) → ±∞`, are
the regularised R-matrices `R^{0,±}(s)`.

The expansion of `A(s)` at infinity is written with the coefficients `t_{i,p}` of
`log ξ_i(u) = ∑_p t_{i,p} u^(-p-1)`: its logarithm is the sum over `i`, `j`, the exponents `r` of
`c_{ij}(T)` and `p`, `q ≥ 0` of
`c_{ij}^{(r)} (-1)^(p+1) (p+1) binom(p+q+1, p+1) t_{i,p} ⊗ t_{j,q} (s + (l+r)ħ/2)^(-p-q-2)`.

## Main definitions

* `QuantumGroup.Yangian.IsCommutativeRMatrix C ħ l c ε R`: `R` is `R^{0,+}` (`ε = true`) or
  `R^{0,-}` (`ε = false`).
-/

noncomputable section

universe u v w

open Filter Topology TensorProduct

namespace QuantumGroup.Yangian

variable {I : Type u} (C : CartanDatum I) (ħ : ℂ)
  (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]

/-- The coefficient `t_{i,p}` of `u^(-p-1)` in `log ξ_i(u)` on `V`. -/
def xiLogOp (i : I) (p : ℕ) : Module.End ℂ V :=
  ∑ k ∈ Finset.range (p + 1), ((-1 : ℂ) ^ k / (k + 1)) • PowerSeries.coeff (p + 1)
    ((PowerSeries.mk fun n => if n = 0 then 0 else ħ • xiOp C ħ V i (n - 1)) ^ (k + 1))

variable [Fintype I]
  (W : Type w) [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W]

/-- The coefficient of `s^(-m)` in `log A(s)` on `V ⊗ W`. -/
def logStepCoeff (l : ℕ) (c : I → I → LaurentPolynomial ℤ) (m : ℕ) :
    Module.End ℂ (V ⊗[ℂ] W) :=
  ∑ i, ∑ j, ∑ r ∈ (c i j).coeff.support, ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range (m - 1 - p),
    (((c i j).coeff r : ℂ) * (-1) ^ (p + 1) * (p + 1) * ((p + q + 1).choose (p + 1) : ℕ) *
        ((m - 1).choose (m - (p + q + 2)) : ℕ) *
        (-(((l : ℂ) + r) * ħ / 2)) ^ (m - (p + q + 2))) •
      TensorProduct.map (xiLogOp C ħ V i p) (xiLogOp C ħ W j q)

/-- The value at `s` of the rational function `A(s)` on `V ⊗ W`. -/
def stepOperator (l : ℕ) (c : I → I → LaurentPolynomial ℤ) (s : ℂ) : Module.End ℂ (V ⊗[ℂ] W) :=
  1 + RationalSeries.value
    (fun n => QuantumAffine.expCoeff (logStepCoeff C ħ V W l c) (n + 1)) s

/-- The first `N` factors of the product that gives `R^{0,±}(s)`, the sign being `+` for `true`:
`∏ A(s + nlħ)⁻¹` over `n < N`, or `∏ A(s - nlħ)` over `1 ≤ n ≤ N`. -/
def solutionProduct (l : ℕ) (c : I → I → LaurentPolynomial ℤ) (ε : Bool) (s : ℂ) (N : ℕ) :
    Module.End ℂ (V ⊗[ℂ] W) :=
  if ε then
    ((List.range N).map fun n : ℕ =>
      Ring.inverse (stepOperator C ħ V W l c (s + n * (l * ħ)))).prod
  else ((List.range N).map fun n : ℕ => stepOperator C ħ V W l c (s - (n + 1) * (l * ħ))).prod

variable {V W}

/-- The function `R` is the **commutative R-matrix** `R^{0,±}` of the Yangian on `V ⊗ W`, the sign
`ε` being `+` for `true`: for `ħ ≠ 0`, finite-dimensional `V`, `W` and `B(T)⁻¹ = c(T)/[l]_T` the
inverse of the `T`-Cartan matrix, it is a meromorphic solution of `R(s + lħ) = A(s) R(s)` equal,
outside a discrete set, to the limit of `∏_{0 ≤ n < N} A(s + nlħ)⁻¹` for `+`, and of
`∏_{1 ≤ n ≤ N} A(s - nlħ)` for `-`.  These are the canonical solutions, with an asymptotic expansion
`1 + a₁ / s + a₂ / s² + …` in every half-plane `± Re (s / ħ) > m`, by
`QuantumGroup.Yangian.isCommutativeRMatrix_iff_canonicalSolution`.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.28
Convention: the source's solutions, asymptotic to `1` as `Re(s/ħ) → ±∞`, are these products, by which they are given here; any pair `(l, c)` inverting the `T`-Cartan matrix may stand for the source's; `A` is given by its expansion at `∞`. -/
structure IsCommutativeRMatrix [DecidableEq I] (l : ℕ) (c : I → I → LaurentPolynomial ℤ) (ε : Bool)
    (R : ℂ → Module.End ℂ (V ⊗[ℂ] W)) : Prop where
  /-- The coefficients invert the `T`-Cartan matrix: `B(T)⁻¹ = c(T) / [l]_T`. -/
  isTCartanInverse : C.IsTCartanInverse l c
  /-- The modules are finite-dimensional. -/
  finiteDimensional : Module.Finite ℂ V ∧ Module.Finite ℂ W
  /-- The parameter is not zero. -/
  parameter_ne_zero : ħ ≠ 0
  /-- The coefficients are meromorphic. -/
  meromorphic (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (t : V ⊗[ℂ] W) :
    MeromorphicOn (fun s => φ (R s t)) Set.univ
  /-- The values are the limits of the products. -/
  tendsto_product : ∀ᶠ s in codiscrete ℂ, ∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (t : V ⊗[ℂ] W),
    Tendsto (fun N => φ (solutionProduct C ħ V W l c ε s N t)) atTop (𝓝 (φ (R s t)))

end QuantumGroup.Yangian

end
