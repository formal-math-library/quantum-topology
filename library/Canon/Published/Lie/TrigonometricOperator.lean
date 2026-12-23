/-
The operators of a trigonometric r-matrix.
-/
import Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric
import Canon.Published.Lie.TensorOperator

/-!
# The operators of a trigonometric r-matrix

Let `T` be a Belavin–Drinfeld triple on the extended diagram of a simple Lie algebra `g` and `ϑ` its
isomorphism. Heights modulo the Coxeter number `h` split `g` into pieces `g_n`, with the Cartan
subalgebra in `g_0`. For `Re u > 0` the trigonometric r-matrix of `T` is a series
`∑ exp (-n u / h) X_n` over the integers, with `X_n` in `g_{-n} ⊗ g_n`. An invariant form makes
`X_n` an operator on `g_n`, the operator of the r-matrix in the degree `n`.

## Main definitions

* `Published.Lie.iterateTensor`: the terms of the r-matrix with iterates of `ϑ`, in one degree.
* `Published.Lie.trigonometricCoefficient`: the coefficients `X_n`.
* `Published.Lie.trigonometricOperator`: the operators of the r-matrix in all degrees.
-/

noncomputable section

open TensorProduct Module LieAlgebra LieAlgebra.BelavinDrinfeld

namespace Published.Lie

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {B : LinearMap.BilinForm ℂ g} {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
  {b : (IsKilling.rootSystem H).Base} {θ : H.root} {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) (e : Dual ℂ H → g)
  (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
    rootSubalgebra (extendedSimpleRoot b θ hθ) T.target)

/-- The sum of `e_{-α} ⊗ ϑ^k e_α` over all `k ≥ 1` and all roots `α` of `Δ₁` of degree `n` for which
`T^i α` is in `Δ₁` for all `i < k`. Such an `α` is a sum of `n` extended simple roots with labels in
`Γ₁`. In `trigonometricRMatrix` these are the terms with the factor `exp (-n u / h)`. -/
def iterateTensor (n : ℕ) : g ⊗[ℂ] g :=
  let root (c : T.source → ℕ) : Dual ℂ H := ∑ γ, c γ • extendedSimpleRoot b θ hθ γ
  ∑ᶠ p ∈ {p : ℕ × (T.source → ℕ) | 1 ≤ p.1 ∧ ∑ γ, p.2 γ = n ∧
      (∃ β : H.root, root p.2 = (IsKilling.rootSystem H).root β) ∧
      ∀ i < p.1, ∃ x, T.MapsPow i (root p.2) x ∧ IsSourceRoot hθ T.source x},
    e (-root p.2) ⊗ₜ[ℂ] iterateOn ϑ p.1 (e (root p.2))

/-- The coefficients of a trigonometric r-matrix in the series `∑ exp (-n u / h) X_n` for
`Re u > 0`. With `t_j` the component of the Casimir tensor in `g_j ⊗ g_{-j}`, and with the sums over
`k ≥ 1` and the roots `α` of degree `|n|` for which `ϑ^k e_α` is defined, they are
* `X_n = t_{-n} + ∑ e_{-α} ⊗ ϑ^k e_α` for positive `n`,
* `X_0 = r₀`,
* `X_n = -∑ ϑ^k e_α ⊗ e_{-α}` for negative `n`. -/
def trigonometricCoefficient (r₀ : H ⊗[ℂ] H) : ℤ → g ⊗[ℂ] g
  | 0 => TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) r₀
  | (n + 1 : ℕ) => coxeterCasimir B b e ((b.height θ).toNat + 1) (-(n + 1)) +
      iterateTensor T e ϑ (n + 1)
  | .negSucc n => -TensorProduct.comm ℂ g g (iterateTensor T e ϑ (n + 1))

/-- The **operators of a trigonometric r-matrix** in the degrees `n ∈ ℤ`. The operator of degree `n`
is that of the coefficient `X_n` of `exp (-n u / h)` in the r-matrix for `Re u > 0`: the invariant
form `B` makes the operator `x ↦ B(a, x) b` out of a tensor `a ⊗ b`. It acts on the piece `g_n` of
`g`, the sum of the root spaces of height congruent to `n` modulo the Coxeter number `h`, with the
Cartan subalgebra in `g_0`, and it is `0` on the other pieces. As in `trigonometricRMatrix`, only
the untwisted diagram occurs here: the source has such operators for every automorphism of the
Dynkin diagram.

See more: Belavin–Drinfeld, Solutions of the classical Yang–Baxter equation for simple Lie algebras, §6
Convention: the source has `e` normalised root vectors, `ϑ` the isomorphism of the triple and `r₀` compatible with it; the sums are then finite. For other `e`, `ϑ` and `r₀` the value is the formula, and an infinite sum reads `0`. -/
def trigonometricOperator (r₀ : H ⊗[ℂ] H) (n : ℤ) : Module.End ℂ g :=
  tensorOperator B (trigonometricCoefficient T e ϑ r₀ n)

end Published.Lie

end
