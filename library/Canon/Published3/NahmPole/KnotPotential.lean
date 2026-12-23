/-
The potential of the model solution along a straight knot in the boundary.
-/
import Canon.Gauge.MatrixBundle
import Canon.Published3.NahmPole.KnotAnsatz
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The potential of a model knot solution

In the half space with coordinates `(x⁰, x¹, x², y)` the knot is the axis `x¹ = x² = y = 0`, and
`ζ = x¹ + i x²`.  The model solution of the Kapustin–Witten equations for a compact group of
matrices, a principal triple `t` and a dominant weight `H` of the dual group has the fields of the
ansatz `Published3.knotConnection`, `Published3.knotHiggs` for a potential `Q` with values in the
Cartan subalgebra, and the equations become one equation for `Q`.

## Main definition

* `Published3.IsKnotPotential G t H α e m Q`: the function `Q` is this potential.
-/

open KapustinWitten Filter
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff

namespace Published3

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- The function `Q` is the **potential of the model knot solution** of the label `H`, for a compact
group `G` of matrices with the principal triple `t`.  Let `αₐ` be the simple roots, with root
vectors `eₐ` that add up to `t₁ - i t₂`, and `mₐ = αₐ(H)`.  The potential is a smooth function on
the half space `y > 0` with values in the Cartan subalgebra that commutes with `t₀`.  It depends
only on `|ζ|` and `y`, gains `log c (t₀ + H)` under scaling by `c`, and `Q - log y t₀ - log |ζ| H`
tends to zero at the boundary off the knot.  It solves `(∂₁² + ∂₂² + ∂_y²) Q = -(i / 2) [φ, φ*]` for
the field `φ = ∑ₐ ζ^(mₐ) exp (-αₐ(Q)) eₐ`.

See more: witten-fivebranes-knots p.50
See more: witten-fivebranes-knots p.51
See more: witten-fivebranes-knots p.52
Convention: the source solves the case of `SU(2)`, `Q = -i v / 2 · diag (1, -1)`; skew-hermitian matrices and real roots, `[T, eₐ] = i αₐ(T) eₐ`, with `αₐ(t₀) = 1`. -/
structure IsKnotPotential (G : Submonoid (Matrix n n ℂ)) (t : Fin 3 → Matrix n n ℂ)
    (H : Matrix n n ℂ) (α : ι → Matrix n n ℂ →ₗ[ℝ] ℝ) (e : ι → Matrix n n ℂ) (m : ι → ℕ)
    (Q : Coord → Matrix n n ℂ) : Prop where
  /-- The `eₐ` lie in the complexified Lie algebra. -/
  root_mem : ∀ a, e a ∈ Submodule.span ℂ (Gauge.lieAlgebra G)
  /-- They are root vectors of the `αₐ` for the Cartan subalgebra. -/
  root : ∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X * t 0 = t 0 * X →
    X * e a - e a * X = (Complex.I * α a X) • e a
  /-- They add up to `t₁ - i t₂`. -/
  sum_root : ∑ a, e a = t 1 - Complex.I • t 2
  /-- The label has the values `mₐ` at the roots. -/
  label : ∀ a, α a H = m a
  /-- The potential is smooth in the interior. -/
  contDiffOn : ContDiffOn ℝ ∞ Q {z | 0 < z 3}
  /-- Its values lie in the Cartan subalgebra. -/
  mem : ∀ z : Coord, 0 < z 3 → Q z ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧ Q z * t 0 = t 0 * Q z
  /-- It depends only on the distance from the axis and on the height. -/
  invariant : ∀ z w : Coord, 0 < z 3 → w 3 = z 3 → w 1 ^ 2 + w 2 ^ 2 = z 1 ^ 2 + z 2 ^ 2 → Q w = Q z
  /-- Its behaviour under scaling. -/
  scale : ∀ z : Coord, 0 < z 3 → ∀ c : ℝ, 0 < c → Q (c • z) = Q z + Real.log c • (t 0 + H)
  /-- Off the knot it is asymptotic to `log y t₀ + log |ζ| H` at the boundary. -/
  tendsto : ∀ z : Coord, z 3 = 0 → z 1 ^ 2 + z 2 ^ 2 ≠ 0 →
    Tendsto (fun w => Q w - Real.log (w 3) • t 0 - Real.log ‖(⟨w 1, w 2⟩ : ℂ)‖ • H)
      (𝓝[{w | 0 < w 3}] z) (𝓝 0)
  /-- The moment map equation. -/
  laplace : ∀ z : Coord, 0 < z 3 →
    ∑ μ ∈ {1, 2, 3}, fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single μ 1)) z (Pi.single μ 1) =
      -(Complex.I / 2) • (knotRootField α e m Q z * (knotRootField α e m Q z)ᴴ -
        (knotRootField α e m Q z)ᴴ * knotRootField α e m Q z)

end Published3
