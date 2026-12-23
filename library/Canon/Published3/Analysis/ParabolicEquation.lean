/-
Linear parabolic equations on a manifold and their solutions.
-/
import Canon.Published3.Analysis.SecondOrderOperator
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Linear parabolic equations on a manifold

Let `L t` be linear operators on the functions of a manifold `M` that depend on the time `t`. The
equation `∂u/∂t = L t u` is parabolic if the operators are elliptic of second order.

## Main definitions

* `Published3.IsEllipticFamily J L`: the operators `L t` for the times `t` in `J` are elliptic of
  second order, with coefficients that are smooth in time and space.
* `Published3.IsParabolicSolution I L J u`: the function `u` is a smooth solution of
  `∂u/∂t = L t u` for the times in `J`.
-/

namespace Published3

open Set
open scoped Manifold ContDiff

/-- The operators `L t` on the functions of the `n`-manifold `M`, for the times `t` in `J`, form a
smooth family of elliptic operators of second order. In each chart
`L t u = ∑ aᵢⱼ ∂ᵢ ∂ⱼ u + ∑ bᵢ ∂ᵢ u + c u`, with coefficients that are smooth functions of the time
and the place and a matrix `aᵢⱼ` that is symmetric and positive definite. The equation
`∂u/∂t = L t u` is then a linear parabolic equation.

Original citation: Friedman, Partial Differential Equations of Parabolic Type.
See more: standard notion (Topping, Lectures on the Ricci flow; Nicolaescu, Notes on Seiberg-Witten Theory,
Definition 1.2.9)
Convention: the charts are those of the given atlas; `J` is any set of times, such as an interval; the formula is asked for smooth functions `u` only, and the operators are elliptic uniformly on compact sets. -/
def IsEllipticFamily {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (J : Set ℝ) (L : ℝ → (M → ℝ) → M → ℝ) : Prop :=
  ∀ φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
    ∃ (a : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (b : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i j, ContDiffOn ℝ ∞ (fun p => a p.1 p.2 i j) (J ×ˢ φ.target)) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun p => b p.1 p.2 i) (J ×ˢ φ.target)) ∧
      ContDiffOn ℝ ∞ (fun p => c p.1 p.2) (J ×ˢ φ.target) ∧
      ∀ t ∈ J, ∀ y ∈ φ.target, (a t y).PosDef ∧
        ∀ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → L t u (φ.symm y) =
          secondOrderOperator (fun i _ => EuclideanSpace.single i 1) (a t) (b t) (c t)
            (u ∘ φ.symm) y

/-- The function `u` of time and place is a classical solution of the linear equation
`∂u/∂t = L t u` on the manifold `M`, for the times in `J`: it is smooth in time and space together,
and its derivative in the time at a fixed place is the value of `L t` on the function `u t`.

Original citation: Friedman, Partial Differential Equations of Parabolic Type.
See more: standard notion (Topping, Lectures on the Ricci flow; Nicolaescu, Notes on Seiberg-Witten Theory,
Definition 1.2.9)
Convention: `J` is an interval, and at its ends, where they belong to it, derivatives are one-sided; smooth means of class `C^∞`; no initial values are prescribed. -/
def IsParabolicSolution {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (L : ℝ → (M → ℝ) → M → ℝ) (J : Set ℝ) (u : ℝ → M → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ) ∧
    ∀ t ∈ J, ∀ x, HasDerivWithinAt (fun s => u s x) (L t (u t) x) J t

end Published3
