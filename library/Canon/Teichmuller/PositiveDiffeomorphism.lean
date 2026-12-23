/-
Real-analytic diffeomorphisms between spaces of positive numbers.
-/
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Real.Basic

/-!
# Real-analytic diffeomorphisms between positive orthants

Coordinates such as lambda lengths take values in positive numbers, one for each of finitely many
indices, and changes of coordinates are maps between two such orthants.

## Main definitions

* `Teichmuller.IsPositiveAnalyticDiffeomorphism F`: the map `F` between two positive orthants is a
  real-analytic diffeomorphism.
-/

namespace Teichmuller

variable {σ τ : Type*}

/-- The map `F` between positive orthants is the restriction of a map of `ℝ^σ` to `ℝ^τ` that is
real-analytic at every point of the orthant. -/
def IsPositiveAnalytic [Fintype σ] [Fintype τ] (F : (σ → {r : ℝ // 0 < r}) → τ → {r : ℝ // 0 < r}) :
    Prop :=
  ∃ G : (σ → ℝ) → τ → ℝ, AnalyticOnNhd ℝ G {u | ∀ c, 0 < u c} ∧
    ∀ f, G (fun c => (f c : ℝ)) = fun c => (F f c : ℝ)

/-- The map `F` is a **real-analytic diffeomorphism** from the open orthant `ℝ_{>0}^σ` to
`ℝ_{>0}^τ`, the index sets being finite: it is a bijection, and both it and its inverse are
real-analytic at every point.

See more: standard textbooks
Convention: a function on the open orthant is analytic at a point when some function on `ℝ^σ` that agrees with it on the orthant is; the index sets are finite, so the notion is false for infinite ones. -/
def IsPositiveAnalyticDiffeomorphism (F : (σ → {r : ℝ // 0 < r}) → τ → {r : ℝ // 0 < r}) : Prop :=
  ∃ (_ : Fintype σ) (_ : Fintype τ) (F' : (τ → {r : ℝ // 0 < r}) → σ → {r : ℝ // 0 < r}),
    Function.LeftInverse F' F ∧ Function.RightInverse F' F ∧
      IsPositiveAnalytic F ∧ IsPositiveAnalytic F'

end Teichmuller
