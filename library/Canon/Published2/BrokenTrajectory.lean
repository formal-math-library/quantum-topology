import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Convergence to broken trajectories

A sequence of trajectories between two rest points need not have a limit among these trajectories:
it may break at further rest points, when the time that it spends near them goes to infinity. What
is left in the limit is a broken trajectory, a chain of trajectories each of which starts where the
one before it ends.

## Main definitions

* `Published2.BrokenTrajectory.ConvergesToBroken I u g w`: the paths `u n` on the intervals `I n`
  converge to the broken trajectory with the components `w i` through the points `g i`.
-/

open Filter Set Topology

namespace Published2.BrokenTrajectory

variable {X : Type*} [TopologicalSpace X]

/-- The paths `u n` in the space `X`, each given on an interval `I n` of the line, **converge to the
broken trajectory** `(w 0, …, w (k - 1))` through the points `g 0, …, g k`. Every component `w i` is
a path on the whole line, not constant, which goes to `g i` at `-∞` and to `g (i + 1)` at `+∞`, and
there are times `τ i n` such that

* the times move apart, `τ j n - τ i n → ∞` for `i < j`, and away from the ends of the intervals;
* the shifted paths `t ↦ u n (t + τ i n)` converge to `w i`, uniformly on compact sets of times;
* between these times the paths stay near the points: for each neighbourhood `U` of `g i` there is a
  `T` such that for large `n` the path `u n` lies in `U` from `T` after `τ (i - 1) n` until `T`
  before `τ i n`, where for `i = 0` and `i = k` the intervals are followed to their ends.

With `I n` the whole line this is the convergence of gradient trajectories; for strips `X` is the
space of the maps of an interval to the target.

See more: standard textbooks
Convention: locally uniform convergence is asked of the paths and not of their derivatives, which for trajectories follow; `X` is any space. -/
def ConvergesToBroken (I : ℕ → Set ℝ) (u : ℕ → ℝ → X) {k : ℕ} (g : Fin (k + 1) → X)
    (w : Fin k → ℝ → X) : Prop :=
  (∀ n, (I n).OrdConnected) ∧
  (∀ i, (∃ s t, w i s ≠ w i t) ∧ Tendsto (w i) atBot (𝓝 (g i.castSucc)) ∧
    Tendsto (w i) atTop (𝓝 (g i.succ))) ∧
  ∃ τ : Fin k → ℕ → ℝ,
    (∀ i j, i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop) ∧
    (∀ i T, ∀ᶠ n in atTop, Icc (τ i n - T) (τ i n + T) ⊆ I n) ∧
    (∀ i t, Tendsto (fun p : ℕ × ℝ => u p.1 (p.2 + τ i p.1)) (atTop ×ˢ 𝓝 t) (𝓝 (w i t))) ∧
    ∀ i, ∀ U ∈ 𝓝 (g i), ∃ T, ∀ᶠ n in atTop, ∀ t ∈ I n,
      (∀ j : Fin k, j.castSucc < i → τ j n + T ≤ t) →
        (∀ j : Fin k, i ≤ j.castSucc → t ≤ τ j n - T) → u n t ∈ U

end Published2.BrokenTrajectory
