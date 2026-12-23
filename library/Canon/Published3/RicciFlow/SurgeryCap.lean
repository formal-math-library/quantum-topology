/-
Caps that a surgery on a Ricci flow puts in.
-/
import Canon.Published3.RicciFlow.StandardSolution
import Canon.Published3.Riemannian.CovariantTensor
import Canon.Published3.Riemannian.TensorInner
import Canon.Riemannian.Ball
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Caps of a surgery

A surgery on a Ricci flow cuts a three-manifold along the middle sphere of a neck and closes it off
by a ball that carries, up to scale, nearly a standard initial metric.

* `Published3.RicciFlow.IsAlmostStandardCap g₀ g δ U V p`: the set `U` is such a cap of the metric
  `g`, with the core `V` and the tip `p`.
* `Published3.RicciFlow.surgeredMetric g₀ f α m`: the metric that the surgery puts on the cap, given
  the metric `m` of the neck.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.RicciFlow

set_option maxSynthPendingDepth 3

open _root_.Riemannian (ball)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The components of the difference `Q ψ^*g - g₀` of a multiple of the pull-back of the Riemannian
metric `g` by the map `ψ` and the metric `g₀` of `ℝ³`. -/
noncomputable def capDifference
    (g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x))
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (Q : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → M) : Riemannian.CovariantTensor 3 2 := fun I x =>
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := g₀.inner x
  (Q • Riemannian.pullbackMetric (F := EuclideanSpace ℝ (Fin 3)) g ψ x - B)
    (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)

/-- The map `ψ` is a diffeomorphism of the open set `B` onto an open subset of `M`, and on `B` the
metric `Q ψ^*g` is `δ`-close to `g₀`: with `S = Q ψ^*g - g₀` and the integral part `k` of `1/δ` the
supremum over `B` of `|S|² + |∇S|² + ⋯ + |∇ᵏS|²` is less than `δ²`, where `∇` and the norms are
those of `g₀`. -/
def IsCapMap
    (g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x))
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (δ Q : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → M) (B : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ ψ B ∧ Set.InjOn ψ B ∧
    ∃ ε ∈ Set.Ico 0 δ, ∀ x ∈ B, ∑ j ∈ Finset.range (⌊1 / δ⌋₊ + 1),
      Riemannian.tensorNormSq g₀.inner
        (Riemannian.iteratedCovariantDerivative g₀.inner (capDifference g₀ g Q ψ) j) x ≤ ε ^ 2

/-- The subset `U` of the three-manifold `M` is a **`δ`-almost standard cap** of the Riemannian
metric `g`, with the core `V` and the tip `p`: up to scale it is nearly the ball `B` of radius
`5 + 1/δ` about the tip `0` of the standard initial metric `g₀`. This means that for some `Q > 0`
there is a diffeomorphism `ψ` of `B` onto the open set `U` such that `Q ψ^*g` is `δ`-close to `g₀`,
as in `Published3.RicciFlow.IsCapMap`, the core `V` is the image of the closed ball of radius `5`,
and `p = ψ 0`.

See more: standard notion (Bessières, Besson, Boileau, Maillot and Porti, Geometrisation of 3-Manifolds, Part II)
Convention: the standard initial metric, which the source fixes once and for all, is the argument g₀. -/
def IsAlmostStandardCap
    (g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x))
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (δ : ℝ) (U V : Set M) (p : M) : Prop :=
  let B := ball g₀ 0 (5 + 1 / δ)
  IsStandardInitialMetric g₀ ∧ 0 < δ ∧
    ∃ (Q : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → M), 0 < Q ∧ IsCapMap g₀ g δ Q ψ B ∧
      ψ '' B = U ∧ ψ '' closure (ball g₀ 0 5) = V ∧ ψ 0 = p

/-- The **surgered metric** `e^{-2f} (α m + (1 - α) g₀)` in the coordinates of the cap. Here `m` is
the metric of the neck, scaled to be close to the round cylinder, and `g₀` is the metric of the cap,
a standard initial metric up to scale. The cut-off function `α` is one on the part of the neck that
stays and zero near the tip; it glues the two metrics. The bending function `f` is zero where the
metric of the neck does not change, and the conformal factor `e^{-2f}` bends the neck into the cap.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Chapter 13)
Convention: the sources bend the neck by various functions f, such as C e^{-q/s} at the distance s > 0 from the start of the surgery; here f and the cut-off function are any functions. The formula is meant for 0 ≤ α ≤ 1. -/
noncomputable def surgeredMetric
    (g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (f α : EuclideanSpace ℝ (Fin 3) → ℝ)
    (m : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  Real.exp (-2 * f x) • (α x • m x + (1 - α x) • g₀ x)

end Published3.RicciFlow
