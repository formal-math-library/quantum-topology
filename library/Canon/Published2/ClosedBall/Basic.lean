/-
The closed unit ball as an oriented manifold with boundary.
-/
import Canon.Lemmas.Manifold.RegularSublevelChart
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Pullback
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The closed unit ball

## Main definitions

* `Published2.ClosedBall n`: the closed unit ball of `ℝⁿ`, a smooth manifold with boundary.
* `Published2.ClosedBall.orientation n`: its standard orientation.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2

/-- The **closed unit ball** of `ℝⁿ`.  For `n ≥ 1` it is a compact smooth manifold with boundary,
whose smooth structure comes from `ℝⁿ`.

See more: standard textbooks -/
def ClosedBall (n : ℕ) : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

namespace ClosedBall

variable {n : ℕ}

instance : TopologicalSpace (ClosedBall n) :=
  instTopologicalSpaceSubtype

instance : T2Space (ClosedBall n) :=
  inferInstanceAs (T2Space (Subtype _))

instance : CompactSpace (ClosedBall n) :=
  isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)

/-- The inclusion of the closed ball into `ℝⁿ`. -/
def val : ClosedBall n → EuclideanSpace ℝ (Fin n) :=
  Subtype.val

/-- The point of the closed ball given by a vector of norm at most one. -/
def mk (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ ≤ 1) : ClosedBall n :=
  ⟨v, mem_closedBall_zero_iff.2 hv⟩

variable [NeZero n]

/-- The closed ball has smooth coordinates at each of its points: it is the set of the points `y`
with `0 ≤ 1 - ‖y‖²`. -/
private theorem exists_domainChart (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ c : Manifold.DomainChart (𝓡∂ n) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      (x : EuclideanSpace ℝ (Fin n)) ∈ c.source := by
  by_cases hx : (x : EuclideanSpace ℝ (Fin n)) = 0
  · exact Manifold.DomainChart.exists_of_mem_interior finrank_euclideanSpace_fin
      (Metric.ball_subset_interior_closedBall (by simp [hx]))
  · refine Manifold.DomainChart.exists_of_regular finrank_euclideanSpace_fin isOpen_univ
      (Set.mem_univ _) (F := fun y => 1 - ‖y‖ ^ 2)
      (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn (fun h => hx ?_) fun y _ => ?_
    · have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => 1 - ‖y‖ ^ 2)
          (-(2 • innerSL ℝ (x : EuclideanSpace ℝ (Fin n)))) x :=
        (hasStrictFDerivAt_norm_sq _).hasFDerivAt.const_sub 1
      have h2 := congrArg (fun A => A (x : EuclideanSpace ℝ (Fin n))) (h1.fderiv.symm.trans h)
      simpa using h2
    · simp

instance : ChartedSpace (EuclideanHalfSpace n) (ClosedBall n) :=
  Manifold.DomainChart.chartedSpace exists_domainChart

instance : IsManifold (𝓡∂ n) ∞ (ClosedBall n) :=
  Manifold.DomainChart.isManifold exists_domainChart

private theorem contMDiff_val : ContMDiff (𝓡∂ n) (𝓡 n) ∞ (val : ClosedBall n → _) :=
  Manifold.DomainChart.contMDiff_val exists_domainChart

variable (n) in
/-- The **standard orientation** of the closed unit ball of `ℝⁿ`, for `n ≥ 1`: the one that it
inherits from `ℝⁿ`.

See more: standard textbooks -/
def orientation : Manifold.Orientation (𝓡∂ n) (ClosedBall n) :=
  (Manifold.Orientation.euclidean n).comap val (contMDiff_val.of_le (by simp))
    (Manifold.DomainChart.bijective_mfderiv_val exists_domainChart rfl)

end ClosedBall

end Published2
