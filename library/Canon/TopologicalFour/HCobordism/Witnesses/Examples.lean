import Canon.Bordism.Witnesses.IntervalChain

/-!
# The ends of the interval

An example for orientations of boundaries.

## Main results

* `TopologicalFour.HCobordism.endValue_eq_one`, `linearCombination_one_eq_zero`: the coefficient
  of the end `1` in the boundary of a fundamental cycle of the unit interval is `1`, and the two
  coefficients sum to zero.
-/

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace TopologicalFour.HCobordism

/-- The boundary of the unit interval. -/
abbrev Ends := (𝓡∂ 1).boundary unitInterval

/-- The cochain of the two ends which is `1` at the end `1` and `0` at the end `0`. -/
def endValue : singularCochain Ends ℤ 0 := fun v =>
  if (1 / 2 : ℝ) < ((SingularSimplex.toMap v default : Ends) : unitInterval) then 1 else 0

/-- The inclusion of the two ends, on singular simplices of dimension zero. -/
abbrev inclEnds :=
  (TopCat.toSSet.map
    (TopCat.ofHom ((ContinuousMap.id unitInterval).restrict Ends))).app (op ⦋0⦌)

/-- A chain of the two ends carried to the boundary of a fundamental cycle of the interval has
coefficient `1` at the end `1`. -/
theorem endValue_eq_one {z : singularChain unitInterval 1}
    (hz : Manifold.IsFundamentalCycle (Manifold.Orientation.icc 0 1) z)
    {c : singularChain Ends 0}
    (hc : Finsupp.mapDomain inclEnds c = singularChainBoundary unitInterval 1 z) :
    Finsupp.linearCombination ℤ endValue c = 1 := by
  rw [← hz.linearCombination_boundary_unitInterval, ← hc, Finsupp.linearCombination_mapDomain]
  rfl

/-- The coefficients of the boundary of a chain of dimension one sum to zero, also when read on
the two ends. -/
theorem linearCombination_one_eq_zero {z : singularChain unitInterval 1}
    {c : singularChain Ends 0}
    (hc : Finsupp.mapDomain inclEnds c = singularChainBoundary unitInterval 1 z) :
    Finsupp.linearCombination ℤ (fun _ => (1 : ℤ)) c = 0 := by
  have h : Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))
      (singularChainBoundary unitInterval 1 z) = 0 := by
    rw [Manifold.linearCombination_singularChainBoundary]
    clear hc
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, hf, hg, add_zero]
    | single s r =>
      rw [Finsupp.linearCombination_single, singularCoboundary_zero_apply]
      simp
  rw [← hc, Finsupp.linearCombination_mapDomain] at h
  exact h

/-- The boundary of a chain of dimension one of the two ends has coefficient zero at each end. -/
theorem endValue_boundary (w : singularChain Ends 1) :
    Finsupp.linearCombination ℤ endValue (singularChainBoundary Ends 1 w) = 0 := by
  rw [Manifold.linearCombination_singularChainBoundary]
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, add_zero]
  | single s r =>
    have hconst : ∀ a b : stdSimplex ℝ (Fin 2),
        SingularSimplex.toMap s a = SingularSimplex.toMap s b := fun a b => by
      have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
        Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
      have : Finite Ends := by
        refine Set.Finite.to_subtype ?_
        rw [Ends, boundary_Icc]
        exact Set.toFinite _
      exact PreconnectedSpace.constant ‹_› (SingularSimplex.toMap s).continuous
    rw [Finsupp.linearCombination_single, singularCoboundary_zero_apply,
      Manifold.δ_zero_eq_vertexAt, Manifold.δ_one_eq_vertexAt,
      hconst (stdSimplex.vertex 1) (stdSimplex.vertex 0)]
    simp

end TopologicalFour.HCobordism
