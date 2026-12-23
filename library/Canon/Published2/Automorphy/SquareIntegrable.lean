/-
Square integrable automorphic maps.
-/
import Canon.Published2.Automorphy.Factor
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Square integrable automorphic maps

Let `J` be a unitary automorphy factor of a countable group `G` that acts on a manifold `D` and
preserves a measure.  The norm of an automorphic map is invariant under `G`, so the integral of its
square over a fundamental domain does not depend on the domain.  The automorphic maps for which it
is finite are the square integrable sections of the flat bundle of `J` over the quotient.

## Main definitions

* `Published2.Automorphy.IsSquareIntegrable I μ J r`: the map `r` is automorphic for the unitary
  factor `J` and square integrable over the quotient.
-/

open MeasureTheory

namespace Published2.Automorphy

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D] [MeasurableSpace D] (μ : Measure D)
  {G : Type*} [Group G] [MulAction G D] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Let `J` be a unitary automorphy factor of a countable group `G` that acts on the manifold `D`
and preserves the measure `μ`.  The map `r` from `D` to `V` is **square integrable and automorphic**
for `J` if it is automorphic and measurable, and the integral of the square of its norm over a
fundamental domain of `G` is finite.

See more: standard textbooks
Convention: the group is countable and preserves the measure `μ`, so that the fundamental domain does not matter; it has one only if almost every stabiliser is trivial, so a group of matrices that contains `-1` is replaced by its image in the group of transformations. -/
def IsSquareIntegrable (J : G → D → V ≃L[𝕜] V) (r : D → V) : Prop :=
  Countable G ∧ (∀ g : G, MeasurePreserving (fun x : D => g • x) μ μ) ∧
    IsUnitaryFactor I J ∧ IsAutomorphic J r ∧ AEStronglyMeasurable r μ ∧
    ∃ F : Set D, IsFundamentalDomain G F μ ∧ ∫⁻ x in F, ‖r x‖ₑ ^ 2 ∂μ < ⊤

end Published2.Automorphy
