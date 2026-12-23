/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Teichmuller.Decorated.Statements

/-!
# Lambda lengths: proofs

* `Teichmuller.DecoratedSpace.exists_homeomorph_lambdaLength_proved`.
-/

open Topology

namespace Teichmuller.DecoratedSpace

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {F E : Type*}

/-- **Penner's lambda-length coordinates.**

Route: Penner's reconstruction: the triangulation is lifted to a Farey set of cusps, a point is
given by its horocycle vectors (`Teichmuller.exists_isVectorModel_of_point`), and positive numbers
on the arcs give vectors and through them a point (`Teichmuller.exists_isVectorModel_pennerVec`),
unique by rigidity of the vectors (`Teichmuller.eq_of_signedLength_eq`).  The signed length is
unique by `Teichmuller.DecoratedSpace.HasSignedLength.unique`.  Departures: analyticity is read
from one closed curve, the product of the two parabolics at the ends of the arc, of length `L`
with `2 cosh (L / 2) = 2 + h h' λ²` (`Teichmuller.exists_curve_lambdaLength`); the inverse is
continuous because traces and horocycle lengths are continuous in the vectors
(`Teichmuller.exists_continuous_lengthFunction`,
`Teichmuller.exists_continuous_horocycleLength`).  The hypotheses `n ≥ 1` and `2g - 2 + n > 0`
follow from the triangulation and are not used. -/
theorem exists_homeomorph_lambdaLength_proved (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) (T : Surface.IdealTriangulation S F E) :
    Finite E ∧
      (∀ (x : DecoratedSpace ι) (e : E), HasSignedLength x (T.edgeSet e)
          (signedLength x (T.edgeSet e)) ∧
        ∀ δ, HasSignedLength x (T.edgeSet e) δ → δ = signedLength x (T.edgeSet e)) ∧
      (∀ e, IsRealAnalytic fun x : DecoratedSpace ι => pennerCoordinate x (T.edgeSet e)) ∧
      ∃ Φ : DecoratedSpace ι ≃ₜ (E → {r : ℝ // 0 < r}),
        ∀ x e, (Φ x e : ℝ) = pennerCoordinate x (T.edgeSet e) :=
  Teichmuller.exists_homeomorph_lambdaLength hS T

end Teichmuller.DecoratedSpace
