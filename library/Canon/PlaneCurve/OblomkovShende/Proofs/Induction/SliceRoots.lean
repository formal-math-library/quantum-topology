/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Intersection

/-!
# Root systems of monic polynomials over the series in `x`

A root system with as many roots as the degree of a monic polynomial over `ℂ{x}`, all of them
roots of its slices, has exactly the roots of the slices, as they are distinct.  The roots may
start anywhere: a blow-up leaves clusters round several values.

## Main definitions

* `SkeinStructure.PlaneCurve.RootSystem.IsSliceRoots`.
-/

open Filter
open scoped Topology
open SkeinStructure.PlaneGerm (xSeries)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The system gives the roots of the slices of a monic polynomial of its number of roots. -/
def RootSystem.IsSliceRoots {n : ℕ} (S : RootSystem n) (P : Polynomial xSeries) : Prop :=
  P.Monic ∧ P.natDegree = n ∧
    ∀ i, ∀ᶠ T in 𝓝 0, (slice P (T ^ S.N)).eval (S.root i T) = 0

end SkeinStructure.PlaneCurve
