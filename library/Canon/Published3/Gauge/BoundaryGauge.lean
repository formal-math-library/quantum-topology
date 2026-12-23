/-
Gauge transformations that are trivial at the boundary.
-/
import Canon.Gauge.KapustinWitten
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Gauge transformations at a Nahm pole

The Nahm pole boundary condition allows only the gauge transformations that are trivial at the
boundary `y = 0`.  On a pair of a connection and a one-form with values in the adjoint bundle, both
given by components in coordinates, a gauge transformation `h` acts by
`A ↦ h⁻¹ A h + h⁻¹ dh` and `Φ ↦ h⁻¹ Φ h`.

## Main definition

* `Published3.KapustinWitten.IsBoundaryGauge G U h k A Φ A' Φ'`: the map `h`, with inverse `k`, is
  such a transformation and takes `(A, Φ)` to `(A', Φ')`.
-/

open Filter Set
open scoped ContDiff Topology

namespace Published3.KapustinWitten

open _root_.KapustinWitten

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The one-form `h⁻¹ Φ h`, for the map `h` with the inverse `k`. -/
def conjugate (h k : Coord → 𝔸) (Φ : Coord → Fin 4 → 𝔸) (z : Coord) (μ : Fin 4) : 𝔸 :=
  k z * Φ z μ * h z

/-- The one-form `h⁻¹ dh`, for the map `h` with the inverse `k`. -/
noncomputable def pureGauge (h k : Coord → 𝔸) (z : Coord) (μ : Fin 4) : 𝔸 :=
  k z * fderiv ℝ h z (Pi.single μ 1)

/-- The map `h`, with the inverse `k`, is a **gauge transformation trivial at the boundary** that
takes the fields `(A, Φ)` to `(A', Φ')` on the part `y ≥ 0` of the open set `U`: for `y > 0` it is
smooth with values in the group `G`, and `A' = h⁻¹ A h + h⁻¹ dh` and `Φ' = h⁻¹ Φ h`; at the boundary
points of `U` it tends to `1`.

See more: mazzeo-witten-nahm-pole-boundary p.11
Convention: at the boundary a limit is asked of `h` alone, not of its derivatives; `y` is the last coordinate; the fields are given by their components. -/
def IsBoundaryGauge (G : Submonoid 𝔸) (U : TopologicalSpace.Opens Coord) (h k : Coord → 𝔸)
    (A Φ A' Φ' : Coord → Fin 4 → 𝔸) : Prop :=
  let V : Set Coord := U ∩ {z | 0 < z 3}
  ContDiffOn ℝ ∞ h V ∧ (MapsTo h V G ∧ MapsTo k V G ∧ EqOn (h * k) 1 V ∧ EqOn (k * h) 1 V) ∧
    EqOn A' (conjugate h k A + pureGauge h k) V ∧ EqOn Φ' (conjugate h k Φ) V ∧
    ∀ z ∈ U, z 3 = 0 → Tendsto h (𝓝[V] z) (𝓝 1)

end Published3.KapustinWitten
