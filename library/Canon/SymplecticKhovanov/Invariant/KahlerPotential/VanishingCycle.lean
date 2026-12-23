/-
Relative vanishing cycles for a Kähler potential.
-/
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Transport

/-!
# Relative vanishing cycles for a Kähler potential

Horizontal lines, for the form `-ddᶜΦ`, into the critical set of a singular last fibre give relative
vanishing cycles.  For `Φ = ‖y‖² / 4` these are the cycles of `EmbeddedKahler`.

## Main definitions

* `KahlerPotential.IsRelativeVanishingCycle Φ F K s₀ L`.
-/

open EmbeddedKahler Set Filter
open scoped Topology

namespace KahlerPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The points of `F s₀` whose horizontal lines up to times before `1` converge, as the time
tends to `1`, to a point of `K`. -/
def vanishingSet (Φ : E → ℝ) (F : ℝ → Set E) (K : Set E) (s₀ : ℝ) : Set E :=
  {y | ∃ u : ℝ → E, u s₀ = y ∧ IsTransportLine Φ F 0 u (Ico s₀ 1) ∧
    ∃ k ∈ K, Tendsto u (𝓝[<] (1 : ℝ)) (𝓝 k)}

/-- The relative vanishing cycle `L`, in the fibre `F s₀` over a time `s₀ < 1` of a path into a
critical value, of the compact set `K` of critical points in the last fibre `F 1`, for the Kähler
potential `Φ`: the points of `F s₀` that naive parallel transport carries, as the time tends to `1`,
to a point of `K`.  The time `s₀` is so near to `1` that no point is lost: all lines into `K` that
begin at later times extend back to `s₀`.  In the collisions of two eigenvalues on the slice each
compact exact submanifold of the singular locus has such cycles:
`KahlerPotential.exists_isRelativeVanishingCycle`.

See more: seidel-smith-link-invariant-symplectic p.23
Convention: `F` is any smooth family, for the source's fibres of `π` over a path; `K` need not be Lagrangian; a line from a point means that transport is defined near it. -/
structure IsRelativeVanishingCycle (Φ : E → ℝ) (F : ℝ → Set E) (K : Set E) (s₀ : ℝ) (L : Set E) :
    Prop where
  isKahlerPotential : IsKahlerPotential Φ
  lt_one : s₀ < 1
  isSmoothFamilyAt : ∀ s ∈ Ico s₀ 1, ∀ y ∈ F s, IsSmoothFamilyAt F (Ico s₀ 1) s y
  isCompact : IsCompact K
  isCriticalAt : ∀ y ∈ K, IsCriticalAt F (Icc s₀ 1) 1 y
  exists_isTransportLine : ∀ s ∈ Ico s₀ 1, ∀ y ∈ vanishingSet Φ F K s,
    ∃ u : ℝ → E, u s = y ∧ IsTransportLine Φ F 0 u (Ico s₀ 1)
  eq_vanishingSet : L = vanishingSet Φ F K s₀

end KahlerPotential
