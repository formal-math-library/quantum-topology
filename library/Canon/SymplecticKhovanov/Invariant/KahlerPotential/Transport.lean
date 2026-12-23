/-
Rescaled parallel transport for a Kähler potential.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Transport
import Canon.SymplecticKhovanov.Invariant.KahlerPotential

/-!
# Parallel transport for a Kähler potential

A family `F s` of complex submanifolds of a vector space with the Kähler form `-ddᶜΦ` has a parallel
transport, whose vectors are orthogonal to the fibres.  The rescaled transport subtracts `σ` times
the gradients of `Φ` on the fibres, which keeps a sublevel set of `Φ` invariant, and then follows
the gradient flow of the last fibre for the time `σ`.  For `Φ = ‖y‖² / 4` these are the notions of
`EmbeddedKahler`.

## Main definitions

* `KahlerPotential.IsTransportLine Φ F σ u I`, `KahlerPotential.IsLiouvilleLine Φ Y u I`.
* `KahlerPotential.IsRescaledTransport Φ F c σ U`.
-/

open EmbeddedKahler Set

noncomputable section

namespace KahlerPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The curve `u`, over the set `I` of times, is an integral curve of the parallel transport field
of the family `F` for the form `ω = -ddᶜΦ`, minus `σ` times the gradient of `Φ` on the fibres: it
lies in `F s` at the time `s`, and its velocity `V` there has `ω(V, w) + σ (-dᶜΦ)(w) = 0` for all
vectors `w` tangent to `F s`.  Over a path in the base of a holomorphic map these are the integral
curves of the source's field: `KahlerPotential.isTransportLine_preimage_iff`. -/
def IsTransportLine (Φ : E → ℝ) (F : ℝ → Set E) (σ : ℝ) (u : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, u s ∈ F s ∧ ∃ V, HasDerivWithinAt u V I s ∧
    ∀ w ∈ tangent (F s) (u s), kahlerForm Φ (u s) V w + σ * liouvilleForm Φ (u s) w = 0

/-- The curve `u`, over the set `I` of times, is an integral curve of the Liouville field of the
submanifold `Y`, the tangent field `V` with `ω(V, w) = (-dᶜΦ)(w)` for all tangent vectors `w`.  On a
complex submanifold it is the gradient of `Φ` for the Kähler metric:
`KahlerPotential.isLiouvilleLine_preimage_iff`. -/
def IsLiouvilleLine (Φ : E → ℝ) (Y : Set E) (u : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, u s ∈ Y ∧ ∃ V ∈ tangent Y (u s), HasDerivWithinAt u V I s ∧
    ∀ w ∈ tangent Y (u s), kahlerForm Φ (u s) V w = liouvilleForm Φ (u s) w

/-- The transport field of the family `F` minus `σ` times the fibrewise Liouville field points
into the sublevel set `{Φ ≤ c}` along its boundary: at each time in `[0, 1]` the vector of the field
at a point with `Φ = c`, given as the velocity of some curve in the family, lowers `Φ`. -/
def IsInwardAtLevel (Φ : E → ℝ) (F : ℝ → Set E) (c σ : ℝ) : Prop :=
  ∀ u : ℝ → E, (∀ r ∈ Icc (0 : ℝ) 1, u r ∈ F r) → ∀ s ∈ Icc (0 : ℝ) 1, Φ (u s) = c →
    ∀ V, HasDerivWithinAt u V (Icc 0 1) s →
      (∀ w ∈ tangent (F s) (u s), kahlerForm Φ (u s) V w + σ * liouvilleForm Φ (u s) w = 0) →
        fderiv ℝ Φ (u s) V < 0

/-- Rescaled symplectic parallel transport at the level `c` of the Kähler potential `Φ`, along a
path whose fibres are the `F s` with `s` in `[0, 1]`, given with its paths `U y`.  The fibres form a
smooth family of complex submanifolds on which `Φ` is proper, and `c` is above all critical values
of `Φ` on them.  The rescaling `σ` is so large that the transport field minus `σ` times the gradient
of `Φ` on the fibres lowers `Φ` wherever `Φ = c`.  From each point `y` of the first fibre with
`Φ y ≤ c` the path follows this field for times in `[0, 1]`, and then the gradient flow of the last
fibre for the time `σ`.  The transport map is `y ↦ U y (1 + σ)`.  Over a path in the base of a
holomorphic map these are the source's vector fields and flows, written out in
`KahlerPotential.isRescaledTransport_preimage_iff`.  For `Φ = ‖y‖² / 4` this is
`EmbeddedKahler.IsRescaledTransport` (`KahlerPotential.isRescaledTransport_flat_iff`).

See more: seidel-smith-link-invariant-symplectic p.21
Convention: the fibration over the path is given by its fibres; the intermediate maps are those of the paths at earlier times. -/
structure IsRescaledTransport (Φ : E → ℝ) (F : ℝ → Set E) (c σ : ℝ) (U : E → ℝ → E) : Prop where
  isKahlerPotential : IsKahlerPotential Φ
  isSmoothFamilyAt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ F s, IsSmoothFamilyAt F (Icc 0 1) s y
  isCompact_sublevel (a : ℝ) :
    IsCompact {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ F p.1 ∧ Φ p.2 ≤ a}
  level_pos : 0 < c
  critical_lt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ F s,
    (∀ w ∈ tangent (F s) y, fderiv ℝ Φ y w = 0) → Φ y < c
  rescaling_pos : 0 < σ
  isInwardAtLevel : IsInwardAtLevel Φ F c σ
  start : ∀ y ∈ F 0, Φ y ≤ c → U y 0 = y
  isTransportLine : ∀ y ∈ F 0, Φ y ≤ c → IsTransportLine Φ F σ (U y) (Icc 0 1)
  isLiouvilleLine : ∀ y ∈ F 0, Φ y ≤ c → IsLiouvilleLine Φ (F 1) (U y) (Icc 1 (1 + σ))

end KahlerPotential
