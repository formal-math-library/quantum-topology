/-
The approximated Seiberg-Witten map: the finite-dimensional approximation `L + pr ∘ C` of a map
`L + C` between Hilbert spaces.
-/
import Canon.RepresentationTheory.Pin2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# The approximated Seiberg-Witten map

On a spin four-manifold with vanishing first Betti number the Seiberg-Witten equations with the
Coulomb gauge condition give a map `SW = L + C` between two Hilbert spaces: `L` is a Fredholm
operator, `C` sends bounded sets to relatively compact sets, the preimage of a small closed ball
is bounded, and `SW` commutes with actions of the group `Pin(2)`.  For a finite-dimensional
invariant subspace `V₂` of the target which is transverse to the image of `L`, the map
`L + pr_{V₂} ∘ C` from `V₁ = L⁻¹(V₂)` to `V₂` is a finite-dimensional approximation of `SW`.

## Main definitions

* `SeibergWitten.IsSeibergWittenType ρ₁ ρ₂ L C`: the three properties of the pair `(L, C)`.
* `SeibergWitten.IsApproximatedMap ρ₁ ρ₂ L C V₂ f`: the map `f : L⁻¹(V₂) → V₂` is the
  approximated Seiberg-Witten map of `L + C` for the subspace `V₂`.
-/

open Quaternion Metric

namespace SeibergWitten

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The three properties of the Seiberg-Witten map `SW = L + C` between the real Hilbert spaces
`H₁` and `H₂`, on which `Pin(2)` acts through `ρ₁` and `ρ₂`.

(I) `SW` is continuous, its linear part `L` is a Fredholm operator, and `C` sends every bounded
set to a set with compact closure.  (II) There are `R₀ > 0` and `ε > 0` such that the preimage
under `SW` of the closed ball of radius `ε` about `0` contains `0` and lies in the closed ball
of radius `R₀` about `0`.  (III) `SW` commutes with the two actions. -/
def IsSeibergWittenType [CompleteSpace H₁] [CompleteSpace H₂] (ρ₁ : pin2 →* (H₁ ≃ₗᵢ[ℝ] H₁))
    (ρ₂ : pin2 →* (H₂ ≃ₗᵢ[ℝ] H₂)) (L : H₁ →L[ℝ] H₂) (C : H₁ → H₂) : Prop :=
  (Continuous (fun x => L x + C x) ∧ L.IsFredholm ∧
      ∀ s : Set H₁, Bornology.IsBounded s → IsCompact (closure (C '' s))) ∧
    (∃ R₀ > 0, ∃ ε > 0, (0 : H₁) ∈ (fun x => L x + C x) ⁻¹' closedBall 0 ε ∧
      (fun x => L x + C x) ⁻¹' closedBall 0 ε ⊆ closedBall 0 R₀) ∧
    ∀ g x, L (ρ₁ g x) + C (ρ₁ g x) = ρ₂ g (L x + C x)

/-- The map `f : V₁ → V₂` is the approximated Seiberg-Witten map of `SW = L + C` for the
subspace `V₂`, where `V₁ = L⁻¹(V₂)`.

Here `SW = L + C` is a map between the real Hilbert spaces `H₁` and `H₂` with the three
properties of the Seiberg-Witten map (`SeibergWitten.IsSeibergWittenType`): `L` is Fredholm and
`C` sends bounded sets to relatively compact sets, the preimage of a small closed ball is
bounded, and `SW` commutes with the actions `ρ₁`, `ρ₂` of `Pin(2)`, the group
`Quaternion.pin2` of the unit quaternions `e^{iθ}` and `j e^{iθ}`.  The subspace `V₂` of `H₂` is
finite-dimensional, invariant under `Pin(2)` and transverse to the image of `L`, that is
`V₂ + L(H₁) = H₂`.  Then `f = L + pr_{V₂} ∘ C` on `V₁`, with `pr_{V₂}` the orthogonal projection
of `H₂` onto `V₂`.

See more: hopkins-lin-shi-xu-10-8 p.5
See more: hopkins-lin-shi-xu-10-8 p.6
Convention: relation `f = SW˜_apr` on any `SW˜ = L + C` of real Hilbert spaces with (I)-(III): the map of `M` (spin, `b₁ = 0`) enters only through them; Pin(2) acts by linear isometries; `C` sends bounded sets to relatively compact sets (allowed departure). -/
def IsApproximatedMap [CompleteSpace H₁] [CompleteSpace H₂] (ρ₁ : pin2 →* (H₁ ≃ₗᵢ[ℝ] H₁))
    (ρ₂ : pin2 →* (H₂ ≃ₗᵢ[ℝ] H₂)) (L : H₁ →L[ℝ] H₂) (C : H₁ → H₂)
    (V₂ : Submodule ℝ H₂) [FiniteDimensional ℝ V₂]
    (f : V₂.comap (L : H₁ →ₗ[ℝ] H₂) → V₂) : Prop :=
  IsSeibergWittenType ρ₁ ρ₂ L C ∧ (∀ g, ∀ v ∈ V₂, ρ₂ g v ∈ V₂) ∧
    V₂ ⊔ LinearMap.range (L : H₁ →ₗ[ℝ] H₂) = ⊤ ∧
    ∀ v : V₂.comap (L : H₁ →ₗ[ℝ] H₂), f v = ⟨L v, v.2⟩ + V₂.orthogonalProjectionOnto (C v)

end SeibergWitten
