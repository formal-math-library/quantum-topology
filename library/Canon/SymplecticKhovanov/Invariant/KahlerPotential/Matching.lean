/-
Lagrangian submanifolds of matchings for an asymptotically homogeneous potential.
-/
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.VanishingCycle
import Canon.SymplecticKhovanov.Invariant.Potential
import Canon.SymplecticKhovanov.Matching

/-!
# Lagrangian submanifolds of matchings for a potential on the slices

The construction of `Canon.SymplecticKhovanov.Matching` for the Kähler form of a potential: all
transport and all vanishing cycles are those of the potential `slicePotential n φ`, with the same
functions `φ` for all `n`.

## Main definitions

* `KahlerPotential.IsMatchingLagrangian φ n δ L`, `KahlerPotential.IsNestedMatchingLagrangian`.
-/

open EmbeddedKahler Set SymplecticKhovanov

noncomputable section

namespace KahlerPotential

/-- The subset `L` of the fibre over the endpoints of the ordered arcs `δ` is a Lagrangian of this
matching for the Kähler form of the potentials `slicePotential n φ`, by induction on the number of
arcs.  For no arc it is the point.  Else a Lagrangian of the later arcs is embedded as matrices with
double eigenvalue `0` and carried by rescaled transport, while its configuration is translated, to
the singular locus of the fibre over the collision of the ends of the first arc; its relative
vanishing cycle, at a time of this collision, is carried back by rescaled transport.  Every
crossingless matching has such a Lagrangian:
`SymplecticKhovanov.IsSlicePotential.exists_isMatchingLagrangian`.

See more: seidel-smith-link-invariant-symplectic p.38 ; seidel-smith-link-invariant-symplectic p.39
Convention: configurations are translated along straight lines; existence and uniqueness up to isotopy are not built in. -/
def IsMatchingLagrangian (φ : ℕ → ℂ → ℝ) : (n : ℕ) → (Fin n → ℝ → ℂ) → Set (Slice n) → Prop
  | 0, _, L => L = univ
  | n + 1, δ, L => IsCrossinglessMatching δ ∧
      ∃ (L' : Set (Slice n)) (c σ : ℝ) (U : Slice (n + 1) → ℝ → Slice (n + 1))
        (s₀ : ℝ) (V : Set (Slice (n + 1))) (c' σ' : ℝ)
        (U' : Slice (n + 1) → ℝ → Slice (n + 1)),
        IsMatchingLagrangian φ n (fun k => δ k.succ) L' ∧
        IsRescaledTransport (slicePotential (n + 1) φ) (lociPath δ) c σ U ∧
        (∀ y ∈ L', slicePotential (n + 1) φ (extendByZero n y) ≤ c) ∧
        0 ≤ s₀ ∧
        IsRelativeVanishingCycle (slicePotential (n + 1) φ)
          (fun s => fibre (n + 1) (collision δ s))
          ((fun y => U (extendByZero n y) (1 + σ)) '' L') s₀ V ∧
        IsRescaledTransport (slicePotential (n + 1) φ)
          (fun r => fibre (n + 1) (collision δ (s₀ * (1 - r)))) c' σ' U' ∧
        (∀ y ∈ V, slicePotential (n + 1) φ y ≤ c') ∧
        L = (fun y => U' y (1 + σ')) '' V

/-- The subset `L` of the fibre over the real eigenvalues `μ₁ < … < μ_{2n}` is a Lagrangian of the
nested matching, whose arcs in the upper half plane join `μ_i` to `μ_{2n+1-i}`, for the Kähler form
of the potentials `slicePotential n φ`.  There always is one:
`SymplecticKhovanov.IsSlicePotential.exists_isNestedMatchingLagrangian`.

See more: seidel-smith-link-invariant-symplectic p.41 ; seidel-smith-link-invariant-symplectic p.39 ; seidel-smith-link-invariant-symplectic p.38
Convention: the inner arcs collide first; concentric arcs of one shape are taken; all others are isotopic to them, and so are their Lagrangians; `μ` is meant with sum zero. -/
def IsNestedMatchingLagrangian (φ : ℕ → ℂ → ℝ) (n : ℕ) (μ : Fin (2 * n) → ℝ)
    (L : Set (Slice n)) : Prop :=
  StrictMono μ ∧ IsMatchingLagrangian φ n (nestedArcs μ) L

end KahlerPotential
