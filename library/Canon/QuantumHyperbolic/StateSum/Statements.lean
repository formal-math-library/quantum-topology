/-
The theorems of Baseilhac and Benedetti on quantum hyperbolic invariants.
-/
import Canon.QuantumHyperbolic.StateSum
import Canon.Kashaev.OfLink
import Canon.Knot.SphereMirror
import Canon.TopManifold.Closed
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Quantum hyperbolic invariants

Existence of charged D-triangulations, invariance of the normalised state sum up to sign and
roots of unity, the invariant of oriented triples that it defines, and its value on a knot in the
3-sphere with trivial character.
-/

open scoped Manifold unitInterval

namespace QuantumHyperbolic

universe u

/-- Every triple `(W, L, ρ)` of a closed connected oriented 3-manifold, a non-empty tame link and
a representation of the fundamental group in `PSL(2, ℂ)` has a charged D-triangulation.

Catalogue: qt-thm-w-existence-of-decorated-charged-d-triangulations
First proved or stated (we believe): Baseilhac, Benedetti (2004), Quantum hyperbolic invariants of 3-manifolds with PSL(2,C)-characters. -/
theorem exists_dTriangulation {W : Type u} [TopologicalSpace W] [ConnectedSpace W]
    (hW : TopManifold.IsClosedManifold 3 W) (_μ : TopManifold.ROrientation ℤ 3 W) {L : Set W}
    (hL : IsTameLink L) (hne : L.Nonempty) {x₀ : W}
    (ρ : FundamentalGroup W x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    Nonempty (DTriangulation W L ρ) :=
  sorry

/-- For odd `N ≥ 3` two charged D-triangulations of one triple, their edge sets realising links
`L` and `L'` in one ambient isotopy class, have state sums that differ by a sign and an `N`-th
root of unity; the characters are conjugate.

Catalogue: qt-thm-w-invariance-of-the-baseilhacbenedetti-quantum-hyp
First proved or stated (we believe): Baseilhac, Benedetti (2004), Quantum hyperbolic invariants of 3-manifolds with PSL(2,C)-characters. -/
theorem stateSum_invariant {W : Type u} [TopologicalSpace W] [ConnectedSpace W]
    (hW : TopManifold.IsClosedManifold 3 W) (μ : TopManifold.ROrientation ℤ 3 W) {L L' : Set W}
    (hL : IsTameLink L) (hne : L.Nonempty) (Φ : C(W × I, W))
    (hΦ : ∀ s, IsHomeomorph fun w => Φ (w, s)) (hΦ₀ : ∀ w, Φ (w, 0) = w)
    (hΦ₁ : (fun w => Φ (w, 1)) '' L = L') {x₀ : W}
    (ρ ρ' : FundamentalGroup W x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (hρ : ∃ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ, ∀ a, ρ' a = g * ρ a * g⁻¹)
    (T : DTriangulation W L ρ) (T' : DTriangulation W L' ρ') (N : ℕ) [NeZero N] (hN : Odd N) (hN3 : 3 ≤ N) :
    ∃ ε ξ : ℂ, (ε = 1 ∨ ε = -1) ∧ ξ ^ N = 1 ∧
      stateSum T' N μ = ε * ξ * stateSum T N μ :=
  sorry

/-- The quantum hyperbolic invariant `H_N (W, L, ρ)`: every triple has a charged D-triangulation;
the state sums of two of them differ by a `2N`-th root of unity, so their `2N`-th powers are
equal; and the same holds for triangulations of two triples when an orientation-preserving
homeomorphism takes the one link to the other and the one character to the other.

Catalogue: qt-thm-w-quantum-hyperbolic-invariant-h-n-m-l-of-baseilha
First proved or stated (we believe): Baseilhac, Benedetti (2004), Quantum hyperbolic invariants of 3-manifolds with PSL(2,C)-characters. -/
theorem exists_quantumHyperbolicInvariant {W W' : Type u} [TopologicalSpace W]
    [TopologicalSpace W'] [ConnectedSpace W] [ConnectedSpace W']
    (hW : TopManifold.IsClosedManifold 3 W) (hW' : TopManifold.IsClosedManifold 3 W')
    (μ : TopManifold.ROrientation ℤ 3 W) (μ' : TopManifold.ROrientation ℤ 3 W')
    {L : Set W} {L' : Set W'} (hL : IsTameLink L) (hne : L.Nonempty) {x₀ : W}
    (ρ : FundamentalGroup W x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (N : ℕ) [NeZero N] (hN : Odd N) (hN3 : 3 ≤ N) :
    Nonempty (DTriangulation W L ρ) ∧
      (∀ T₁ T₂ : DTriangulation W L ρ,
        (∃ ξ : ℂ, ξ ^ (2 * N) = 1 ∧ stateSum T₂ N μ = ξ * stateSum T₁ N μ) ∧
          stateSum T₂ N μ ^ (2 * N) = stateSum T₁ N μ ^ (2 * N)) ∧
      ∀ f : W ≃ₜ W', IsOrientationPreserving μ μ' f →
        f '' L = L' →
        ∀ ρ' : FundamentalGroup W' (f x₀) →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
          (∃ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ, ∀ a,
            ρ a = g * ρ' (FundamentalGroup.map ⟨f, f.continuous⟩ x₀ a) * g⁻¹) →
          ∀ (T : DTriangulation W L ρ) (T' : DTriangulation W' L' ρ'),
            (∃ ξ : ℂ, ξ ^ (2 * N) = 1 ∧ stateSum T' N μ' = ξ * stateSum T N μ) ∧
              stateSum T' N μ' ^ (2 * N) = stateSum T N μ ^ (2 * N) :=
  sorry

/-- For odd `N ≥ 3`, a knot `K` in the 3-sphere and the trivial character, the quantum hyperbolic
invariant of the mirror image of `K` is Kashaev's invariant `⟨K⟩_N` up to a sign and an `N`-th root
of unity: the mirror image has a charged D-triangulation, the state sums of any two of them differ
by a sign and such a root, and `N²` times each, the state sum with the factor `N^(2-n₀)` that gives
the unknot the value `1`, is `⟨K⟩_N` up to them.

Catalogue: qt-thm-w-quantum-hyperbolic-invariant-of-a-knot-in-the-3
Convention: with the norm `N^(-n₀)` the claim fails (unknot: `N^(-2)`, `⟨K⟩_N = 1`), so `H_N` is `N^(2-n₀)·∑ = N²·stateSum`. `S³` is oriented as the boundary of the ball: there the mirror image of `K` has `⟨K⟩_N`, and for `K` itself the claim, as we read and formalise it, fails in Lean at the trefoil.
First proved or stated (we believe): Baseilhac, Benedetti (2011), The Kashaev and quantum hyperbolic link invariants. -/
theorem stateSum_knot_eq_kashaev
    (μ : TopManifold.ROrientation ℤ 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hμ : IsOutwardFirstOrientation μ)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (N : ℕ) [NeZero N] (hN : Odd N)
    (hN3 : 3 ≤ N) :
    Nonempty (DTriangulation _ K.sphereMirror.carrier
        (1 : FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀ →*
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) ∧
      (∀ T T' : DTriangulation _ K.sphereMirror.carrier
          (1 : FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀ →*
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
        ∃ ε ξ : ℂ, (ε = 1 ∨ ε = -1) ∧ ξ ^ N = 1 ∧ stateSum T' N μ = ε * ξ * stateSum T N μ) ∧
      ∀ T : DTriangulation _ K.sphereMirror.carrier
          (1 : FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀ →*
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
        ∃ ε ξ : ℂ, (ε = 1 ∨ ε = -1) ∧ ξ ^ N = 1 ∧
          (N : ℂ) ^ 2 * stateSum T N μ = ε * ξ * Kashaev.ofLink K N :=
  sorry

end QuantumHyperbolic
