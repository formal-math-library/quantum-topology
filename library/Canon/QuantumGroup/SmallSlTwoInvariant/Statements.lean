/-
The Hennings invariant of the small quantum group of sl₂ and the SO(3) invariant: statements.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Hennings.BottomTangle
import Canon.Hopf.Ribbon
import Canon.QuantumGroup.SmallSlTwoInvariant

/-!
# The Hennings invariant of `u_ζ(sl₂)`

The theorem of Chen, Kuppum and Srinivasan: for a root of unity `ζ` of odd order, the Hennings
invariant `ψ_ζ` of quantum `sl₂` at `ζ` is the order of the first homology times the SO(3)
invariant `τ_ζ`; and it is `0` when the first homology is infinite.  The Hennings invariant is
`Hennings.IsBottomTangleInvariant` for the Hopf algebra `QuantumGroup.SmallSlTwo`, its R-matrix,
its ribbon element and a non-zero left integral on it.
-/

open scoped Manifold ContDiff

namespace QuantumGroup

namespace SmallSlTwo

/-- **The Hennings invariant of `u_ζ(sl₂)` is `|H₁|` times the SO(3) invariant on rational
homology spheres.**  Let `ℓ > 1` be odd and `ζ` a primitive complex `ℓ`-th root of unity.  Then:

* `u_ζ(sl₂)` has dimension `ℓ³`, is a factorizable ribbon Hopf algebra for `R_ζ` and `r`, and
  has a non-zero left integral on it;
* for every such integral and every closed connected oriented 3-manifold `M` with finite
  `H₁(M; ℤ)`, the Hennings invariant and `τ_ζ` of `M` have exactly one value each, `ψ` and `τ`,
  and `ψ = |H₁(M; ℤ)| τ`.

Convention: the coproduct is the one for which `R_ζ` is a universal R-matrix, `Δ E = E ⊗ K + 1 ⊗ E`; the integral, named right in the text and left in the source, is the source's, `(id ⊗ λ) Δ x = λ(x) 1`, any non-zero multiple, as this does not change the value.
Catalogue: qt-thm-w-hennings-invariant-of-u-sl2-equals-h-1-times-the
First proved or stated (we believe): Chen, Kuppum, Srinivasan (2007), On the relation between the WRT invariant and the Hennings invariant. -/
theorem hennings_eq_card_mul_wrt (ℓ : ℕ) [Fact (Odd ℓ)] (hℓ : 1 < ℓ) (ζ : ℂˣ)
    [Fact (IsPrimitiveRoot (ζ : ℂ) ℓ)] :
    Module.Finite ℂ (SmallSlTwo ζ ℓ) ∧ Module.finrank ℂ (SmallSlTwo ζ ℓ) = ℓ ^ 3 ∧
      Hopf.IsRibbonElement ℂ (rMatrix ζ ℓ) (ribbonElement ζ ℓ) ∧
      Hopf.IsFactorizable ℂ (rMatrix ζ ℓ) ∧
      (∃ lam : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ, Hopf.IsLeftIntegralOn ℂ lam ∧ lam ≠ 0) ∧
      ∀ lam : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ, Hopf.IsLeftIntegralOn ℂ lam → lam ≠ 0 →
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
          [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
          (o : Manifold.Orientation (𝓡∂ 3) M),
          Finite ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M)) →
          ∃ ψ τ : ℂ,
            (∀ z : ℂ, Hennings.IsBottomTangleInvariant ℂ (rMatrix ζ ℓ) (ribbonElement ζ ℓ) lam M
              o z ↔ z = ψ) ∧
            (∀ z : ℂ, IsWRTValue ζ ℓ M o z ↔ z = τ) ∧
            ψ = Nat.card ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M)) * τ :=
  sorry

/-- **The Hennings invariant of quantum `sl₂` vanishes when the first Betti number is
positive.**  Let `ℓ > 1` be odd and `ζ` a primitive complex `ℓ`-th root of unity.  Then:

* `u_ζ(sl₂)` is finite-dimensional and factorizable, `r` is its only ribbon element for `R_ζ`,
  and it has a non-zero left integral on it;
* for every such integral and every closed connected oriented 3-manifold `M` with infinite
  `H₁(M; ℤ)`, the Hennings invariant of `M` has exactly one value, and it is `0`.

Catalogue: qt-thm-w-vanishing-of-the-quantum-sl2-hennings-invariant
First proved or stated (we believe): Ohtsuki (1995), Invariants of 3-manifolds derived from universal invariants of framed links. -/
theorem hennings_eq_zero_of_infinite_homology (ℓ : ℕ) [Fact (Odd ℓ)] (hℓ : 1 < ℓ) (ζ : ℂˣ)
    [Fact (IsPrimitiveRoot (ζ : ℂ) ℓ)] :
    Module.Finite ℂ (SmallSlTwo ζ ℓ) ∧ Hopf.IsFactorizable ℂ (rMatrix ζ ℓ) ∧
      (∀ v : SmallSlTwo ζ ℓ,
        Hopf.IsRibbonElement ℂ (rMatrix ζ ℓ) v ↔ v = ribbonElement ζ ℓ) ∧
      (∃ lam : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ, Hopf.IsLeftIntegralOn ℂ lam ∧ lam ≠ 0) ∧
      ∀ lam : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ, Hopf.IsLeftIntegralOn ℂ lam → lam ≠ 0 →
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
          [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
          (o : Manifold.Orientation (𝓡∂ 3) M),
          Infinite ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M)) →
            ∀ z : ℂ, Hennings.IsBottomTangleInvariant ℂ (rMatrix ζ ℓ) (ribbonElement ζ ℓ) lam M
              o z ↔ z = 0 :=
  sorry

end SmallSlTwo

end QuantumGroup
