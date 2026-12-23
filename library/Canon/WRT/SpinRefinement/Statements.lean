/-
Blanchet's decomposition of the quantum SU(2) invariant over spin structures: statement.
-/
import Canon.WRT.SpinRefinement
import Canon.WRT.KirbyMelvin
import Canon.Manifold.OrientedHomeomorphic
import Mathlib.Data.Int.ModEq
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The quantum `SU(2)` invariant as a sum over spin structures

The theorem of Blanchet, also found by Kirby and Melvin: at levels divisible by four the
invariant `τ_r` is the sum of invariants of the spin structures.
-/

open scoped Manifold ContDiff

namespace WRT

/-- **Blanchet's decomposition of the quantum `SU(2)` invariant over spin structures.**  The spin
structure of a characteristic sublink `C` is the restriction to the surgered manifold of the one on
the complement of the closed surface `F_C` in the 2-handlebody that extends across no component of
`F_C`.  It is the one with the value `-1` on the meridians of `C` and `1` on the others:
`FurtherNotions.SpinSurface.isSublinkSpinStructure_iff`, and for a given handlebody and surface
`FurtherNotions.SpinSurface.isBoundaryOf_iff_isMeridianValue`.

Let `r` be a positive integer divisible by `4`.

* The phase `ζ` has modulus one.
* For a framed link with linking matrix `l` and the result `M` of surgery on it, the spin
  structures of `M` correspond bijectively to the characteristic sublinks `C`: the components on
  whose meridians the spin structure differs from that of the 3-sphere.
* `τ_r(M)` of a closed connected oriented 3-manifold `M` exists and is the same for manifolds
  related by an orientation-preserving homeomorphism.
* Every spin structure has a value of `τ_r(M, σ)`, and values agree for spin structures that
  correspond under an orientation-preserving diffeomorphism; in particular they do not depend on
  the presentation.
* The spin structures are finite in number and `τ_r(M)` is the sum of their values.

Catalogue: qt-thm-w-blanchet-s-decomposition-of-the-su-2-quantum-inv
First proved or stated (we believe): Kirby, Melvin (1991), The 3-manifold invariants of Witten and Reshetikhin-Turaev for sl(2,C); Turaev (1990), State sum models in low-dimensional topology; Blanchet (1992), Invariants on three-manifolds with spin structure. -/
theorem kirbyMelvin_spin_decomposition (r : ℕ) (hr : 0 < r) (hr4 : 4 ∣ r) :
    ‖levelPhase r‖ = 1 ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle o),
      (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
        Kirby.IsSurgeryExterior L T M o g →
          (∀ σ : Manifold.SpinStructureB o p₀, ∃! C : Finset (Fin m),
            (∀ i, ∑ j ∈ C, L.toLink.linkingMatrix L.framing i j ≡
              L.toLink.linkingMatrix L.framing i i [ZMOD 2]) ∧
            ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T i
              (if i ∈ C then -1 else 1)) ∧
          ∀ C : Finset (Fin m),
            (∀ i, ∑ j ∈ C, L.toLink.linkingMatrix L.framing i j ≡
              L.toLink.linkingMatrix L.framing i i [ZMOD 2]) →
              ∃! σ : Manifold.SpinStructureB o p₀,
                ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T i
                  (if i ∈ C then -1 else 1)) ∧
      (∃ z, IsKirbyMelvinValue r M o z) ∧
      (∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
        (o' : Manifold.Orientation (𝓡 3) M') (f : M ≃ₜ M') (z z' : ℂ),
        o.HomeomorphPreserves o' f → IsKirbyMelvinValue r M o z →
          IsKirbyMelvinValue r M' o' z' → z = z') ∧
      (∀ σ : Manifold.SpinStructureB o p₀, ∃ z, IsKirbyMelvinSpinValue r σ z) ∧
      (∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
        (o' : Manifold.Orientation (𝓡 3) M') (p₀' : Manifold.OrientedFrameBundle o')
        (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (σ : Manifold.SpinStructureB o p₀)
        (σ' : Manifold.SpinStructureB o' p₀') (z z' : ℂ),
        o.Preserves o' Φ →
          Manifold.GeneralisedSpinStructure.IsPullback (c := (-1 : ℤˣ)) σ Φ σ' →
            IsKirbyMelvinSpinValue r σ z → IsKirbyMelvinSpinValue r σ' z' → z = z') ∧
      Finite (Manifold.SpinStructureB o p₀) ∧
      ∀ τ : Manifold.SpinStructureB o p₀ → ℂ,
        (∀ σ, IsKirbyMelvinSpinValue r σ (τ σ)) →
          ∀ z : ℂ, IsKirbyMelvinValue r M o z ↔ z = ∑ᶠ σ, τ σ :=
  sorry

end WRT
