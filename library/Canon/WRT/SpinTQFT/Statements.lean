/-
The spin TQFT of Blanchet and Masbaum from quantum sl₂ at levels k ≡ 2 mod 4: statement.
-/
import Canon.Bordism.HirzebruchDefect
import Canon.Bordism.SpinP1TQFT
import Canon.Export.TQFT.LevelConstants
import Canon.Published2.CharacteristicSet
import Canon.Published2.CharacteristicSublink
import Canon.QuantumRep.Colour
import Canon.Topology.ThreeManifold.TuraevViro.ColourWeight
import Canon.TuraevViro.Admissible
import Canon.WRT.SpinRefinement
import Mathlib.GroupTheory.OrderOfElement

/-!
# The spin quantum field theory of `sl₂` at levels `k ≡ 2 mod 4`

The theorem of Blanchet and Masbaum: at these levels the quantum invariants of spin 3-manifolds
extend to a spin topological quantum field theory on surfaces and bordisms with p₁-structure.
-/

open scoped Manifold ContDiff
open BordismB

namespace WRT

/-- **The spin TQFT from quantum `sl₂` at level `k ≡ 2 (mod 4)`.**  Let `r = k + 2` and let `A` be
a complex root of unity of order `4r`.

* The colours `e_0, …, e_{r-2}` have nonzero values `⟨e_i⟩`; the last one is a fermion: it has
  the value `1` and the twist `-1`, and the only colour admissible with it and `e_i` is
  `e_{r-2-i}`.
* On a result of surgery on a framed link the spin structures correspond bijectively to the
  characteristic sublinks, by their values on the meridians.
* Every spin structure `σ` has exactly one spin part `z` in the normalisation with the value `1` at
  the 3-sphere.  Let `η ≠ 0` be the invariant of the 3-sphere in the normalisation of Blanchet,
  Habegger, Masbaum and Vogel, and `τ_r(M, σ) = η z`.  The spin structures are finite in number, and
  the numbers `τ_r(M, σ)` add up to their invariant `τ_r(M)`.
* Let `Δ = η ⟨ω⟩_{U₊}`, where `⟨ω⟩_{U₊}` is the value of the unknot with framing `1` and colour
  `ω = ∑ ⟨e_i⟩ e_i`.  It is not `0`, and they correct the anomaly by a number `κ` with `κ³ = Δ`.
  There is a number `c ≠ 0`, and for each such `κ` a spin TQFT `Z` on surfaces and bordisms with
  p₁-structure, such that every closed connected 3-manifold `M` with a spin structure `σ` and a
  p₁-structure `α` is a morphism of the empty surface, and its number under `Z` is
  `c κ^(-h) τ_r(M, σ)`, where the integer `h` is the Hirzebruch defect of `α`; over the spin
  structures of `M` these numbers add up to `c κ^(-h) τ_r(M)`, which is `c` times their
  `Z_r(M, α)`.

Catalogue: qt-thm-w-spin-tqft-from-quantum-sl2-at-level-k-2-mod-4
First proved or stated (we believe): Blanchet, Masbaum (1996), Topological quantum field theories for surfaces with spin structure. -/
theorem exists_spin_tqft (k : ℕ) (hk : 0 < k) (hk4 : k % 4 = 2) (A : ℂˣ)
    (hA : orderOf A = 4 * (k + 2)) :
    ((∀ i ≤ k, TuraevViro.colourWeight ((A : ℂ) ^ 2) i ≠ 0) ∧
      TuraevViro.colourWeight ((A : ℂ) ^ 2) k = 1 ∧ QuantumRep.twistValue (A : ℂ) k = -1 ∧
      ∀ i ≤ k, ∀ j, TuraevViro.Admissible (k + 2) k i j ↔ j = k - i) ∧
    ∃ η : ℂ, η ≠ 0 ∧
    IsPairValue (2 * (k + 2)) A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) ∅ η ∧
    (∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle o),
      (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
        Kirby.IsSurgeryExterior L T M o g →
          (∀ σ : Manifold.SpinStructureB o p₀, ∃! C : Finset (Fin m),
            Published2.IsCharacteristicSet (L.toLink.linkingMatrix L.framing) C ∧
              Published2.SpinSurgery.IsCharacteristicSublink σ g T C) ∧
          ∀ C : Finset (Fin m),
            Published2.IsCharacteristicSet (L.toLink.linkingMatrix L.framing) C →
              ∃! σ : Manifold.SpinStructureB o p₀,
                Published2.SpinSurgery.IsCharacteristicSublink σ g T C) ∧
      (∀ σ : Manifold.SpinStructureB o p₀, ∃! z, IsSpinPartValue (k + 2) A σ z) ∧
      Finite (Manifold.SpinStructureB o p₀) ∧
      ∀ τ : Manifold.SpinStructureB o p₀ → ℂ,
        (∀ σ, IsSpinPartValue (k + 2) A σ (τ σ)) →
          ∀ z : ℂ, IsPairValue (2 * (k + 2)) A M o ∅ z ↔ z = ∑ᶠ σ, η * τ σ) ∧
    ∃ Δ : ℂˣ, (Δ : ℂ) = Export.levelKappa (2 * (k + 2)) A ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∀ κ : ℂˣ, κ ^ 3 = Δ → ∃ Z : SpinP1TQFT,
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (o : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle o)
        (α : Manifold.P1Lift o 0),
        (∃! h : ℤ, IsHirzebruchDefect α h) ∧
        (∀ σ : Manifold.SpinStructureB o p₀, ∃ X : SpinP1Bordism ∅ ∅, X.IsClosedManifold σ α) ∧
        (∀ (σ : Manifold.SpinStructureB o p₀) (X : SpinP1Bordism ∅ ∅) (h : ℤ) (z : ℂ),
          X.IsClosedManifold σ α → IsHirzebruchDefect α h → IsSpinPartValue (k + 2) A σ z →
            Z.closedValue X = c * ((κ ^ (-h) : ℂˣ) * (η * z))) ∧
        ∀ X : Manifold.SpinStructureB o p₀ → SpinP1Bordism ∅ ∅,
          (∀ σ, (X σ).IsClosedManifold σ α) →
            ∀ (h : ℤ) (z : ℂ), IsHirzebruchDefect α h → IsPairValue (2 * (k + 2)) A M o ∅ z →
              ∑ᶠ σ, Z.closedValue (X σ) = c * ((κ ^ (-h) : ℂˣ) * z) :=
  sorry

end WRT
