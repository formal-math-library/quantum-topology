/-
The spin TQFT of Blanchet and Masbaum from quantum sl₂ at levels k ≡ 2 mod 4: proof.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.P1.Existence
import Canon.WRT.SpinTQFT.Statements

/-!
# The spin quantum field theory of `sl₂` at levels `k ≡ 2 mod 4`: proof

The universal construction gives a spin theory on surfaces and bordisms with weights, and minus a
third of the Hirzebruch defect carries it to `p₁`-structures.

## Main result

* `WRT.exists_spin_tqft_proved`: the theorem.
-/

open scoped Manifold ContDiff
open BordismB

namespace WRT

/-- **The spin TQFT from quantum `sl₂` at level `k ≡ 2 (mod 4)`.**

Route: the colours are `Canon.sl2_colours_of_mod_four_eq_two`; spin structures, spin parts and
their sum are `WRT.spinParts_of_orderOf`.  The theory is `WRT.exists_spinP1TQFT`.  As in the source
it comes by the universal construction, on the category of spin linked bordisms
(`WRT.exists_theory_of_channel`, with duals `BordismB.ExtendedSpinSurface.hasBentDual` and the
invariant `BordismB.ExtendedSpinSurface.tau`).  Departures: a spin part does not depend on the
presentation because it is a mean of brackets with loops coloured by the fermion, which are
invariants of links in the manifold (`Canon.SpinModular.IsSpinPairValue.unique`), where the source
compares characteristic sublinks by Kirby moves; the construction is made with Walker's
weights and Lagrangian subspaces (`WRT.exists_spinExtendedTQFT_isWeightScalar`) and carried to
`p₁`-structures by minus a third of the Hirzebruch defect, which obeys the exchange rule of the
weights (`BordismB.P1Cobordism.isExchangeInvariant_defect`); surjectivity of tensors does not go
through the surgery axiom of spin Kirby calculus: connected surfaces are trace objects by the
junction relation drawn from the bijective tensor of `θ_p`
(`BordismB.ExtendedSpinSurface.isTraceObject_of_coevaluation`, `Canon.exists_bhmv_tqft_proved`),
unions are decomposed by the sphere relation (`BordismB.ExtendedSpinSurface.isDecomposed_pair`), and
the odd part of the Lie torus is a line with symmetry `-1`, from which the super vector spaces are
built (`BordismB.ExtendedSpinSurface.nonempty_channel`). -/
theorem exists_spin_tqft_proved (k : ℕ) (hk : 0 < k) (hk4 : k % 4 = 2) (A : ℂˣ)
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
  have ⟨Δ, hΔ⟩ := exists_units_eq_kappa hA
  have ⟨c, hc, h⟩ := exists_spinP1TQFT k hk4 A hA
  ⟨Canon.sl2_colours_of_mod_four_eq_two k hk4 A hA, eta (2 * (k + 2)) A,
    eta_ne_zero_of_orderOf hA, FurtherTheory.TwistEigenvalue.isPairValue_empty (2 * (k + 2)) A,
    fun _ _ _ _ _ _ _ o p₀ => spinParts_of_orderOf k hk4 A hA o p₀,
    Δ, hΔ, c, hc, fun κ h3 => h κ (by rw [← hΔ, ← h3, Units.val_pow_eq_pow_val])⟩

end WRT
