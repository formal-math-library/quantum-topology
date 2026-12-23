import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryLinkingForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMelvinGaussSum
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace
import Canon.Other.Proofs.Manifold.CupCube
import Canon.Other.Proofs.Manifold.HomologySphere
import Canon.Other.Proofs.Manifold.LinkingForm
import Canon.Other.Proofs.Manifold.Rokhlin
import Canon.Other.Proofs.QuantumInvariant.KirbyMelvin
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyMelvinNormalisation
import Mathlib.Algebra.Module.ZMod

/-!
# The invariant `τ₃` of Kirby and Melvin: proof
-/

noncomputable section

namespace Canon

/-- `τ₃` exists, is determined by the linking form, vanishes exactly when a class modulo two of
degree one has non-zero cube and is otherwise an eighth root of unity times a power of `√2`, and is
a normalised Gauss sum of the linking form.

Route: the manifold is surgery on a framed link (`lickorish_wallace_proved`) with a blackboard
diagram (`SpatialFramedLink.exists_representsFramed`), and there `τ₃` is a normalised sum of
`i ^ (v A v)` over the sublinks, `A` the linking matrix
(`SpatialFramedLink.IsKirbyMelvinValue.eq_parityGaussSum`). With `A` congruent to `B ⊕ 0` that sum
is the conjugate Gauss sum of `B⁻¹` (`normalised_sum_parityWeight`); the linking form is
`-(x · w) / k` in the presentation by `A`
(`ClosedOrientedManifold.IsPresentedBy.exists_linkingForm`),
so the sign is `ε = 1`. The sum vanishes exactly when some `v` in the kernel of `A` modulo two
has `v A v` not divisible by four (`sum_parityWeight_eq_zero_iff`). Departure from Kirby and
Melvin: that this is a non-zero cube is computed with cochains on the surgery, a cube being
summed over the new solid tori (`SpatialFramedLink.hasNonzeroCupCube_iff`), without Poincaré
duality or characteristic sublinks. No independence of the presentation is used: the formula gives
it. -/
theorem kirbyMelvin_three_eq_gaussSum_proved :
    (∀ (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (x₀ : M.carrier),
      (∃ lk : Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀) →+
          Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀) →+ AddCircle (1 : ℚ),
        IsLinkingForm M.orientation x₀ lk) ∧ ∃ x : ℂ, M.IsKirbyMelvinInvariant 3 x) ∧
    (∀ (M M' : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] [ConnectedSpace M'.carrier]
      (x₀ : M.carrier) (x₀' : M'.carrier)
      (lk : Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀) →+
        Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀) →+ AddCircle (1 : ℚ))
      (lk' : Submodule.torsion ℤ (AbelianizedFundamentalGroup M'.carrier x₀') →+
        Submodule.torsion ℤ (AbelianizedFundamentalGroup M'.carrier x₀') →+ AddCircle (1 : ℚ))
      (φ : AbelianizedFundamentalGroup M.carrier x₀ ≃+ AbelianizedFundamentalGroup M'.carrier x₀')
      (x x' : ℂ),
      IsLinkingForm M.orientation x₀ lk → IsLinkingForm M'.orientation x₀' lk' →
      (∀ (y z : Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀))
        (y' z' : Submodule.torsion ℤ (AbelianizedFundamentalGroup M'.carrier x₀')),
        φ y = y' → φ z = z' → lk' y' z' = lk y z) →
      M.IsKirbyMelvinInvariant 3 x → M'.IsKirbyMelvinInvariant 3 x' → x = x') ∧
    (∀ (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (x₀ : M.carrier) (x : ℂ),
      M.IsKirbyMelvinInvariant 3 x →
        (x = 0 ↔ HasNonzeroCupCube M.carrier) ∧
        (¬ HasNonzeroCupCube M.carrier → ∃ ω : ℂ, ω ^ 8 = 1 ∧
          x = ω * (Real.sqrt 2 : ℂ) ^
            Module.finrank (ZMod 2) (AbelianizedFundamentalGroup M.carrier x₀ →+ ZMod 2))) ∧
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (x₀ : M.carrier)
        (lk : Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀) →+
          Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀) →+ AddCircle (1 : ℚ))
        (x : ℂ),
        IsLinkingForm M.orientation x₀ lk → M.IsKirbyMelvinInvariant 3 x →
          x = (Real.sqrt 2 : ℂ) ^ Module.finrank ℤ (AbelianizedFundamentalGroup M.carrier x₀) *
            (Real.sqrt (Nat.card
              (Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀))) : ℂ)⁻¹ *
            linkingGaussSum ε lk := by
  have formula : ∀ (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (x₀ : M.carrier)
      (lk : Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀) →+
        Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀) →+ AddCircle (1 : ℚ))
      (x : ℂ), IsLinkingForm M.orientation x₀ lk → M.IsKirbyMelvinInvariant 3 x →
        x = (Real.sqrt 2 : ℂ) ^ Module.finrank ℤ (AbelianizedFundamentalGroup M.carrier x₀) *
          (Real.sqrt (Nat.card
            (Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀))) : ℂ)⁻¹ *
          linkingGaussSum 1 lk := by
    intro M _ x₀ lk x hlk ⟨L, hL, hx⟩
    obtain ⟨φ, hφ, hker, -, hval⟩ := hL.exists_linkingForm x₀
    exact hx.eq_linkingGaussSum hφ hker (hval lk hlk)
  refine ⟨fun M _ x₀ => ?_, ?_, fun M _ x₀ x ⟨L, hL, hx⟩ => ?_, 1, Or.inl rfl, formula⟩
  · obtain ⟨L, N, hN, hMN⟩ := lickorish_wallace_proved M
    have hL : M.IsPresentedBy L := ⟨N, hN, hMN.symm⟩
    obtain ⟨-, -, -, hlk, -⟩ := hL.exists_linkingForm x₀
    obtain ⟨D, hD⟩ := L.exists_representsFramed
    exact ⟨hlk, _, L, hL, by norm_num, D, hD, rfl⟩
  · intro M M' _ _ x₀ x₀' lk lk' φ x x' hlk hlk' hφ hx hx'
    rw [formula M x₀ lk x hlk hx, formula M' x₀' lk' x' hlk' hx']
    let e : Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀) ≃+
        Submodule.torsion ℤ (AbelianizedFundamentalGroup M'.carrier x₀') :=
      { toFun := fun y => ⟨φ y, by
          obtain ⟨c, hc⟩ := y.2
          exact ⟨c, show (c : ℤ) • φ y = 0 by
            rw [← map_zsmul,
              show (c : ℤ) • (y : AbelianizedFundamentalGroup M.carrier x₀) = 0 from hc,
              map_zero]⟩⟩
        invFun := fun y => ⟨φ.symm y, by
          obtain ⟨c, hc⟩ := y.2
          exact ⟨c, show (c : ℤ) • φ.symm y = 0 by
            rw [← map_zsmul,
              show (c : ℤ) • (y : AbelianizedFundamentalGroup M'.carrier x₀') = 0 from hc,
              map_zero]⟩⟩
        left_inv := fun y => Subtype.ext (φ.symm_apply_apply _)
        right_inv := fun y => Subtype.ext (φ.apply_symm_apply _)
        map_add' := fun a b => Subtype.ext (map_add φ _ _) }
    rw [φ.toIntLinearEquiv.finrank_eq, Nat.card_congr e.toEquiv, linkingGaussSum, linkingGaussSum,
      ← finsum_comp_equiv e.toEquiv (f := fun y => rationalCircleExp 1 (lk' y y))]
    congr 1
    exact finsum_congr fun y => congrArg _ (hφ y y (e y) (e y) rfl rfl).symm
  · have hiff := hL.kirbyMelvinValue_eq_zero_iff hx
    refine ⟨hiff, fun h => ?_⟩
    obtain ⟨φ, hφ, hker, -, -⟩ := hL.exists_linkingForm x₀
    exact hx.exists_eq_eighth_root hφ hker (mt hiff.1 h)

end Canon

end
