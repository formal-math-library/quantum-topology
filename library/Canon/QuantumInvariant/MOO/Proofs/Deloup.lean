/-
The Gauss sum invariant as a Reshetikhin–Turaev invariant: proof.
-/
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.QuantumInvariant.MOO.Proofs.InvariantValue
import Canon.QuantumInvariant.MOO.Statements

/-!
# The Gauss sum invariant of pointed modular categories: proof

Deloup's identification of the normalised Gauss sum at `MurakamiOhtsukiOkada.root N` with the
Reshetikhin–Turaev invariant of a pointed modular category on `ℤ/N`.
-/

open scoped Manifold ContDiff
open Metric CategoryTheory MonoidalCategory AlgebraicTopology

noncomputable section

universe v u

namespace MurakamiOhtsukiOkada

/-- The normalised Gauss sum is the normalised colour sum of every pointed category on `ℤ/N` with
twist `ζ ^ (x²)`, and so its Reshetikhin–Turaev invariant.

Route: such categories exist as graded vector spaces of the cyclic abelian 3-cocycle of `ζ`
(`TensorCat.exists_cyclic`) and are modular, the double braiding being `ζ ^ (2 x y)`
(`TensorCat.isModular_of_cyclic`), with global dimension `N` (`TensorCat.premodularDim_of_cyclic`),
the product of the two Gauss sums of one variable
(`MurakamiOhtsukiOkada.gaussSum_root_one_mul_neg_one`).  Their coloured closed braids take the value
`ζ ^ (xᵀ A x)`, by a cocycle argument on colourings instead of a comparison of braided categories
(`TensorCat.endScalar_colouredTrace_of_cyclic`), so the colour sum is the Gauss sum
(`MurakamiOhtsukiOkada.isColourSum_iff_eq_gaussSum`).  The linking matrix presents the first
homology of the surgered manifold with its linking pairing
(`Kirby.IsSurgery.exists_linkingPresentation`), which determine the Gauss sum and the nullity, so
that all surgery presentations of a manifold have the same value, without Kirby moves
(`MurakamiOhtsukiOkada.isInvariant_iff_mul_eq`). -/
theorem normalisedGaussSum_eq_reshetikhinTuraev_proved (N : ℕ) [NeZero N] (_hN : 2 ≤ N) :
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ), A.IsSymm → ∀ x y : Fin m → ℤ,
      (∀ i, (x i : ZMod N) = y i) →
        root N ^ dotProduct x (A.mulVec x) = root N ^ dotProduct y (A.mulVec y)) ∧
    gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 ∧
    gaussSum N (root N) (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 ∧
    gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ) *
      gaussSum N (root N) (-1 : Matrix (Fin 1) (Fin 1) ℤ) = N ∧
    (∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C)
      (_ : Limits.HasFiniteBiproducts C) (θ : 𝟭 C ≅ 𝟭 C) (V : ZMod N → C),
      TensorCat.IsPremodular ℂ θ ∧
        (∀ S : C, Simple S →
          TensorCat.IsInvertible S ∧ TensorCat.ribbonScalarDim ℂ θ S = 1) ∧
        (∀ x, Simple (V x)) ∧ (∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x)) ∧
        (∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y))) ∧
        ∀ x, TensorCat.twistScalar ℂ θ (V x) = root N ^ (x.val ^ 2)) ∧
    ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] [Limits.HasFiniteBiproducts C]
      (θ : 𝟭 C ≅ 𝟭 C) (V : ZMod N → C),
      TensorCat.IsPremodular ℂ θ →
      (∀ S : C, Simple S →
        TensorCat.IsInvertible S ∧ TensorCat.ribbonScalarDim ℂ θ S = 1) →
      (∀ x, Simple (V x)) → (∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x)) →
      (∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y))) →
      (∀ x, TensorCat.twistScalar ℂ θ (V x) = root N ^ (x.val ^ 2)) →
      TensorCat.IsModular ℂ θ ∧ TensorCat.premodularDim ℂ θ = N ∧
      ∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        let A := L.toLink.linkingMatrix L.framing
        let σp := (A.map (Int.cast : ℤ → ℝ)).posInertia
        let σm := (A.map (Int.cast : ℤ → ℝ)).negInertia
        let D : ℂ := (Real.sqrt N : ℂ)
        (∃! F : ℂ, ReshetikhinTuraev.IsColourSum ℂ θ V L F) ∧
        ∀ F : ℂ, ReshetikhinTuraev.IsColourSum ℂ θ V L F →
          let τ : ℂ := F /
            ((∑ y, TensorCat.twistScalar ℂ θ (V y)) ^ σp *
              (∑ y, (TensorCat.twistScalar ℂ θ (V y))⁻¹) ^ σm * D ^ (m - σp - σm))
          normalisedGaussSum N (root N) A = D ^ (m - σp - σm) * τ ∧
          (A.det ≠ 0 → normalisedGaussSum N (root N) A = τ) ∧
          ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
            [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
            [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M),
            Kirby.IsSurgery L M o →
              (∀ z : ℂ, ReshetikhinTuraev.IsInvariant ℂ θ D M o z ↔ D * z = τ) ∧
              (A.det ≠ 0 ↔ Manifold3.IsRationalHomologySphere (𝓡∂ 3) M) := by
  have h₁ := root_pow_two_mul (N := N)
  have h₂ := root_pow_mul_self (N := N)
  refine ⟨fun m A hA x y h => Matrix.zpow_dotProduct_mulVec_eq_of_intCast_eq h₁ h₂ hA h,
    gaussSum_root_one_ne_zero, gaussSum_root_neg_one_ne_zero, gaussSum_root_one_mul_neg_one,
    TensorCat.exists_cyclic h₁ h₂, ?_⟩
  intro C _ _ _ _ _ _ _ θ V hP hS hs hu hadd htw
  have hd : ∀ S : C, Simple S → TensorCat.ribbonScalarDim ℂ θ S = 1 := fun S h => (hS S h).2
  refine ⟨TensorCat.isModular_of_cyclic hP hd hs hu hadd htw h₁ h₂ orderOf_root_sq,
    TensorCat.premodularDim_of_cyclic hP hd hs hu, fun m L => ⟨?_, fun F hF => ?_⟩⟩
  · exact ⟨_, (isColourSum_iff_eq_gaussSum hP hd hs hu hadd htw h₁ h₂ L _).2 rfl,
      fun F hF => (isColourSum_iff_eq_gaussSum hP hd hs hu hadd htw h₁ h₂ L F).1 hF⟩
  · obtain ⟨hZ, hdet⟩ := normalisedGaussSum_eq_of_isColourSum hP hd hs hu hadd htw L F hF
    refine ⟨hZ, hdet, fun M _ _ _ _ _ _ _ o h => ⟨fun z => ?_, ?_⟩⟩
    · refine (isInvariant_iff_mul_eq hP hd hs hu hadd htw h z).trans ?_
      rw [hZ]
      exact mul_right_inj' (pow_ne_zero _ (Complex.ofReal_ne_zero.2
        (Real.sqrt_ne_zero'.2 (by exact_mod_cast NeZero.pos N))))
    · have := h.connectedSpace
      exact ⟨fun hA => ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance,
          inferInstance, h.finite_homology_iff.2 hA⟩,
        fun hM => h.finite_homology_iff.1 hM.2.2.2.2.2⟩

end MurakamiOhtsukiOkada
