/-
Sutured Floer homology detects products: proof.
-/
import Canon.Sutured.Floer.Proofs.InvarianceClauses
import Canon.Sutured.Floer.Proofs.Product.PartsAssembly
import Canon.Sutured.Floer.Statements

/-!
# Products and sutured Floer homology: proof

* `Sutured.isProduct_iff_of_isSFH_proved`: sutured Floer homology detects products.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Sutured

open FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The proof of `Sutured.isProduct_iff_of_isSFH`.

Route: admissible diagrams exist by `FarFloer.Sutured.exists_isAdmissible_of_isBalanced`, and the
group of a system is the same for generic paths by `FarFloer.Sutured.hasPathIndependence_balanced`.
A product has a diagram without circles, so the integers
(`FarFloer.Sutured.hasGroup_int_of_isProduct`). For a taut manifold that is no product the published
proof reduces to horizontally prime rational homology products, by the rank of knot Floer homology,
Gabai's lemma on product annuli, one-handles, horizontal decompositions and the characteristic
product region, and applies the decomposition theorem and the rank of taut manifolds to two
decompositions whose outer structures a norm inequality and Chern classes tell apart; departure:
none of this is used. Along sheets of two opposite classes with taut children
(`FarFloer.Sutured.exists_opposite_descending_sheets`, for Scharlemann's theorem on taut
decompositions) parts pass back from the children, and a piece without two has germs onto, hence is
a product (`FarFloer.Sutured.exists_pieceModel_hasTwoParts`,
`FarFloer.Sutured.isProduct_of_isGermOnto`), so such a manifold copies a side with two odd parts of
a flow, which give rank two modulo two
(`FarFloer.Sutured.exists_hasGroupModTwo_two_le_finrank_of_isTaut`), and the integers would give two
classes (`FarFloer.Sutured.natCard_homologyModTwo_of_equiv_int`). One that is not taut has zero
group (`FarFloer.Sutured.hasGroup_punit_of_not_isTaut`). Groups pass between diagrams by
`FarFloer.Sutured.hasMoveInvariance_of_triangles`. -/
theorem isProduct_iff_of_isSFH_proved (γ : SuturedManifold o) (hγ : γ.IsBalanced)
    (hM : Manifold3.IsIrreducible M) :
    (∃ D : BalancedDiagram γ, D.IsAdmissible) ∧
    (∀ (D : BalancedDiagram γ) [IsEmpty D.Surface], D.IsAdmissible →
      (Nonempty ((D.Generator →₀ ℤ) ≃+ ℤ) ↔ γ.IsProduct)) ∧
    ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      (∃ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
        Nonempty T.Orientations) ∧
      ∀ (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (or : T.Orientations),
        T.HoldsForGenericPath fun J =>
          (Nonempty (T.homology J or Set.univ ≃+ ℤ) ↔ γ.IsProduct) := by
  obtain ⟨-, hdet⟩ := product_detection_of_moves hγ hM (hasPathIndependence_balanced γ)
    (hasReductionModTwo_balanced γ) (hasMoveInvariance_balanced γ)
    fun ht hp => exists_hasGroupModTwo_two_le_finrank_of_isTaut ht hγ hp
  exact ⟨exists_isAdmissible_of_isBalanced hγ,
    fun D hS hD => hdet _ ⟨D, hD, Or.inl ⟨hS, ⟨AddEquiv.refl _⟩⟩⟩, fun D _ hD =>
    ⟨let ⟨T⟩ := D.nonempty_surfaceFloerData; ⟨T, T.nonempty_orientations⟩, fun T or => by
      obtain ⟨A, _, hA⟩ := hasPathIndependence_balanced γ D hD T or
      exact hA.mono fun J ⟨e⟩ => Iff.trans ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩
        (hdet A ⟨D, hD, Or.inr ⟨‹_›, T, or, hA⟩⟩)⟩⟩

end Sutured

end
