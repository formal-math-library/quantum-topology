/-
Sutured Floer homology detects tautness: proof.
-/
import Canon.Sutured.Floer.Proofs.InvarianceClauses
import Canon.Sutured.Floer.Proofs.IsolatedDiagram
import Canon.Sutured.Floer.Statements

/-!
# Tautness and sutured Floer homology: proof

* `Sutured.isTaut_iff_nontrivial_of_isSFH_proved`: sutured Floer homology detects tautness.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Sutured

open FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The proof of `Sutured.isTaut_iff_nontrivial_of_isSFH`.

Route: admissible diagrams exist by `FarFloer.Sutured.exists_isAdmissible_of_isBalanced`, and the
group of a system is the same for generic paths by `FarFloer.Sutured.hasPathIndependence_balanced`.
The published proof takes Gabai's hierarchy of taut manifolds down to a product, here along the
sheets of `Canon.Sutured.Piece.exists_descending_sheet`, and climbs it by the decomposition theorem;
departure: isolated flows climb the hierarchy
(`FarFloer.Sutured.TautFlow.exists_sideCopy_of_isTaut`), so a taut manifold has a diagram with an
isolated generator (`FarFloer.Sutured.exists_isIsolatedGenerator_of_isTaut`), whose class is not
zero modulo two (`FarFloer.Sutured.exists_hasGroupModTwo_nontrivial`): so the climb of flows
(`FarFloer.Sutured.TautFlow.hasIsolatedFlow_of_children`) stands in place of the decomposition
theorem, and the isolated flow of a piece without stages
(`FarFloer.Sutured.TautFlow.hasIsolatedFlow_of_noChain`) in place of the group of a product; and
invariance under moves (`FarFloer.Sutured.hasMoveInvariance_of_triangles`) with reduction modulo two
(`FarFloer.Signs.hasReductionModTwo_of_hasTamedWeights`) takes the class to every diagram. For the
vanishing on an irreducible manifold that is not taut, cited in the source, stands a diagram with a
finger system (`FarFloer.Sutured.hasGroup_punit_of_not_isTaut`). -/
theorem isTaut_iff_nontrivial_of_isSFH_proved (γ : SuturedManifold o) (hγ : γ.IsBalanced)
    (hM : Manifold3.IsIrreducible M) :
    (∃ D : BalancedDiagram γ, D.IsAdmissible) ∧
    (∀ (D : BalancedDiagram γ) [IsEmpty D.Surface], D.IsAdmissible →
      (γ.IsTaut ↔ Nontrivial (D.Generator →₀ ℤ))) ∧
    ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      (∃ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
        Nonempty T.Orientations) ∧
      ∀ (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (or : T.Orientations),
        T.HoldsForGenericPath fun J => (γ.IsTaut ↔ Nontrivial (T.homology J or Set.univ)) := by
  obtain ⟨-, hdet⟩ := taut_detection_of_moves hγ hM (hasPathIndependence_balanced γ)
    (hasReductionModTwo_balanced γ) (hasMoveInvariance_balanced γ)
    fun ht => exists_isIsolatedGenerator_of_isTaut hγ ht
  exact ⟨exists_isAdmissible_of_isBalanced hγ,
    fun D hS hD => hdet _ ⟨D, hD, Or.inl ⟨hS, ⟨AddEquiv.refl _⟩⟩⟩, fun D _ hD =>
    ⟨let ⟨T⟩ := D.nonempty_surfaceFloerData; ⟨T, T.nonempty_orientations⟩, fun T or => by
      obtain ⟨A, _, hA⟩ := hasPathIndependence_balanced γ D hD T or
      exact hA.mono fun J ⟨e⟩ =>
        (hdet A ⟨D, hD, Or.inr ⟨‹_›, T, or, hA⟩⟩).trans e.toEquiv.nontrivial_congr.symm⟩⟩

end Sutured

end
