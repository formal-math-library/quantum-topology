/-
Sutured Floer homology over the field with two elements detects tautness: proof.
-/
import Canon.Sutured.Floer.Proofs.InvarianceClauses
import Canon.Sutured.Floer.Proofs.IsolatedDiagram
import Canon.Sutured.TautNonvanishing.Statements

/-!
# Taut sutured manifolds have non-zero homology: proof

* `Sutured.homologyModTwo_nontrivial_of_isTaut_proved`: over the field with two elements the
  homology of a taut balanced sutured manifold is non-zero, and that of an irreducible one that is
  not taut is zero.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Sutured

open FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M}

/-- **Taut sutured manifolds have non-zero homology modulo two**, and irreducible ones that are not
taut have homology zero.

Route: admissible diagrams exist by `Sutured.SuturedManifold.IsBalanced.exists_admissibleDiagram`.
Juhász climbs a taut hierarchy, which Gabai constructed, down to a product by the decomposition
theorem.  Departure: isolated flows climb the hierarchy
(`FarFloer.Sutured.exists_isIsolatedGenerator_of_isTaut`), so a taut manifold has a diagram with an
isolated generator, whose class is not zero (`FarFloer.Sutured.exists_hasGroupModTwo_nontrivial`),
and invariance under moves takes it to every diagram.  On an irreducible manifold that is not taut a
diagram with a finger system has no integral homology, as in the source's reference
(`FarFloer.Sutured.hasGroup_punit_of_not_isTaut`); then there is none modulo two either
(`FarFloer.Sutured.nontrivial_homology_of_modTwo`). -/
theorem homologyModTwo_nontrivial_of_isTaut_proved (γ : SuturedManifold o) (hγ : γ.IsBalanced) :
    (∃ D : BalancedDiagram γ, D.IsAdmissible ∧ (Nonempty M → Nonempty D.Surface)) ∧
    ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      Nonempty (SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) ∧
      ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
        (γ.IsTaut → T.HoldsForGenericPath fun J => Nontrivial (D.homologyModTwo T J)) ∧
        (Manifold3.IsIrreducible M → ¬ γ.IsTaut →
          T.HoldsForGenericPath fun J => Subsingleton (D.homologyModTwo T J)) := by
  refine ⟨hγ.exists_admissibleDiagram, fun D _ hD => ⟨D.nonempty_surfaceFloerData, fun T => ?_⟩⟩
  have : Nonempty M := ⟨D.inclusion (Classical.arbitrary _)⟩
  have hkept := (hasMoveInvariance_balanced γ).isKeptByMoves_hasGroupModTwo hγ
    (hasReductionModTwo_balanced γ)
  refine ⟨fun ht => ?_, fun hM ht => ?_⟩
  · obtain ⟨E, _, x, hE, hx⟩ := exists_isIsolatedGenerator_of_isTaut hγ ht
    obtain ⟨G, hG, hEG⟩ := exists_hasGroupModTwo_nontrivial hE hx
    exact ((hkept G).holds hE @hEG hD T).mono fun J ⟨e⟩ => e.toEquiv.nontrivial
  · obtain ⟨or⟩ := T.nonempty_orientations
    have h := hasGroup_punit_of_not_isTaut hγ hM (hasPathIndependence_balanced γ)
      (hasReductionModTwo_balanced γ) (hasMoveInvariance_balanced γ) ht D hD T or
    refine (h.and (hasReductionModTwo_balanced γ D hD T or)).mono fun J ⟨⟨e⟩, hJ⟩ => ?_
    by_contra hn
    have := not_subsingleton_iff_nontrivial.1 hn
    have := nontrivial_homology_of_modTwo J or hJ.1 hJ.2 this
    exact not_subsingleton _ e.toEquiv.subsingleton

end Sutured

end
