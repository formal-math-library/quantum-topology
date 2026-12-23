import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MoveInvariants
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace

/-!
# Manifold invariants as invariants of framed links: proof
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- Invariants of closed connected oriented three-manifolds correspond bijectively to invariants
of framed links unchanged by Kirby moves, and by Fenn–Rourke moves.

Route: every manifold has a presentation (`lickorish_wallace_proved`) and two links present
homeomorphic manifolds exactly when joined by moves of either kind (Kirby's theorem and that of
Fenn and Rourke), so evaluation on surgery manifolds is a bijection (`exists_equiv_invariants`);
a link in the sphere is isotopic to one in space (`exists_equiv_sphereInvariants`). -/
theorem manifold_invariants_equiv_link_invariants_proved (k : Type*) :
    let Invariant := {τ : {M : ClosedOrientedManifold 3 // ConnectedSpace M.carrier} → k //
      ∀ M N, AreOrientedHomeomorphic M.1.orientation N.1.orientation → τ M = τ N}
    (∀ M : ClosedOrientedManifold 3, ConnectedSpace M.carrier →
      ∃ (L : SpatialFramedLink) (N : ClosedOrientedManifold 3),
        L.IsSurgeryPresentation N.orientation ∧
          AreOrientedHomeomorphic N.orientation M.orientation) ∧
    (∀ Move : SpatialFramedLink → SpatialFramedLink → Prop,
      Move = SpatialFramedLink.IsKirbyMove ∨ Move = SpatialFramedLink.IsFennRourkeMove →
      (∃ Φ : Invariant ≃ {τ : SpatialFramedLink → k //
            ∀ L L', L.IsIsotopicUnoriented L' ∨ Move L L' → τ L = τ L'},
        (∀ τ (L : SpatialFramedLink) M, L.IsSurgeryPresentation M.1.orientation →
          (Φ τ).1 L = τ.1 M) ∧
        ∀ τ M (L : SpatialFramedLink) (N : ClosedOrientedManifold 3),
          L.IsSurgeryPresentation N.orientation →
          AreOrientedHomeomorphic N.orientation M.1.orientation → (Φ.symm τ).1 M = τ.1 L) ∧
      ∃ Φ : Invariant ≃ {τ : FramedLink (𝓡 3) SphereThree → k //
            (∀ L L', L.IsIsotopic L' → τ L = τ L') ∧
              ∀ L L' : SpatialFramedLink, Move L L' → τ L.toSphereLink = τ L'.toSphereLink},
        (∀ τ (L : SpatialFramedLink) M, L.IsSurgeryPresentation M.1.orientation →
          (Φ τ).1 L.toSphereLink = τ.1 M) ∧
        ∀ τ M (L : SpatialFramedLink) (N : ClosedOrientedManifold 3),
          L.IsSurgeryPresentation N.orientation →
          AreOrientedHomeomorphic N.orientation M.1.orientation →
            (Φ.symm τ).1 M = τ.1 L.toSphereLink) := by
  intro Invariant
  have hsurj : ∀ M : ClosedOrientedManifold 3, ConnectedSpace M.carrier →
      ∃ (L : SpatialFramedLink) (N : ClosedOrientedManifold 3),
        L.IsSurgeryPresentation N.orientation ∧
          AreOrientedHomeomorphic N.orientation M.orientation := fun M _ =>
    let ⟨L, N, hL, h⟩ := lickorish_wallace_proved M
    ⟨L, N, hL, h.symm⟩
  refine ⟨hsurj, fun Move hMove => ?_⟩
  rcases hMove with rfl | rfl
  · exact ⟨SpatialFramedLink.exists_equiv_invariants k
      (fun _ _ _ _ h h' => h.areOrientedHomeomorphic_iff_isKirbyEquivalent h') hsurj,
      SpatialFramedLink.exists_equiv_sphereInvariants k
        (fun _ _ _ _ h h' => h.areOrientedHomeomorphic_iff_isKirbyEquivalent h') hsurj⟩
  · exact ⟨SpatialFramedLink.exists_equiv_invariants k
      (fun _ _ _ _ h h' => h.areOrientedHomeomorphic_iff_isFennRourkeEquivalent h') hsurj,
      SpatialFramedLink.exists_equiv_sphereInvariants k
        (fun _ _ _ _ h h' => h.areOrientedHomeomorphic_iff_isFennRourkeEquivalent h') hsurj⟩

end Canon
