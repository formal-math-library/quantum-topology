import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FaceEdges
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideOrder
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleChart
import Canon.Other.Proofs.Lemmas.Skein.Stated.BoundarySideOrder
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Basic

/-!
# The order of the boundary of a piece over the sides of its face

The lift of a face to its piece runs along each edge of the piece in the direction of the
boundary.

## Main results

* `Canon.SurfaceGluing.boundaryPrecedes_lift`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.SurfaceGluing

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- Along a side of a face the lift to the piece over it runs in the direction of the boundary. -/
theorem boundaryPrecedes_lift (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) {f : Fin T.numFaces} {k : Fin G.numPieces}
    {ψ : EuclideanSpace ℝ (Fin 2) → (G.piece k).punctured} {E : Fin 3 ≃ Fin (Tp k).numEdges}
    (hψc : ContinuousOn ψ truncatedTriangle)
    (hψ : ∀ z ∈ truncatedTriangle, (G.proj k (ψ z) : S.carrier) = T.face f z)
    (hside : ∀ m, ∀ z ∈ stdTriangleSide m,
      (ψ z : (G.piece k).carrier) ∈ ((Tp k).edge (E m)).inner)
    (hrot : ∀ f₀, ∃ d, ∀ m, E m = (Tp k).side f₀ (m + d)) (m : Fin 3) {s s' : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1) (hlt : s < s') :
    (G.piece k).BoundaryPrecedes (ψ (sidePath m s)).1 (ψ (sidePath m s')).1 := by
  have hF := ((htri k).numFaces_eq_one_and_side_injective (Tp k)).1
  set f₀ : Fin (Tp k).numFaces := ⟨0, by omega⟩
  obtain ⟨d, hd⟩ := hrot f₀
  obtain ⟨w, hwc, hwt, hwl, hwr⟩ := (htri k).exists_face_inverse (Tp k) f₀
  let h : EuclideanPlane → EuclideanPlane := fun z => w (ψ z).1
  have hhs : ∀ n, MapsTo h (stdTriangleSide n) (stdTriangleSide (n + d)) := fun n z hz => by
    obtain ⟨y, hy, hye⟩ := ((Tp k).face_side f₀ (n + d)).surjOn (hd n ▸ hside n z hz)
    show w (ψ z).1 ∈ _
    rw [← hye, hwl (stdTriangleSide_subset _ hy)]
    exact hy
  have hint : MapsTo h stdTriangleInterior stdTriangleInterior := fun z hz => by
    rcases mem_interior_or_side (hwt (ψ z).2) with hi | ⟨n, hn⟩
    · exact hi
    · have hedge : (ψ z).1 ∈ ((Tp k).edge ((Tp k).side f₀ n)).inner :=
        hwr (ψ z).1 ▸ ((Tp k).face_side f₀ n).mapsTo hn
      exact absurd (hψ z (stdTriangleInterior_subset_truncatedTriangle hz) ▸
        proj_mem_inner hG hedge)
        ((T.edge_face_disjoint _ f).notMem_of_mem_right ⟨z, hz, rfl⟩)
  have hψi := injOn_lift_face hψ E.injective hside
  have hinj : InjOn h truncatedTriangle := fun a ha b hb hab => hψi ha hb <| Subtype.ext <| by
    rw [← hwr (ψ a).1, ← hwr (ψ b).1]
    exact congrArg _ hab
  have hmem : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → sidePath m r ∈ stdTriangleSide m := fun hr =>
    sidePath_image m ▸ mem_image_of_mem _ hr
  obtain ⟨t, ht, e⟩ := (sidePath_image (m + d)).superset (hhs m (hmem hs))
  obtain ⟨t', ht', e'⟩ := (sidePath_image (m + d)).superset (hhs m (hmem hs'))
  rw [← hwr (ψ (sidePath m s)).1, ← hwr (ψ (sidePath m s')).1,
    show w (ψ (sidePath m s)).1 = sidePath (m + d) t from e.symm,
    show w (ψ (sidePath m s')).1 = sidePath (m + d) t' from e'.symm]
  exact (Tp k).boundaryPrecedes_sidePath (edge_isBoundary htri k _) ht ht' (lt_of_mapsTo_sides
    (hwc.comp_continuousOn (continuous_subtype_val.comp_continuousOn hψc)) hinj hint hhs hs hs'
    ht ht' e.symm e'.symm hlt)

end Canon.SurfaceGluing
