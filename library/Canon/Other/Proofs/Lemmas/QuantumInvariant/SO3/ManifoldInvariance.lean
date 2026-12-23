import Canon.Other.Proofs.Lemmas.Knot.ProjectionExamples
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.DisjointUnionProduct
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EmptyLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ParityGaussInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentedExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BandSlideInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.WRTEmptyDiagram
import Canon.Other.Proofs.QuantumInvariant.WRT.DisjointUnion

/-!
# The `SO(3)` invariant of oriented three-manifolds

By Kirby's theorem and the invariance under Kirby moves `⟨·⟩'_r` has one value on a connected
oriented manifold, and by the theorem of Lickorish and Wallace it has one; hence every manifold
has exactly one multiplicative value. The 3-sphere, in either orientation, has the value `η'_r`.

## Main results

* `Canon.ClosedOrientedManifold.IsSO3RTInvariant.eq_of_areOrientedHomeomorphic`
* `Canon.ClosedOrientedManifold.exists_isSO3RTInvariant`
* `Canon.ClosedOrientedManifold.isSO3RTInvariant_iff_of_homeomorph_sphere`
* `Canon.ClosedOrientedManifold.existsUnique_isMultiplicativeSO3RTInvariant`
* `Canon.SpatialFramedLink.IsSurgeryPresentation.hasSameSO3RTValues`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

variable {M M' : ClosedOrientedManifold 3} {r : ℕ} {a : ℂˣ} {x y : ℂ}

/-- Presentations and values pass along orientation-preserving homeomorphisms. -/
theorem IsSO3RTInvariant.of_areOrientedHomeomorphic (h : M.IsSO3RTInvariant r a x)
    (e : AreOrientedHomeomorphic M.orientation M'.orientation) : M'.IsSO3RTInvariant r a x := by
  obtain ⟨hr, L, ⟨N, hN, hNM⟩, hx⟩ := h
  exact ⟨hr, L, ⟨N, hN, hNM.trans e⟩, hx⟩

/-- A manifold with a value is connected. -/
theorem IsSO3RTInvariant.connectedSpace (h : M.IsSO3RTInvariant r a x) :
    ConnectedSpace M.carrier := by
  obtain ⟨-, L, hL, -⟩ := h
  exact ClosedOrientedManifold.IsPresentedBy.connectedSpace hL

/-- Orientation-preservingly homeomorphic manifolds have at most one value `⟨·⟩'_r` between
them. -/
theorem IsSO3RTInvariant.eq_of_areOrientedHomeomorphic (h : M.IsSO3RTInvariant r a x)
    (h' : M'.IsSO3RTInvariant r a y)
    (e : AreOrientedHomeomorphic M.orientation M'.orientation) : x = y := by
  obtain ⟨⟨hr, hodd, ha⟩, L, ⟨N, hN, hNM⟩, hx⟩ := h
  obtain ⟨-, L', ⟨N', hN', hN'M⟩, hy⟩ := h'
  have hK : L.IsKirbyEquivalent L' :=
    (hN.areOrientedHomeomorphic_iff_isKirbyEquivalent hN').1 ((hNM.trans e).trans hN'M.symm)
  obtain ⟨D, hD⟩ := L'.exists_representsFramed
  exact ((hD.isSO3RTValue_iff x).1 ((hK.hasSameSO3RTValues r hr hodd a ha x).1 hx)).trans
    ((hD.isSO3RTValue_iff y).1 hy).symm

/-- A manifold has at most one value `⟨·⟩'_r`. -/
theorem IsSO3RTInvariant.eq (h : M.IsSO3RTInvariant r a x) (h' : M.IsSO3RTInvariant r a y) :
    x = y :=
  h.eq_of_areOrientedHomeomorphic h' (.refl _)

/-- A connected manifold has a value `⟨·⟩'_r`. -/
theorem exists_isSO3RTInvariant (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    (hr : 3 ≤ r) (hodd : Odd r) (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) :
    ∃ x, M.IsSO3RTInvariant r a x := by
  obtain ⟨L, hL⟩ := M.exists_isPresentedBy
  obtain ⟨D, hD⟩ := L.exists_representsFramed
  exact ⟨_, ⟨hr, hodd, ha⟩, L, hL, (hD.isSO3RTValue_iff _).2 rfl⟩

/-- The 3-sphere has the value `η'_r`. -/
theorem orientedSphereThree_isSO3RTInvariant (hr : 3 ≤ r) (hodd : Odd r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) :
    orientedSphereThree.IsSO3RTInvariant r a (LinkDiagram.so3Eta r a) := by
  have hP := KnotExample.circles_isProjectionOf_unlink 0
  refine ⟨⟨hr, hodd, ha⟩, (Link.unlink 0).blackboard hP.1.immersed,
    ⟨orientedSphereThree, SpatialFramedLink.isSurgeryPresentation_of_numComponents_eq_zero rfl,
      .refl _⟩, LinkDiagram.circles 0, ⟨_, hP, SpatialFramedLink.isIsotopic_refl _⟩,
    (LinkDiagram.so3RTValue_circles_zero r a).symm⟩

/-- A manifold homeomorphic to the 3-sphere, whatever its orientation, has the value `η'_r` and
no other. -/
theorem isSO3RTInvariant_iff_of_homeomorph_sphere (hr : 3 ≤ r) (hodd : Odd r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) (e : M.carrier ≃ₜ SphereThree) :
    M.IsSO3RTInvariant r a x ↔ x = LinkDiagram.so3Eta r a := by
  have hS := orientedSphereThree_isSO3RTInvariant hr hodd ha
  have : ConnectedSpace orientedSphereThree.carrier := hS.connectedSpace
  have : ConnectedSpace SphereThree := ‹ConnectedSpace orientedSphereThree.carrier›
  have : ConnectedSpace M.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨f⟩ := nonempty_diffeomorph_of_homeomorph M.orientation orientedSphereThree.orientation e
  have hM := hS.of_areOrientedHomeomorphic (areOrientedHomeomorphic_sphere_of_diffeomorph f).symm
  exact ⟨fun h => h.eq hM, fun h => h ▸ hM⟩

/-- Every manifold has exactly one multiplicative value `⟨·⟩'_r`. -/
theorem existsUnique_isMultiplicativeSO3RTInvariant (M : ClosedOrientedManifold 3) (hr : 3 ≤ r)
    (hodd : Odd r) (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) :
    ∃! x, M.IsMultiplicativeSO3RTInvariant r a x := by
  obtain ⟨n, N, hN, hc⟩ := exists_disjointUnion_connected M
  choose y hy using fun i =>
    haveI := hc i
    (N i).exists_isSO3RTInvariant hr hodd ha
  refine ⟨_, ⟨⟨hr, hodd, ha⟩, n, N, y, hN, hy, rfl⟩, ?_⟩
  rintro x ⟨-, n', N', y', hN', hy', rfl⟩
  exact prod_eq_of_disjointUnion (P := fun N y => N.IsSO3RTInvariant r a y)
    (fun h => h.connectedSpace) (fun _ _ _ _ e h h' => h.eq_of_areOrientedHomeomorphic h' e)
    (hN'.trans hN.symm) hy' hy

end Canon.ClosedOrientedManifold

namespace Canon.SpatialFramedLink

/-- Framed links that present orientation-preservingly homeomorphic manifolds have the same values
`⟨·⟩'_r`. -/
theorem IsSurgeryPresentation.hasSameSO3RTValues {L L' : SpatialFramedLink}
    {M M' : ClosedOrientedManifold 3} (hL : L.IsSurgeryPresentation M.orientation)
    (hL' : L'.IsSurgeryPresentation M'.orientation)
    (e : AreOrientedHomeomorphic M.orientation M'.orientation) : L.HasSameSO3RTValues L' :=
  ((hL.areOrientedHomeomorphic_iff_isKirbyEquivalent hL').1 e).hasSameSO3RTValues

end Canon.SpatialFramedLink

end
