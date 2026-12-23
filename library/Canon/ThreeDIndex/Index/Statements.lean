/-
Convergence of the 3D index and 1-efficiency.
-/
import Canon.Manifold3.BoundaryTori
import Canon.ThreeDIndex.Index
import Canon.ThreeDIndex.NormalSurface

/-!
# The 3D index converges exactly for 1-efficient triangulations
-/

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Let `T` be an ideal triangulation of the interior of a compact connected oriented 3-manifold
whose boundary is `r ≥ 1` tori.  It has as many edges as tetrahedra; basic edges exist for every
quad choice and meridians and longitudes exist; and for all such choices the index is well defined
at every peripheral charge `(m, e)` exactly when `T` is 1-efficient.

Catalogue: qt-thm-w-the-3d-index-of-an-ideal-triangulation-converges
First proved or stated (we believe): Garoufalidis, Hodgson, Rubinstein, Segerman (2013), 1-efficient triangulations and the index of a cusped hyperbolic 3-manifold [first proof]; Garoufalidis (2012), The 3D index of an ideal triangulation and angle structures [earlier convergence criterion].
See more: ghrs-1-efficient-triangulations p.4
Convention: the manifold is oriented by the numberings of the tetrahedra; `hT` says that all vertices are ideal and fixes that orientation. -/
theorem isWellDefinedAt_iff_isOneEfficient (T : GluedTetrahedra M) {r : ℕ} (hr : 0 < r)
    (hM : Nonempty (Manifold3.BoundaryTori M r)) (hT : T.IsOrientedIdeal) :
    Fintype.card T.Edge = Fintype.card T.Tet ∧
      (∀ Q, ∃ B, T.IsBasicEdges Q B) ∧ (∃ μ lam, T.IsPeripheralBasis μ lam) ∧
      ∀ Q B μ lam, T.IsBasicEdges Q B → T.IsPeripheralBasis μ lam →
        ((∀ m e, T.IsWellDefinedAt Q B (T.chargeTurning μ lam m e)) ↔ T.IsOneEfficient) := sorry

end TuraevViro.GluedTetrahedra
