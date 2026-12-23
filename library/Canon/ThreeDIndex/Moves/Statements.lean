/-
Invariance of the 3D index under 2–3 and 0–2 moves.
-/
import Canon.Manifold3.BoundaryTori
import Canon.ThreeDIndex.Index
import Canon.ThreeDIndex.Moves
import Canon.ThreeDIndex.NormalSurface

/-!
# Invariance of the 3D index under moves between 1-efficient triangulations
-/

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Let `T` and `T'` be 1-efficient ideal triangulations of the interior of a compact connected
oriented 3-manifold with boundary a non-empty union of tori, related by a 2–3 move.  The summand,
read with any choice of quadrilateral types, is invariant under the cusp lattice; every normal multicurve `γ` of `T` induces exactly one `γ'`
of `T'`; both indices converge and are equal.  In particular this holds for a multicurve with no
arc in the involved tetrahedra, read in both triangulations.

Catalogue: qt-thm-w-invariance-of-the-dgg-3d-index-under-23-moves-be
First proved or stated (we believe): Garoufalidis, Hodgson, Rubinstein, Segerman (2013), 1-efficient triangulations and the index of a cusped hyperbolic 3-manifold [index structures; detailed proof]; Garoufalidis (2012), The 3D index of an ideal triangulation and angle structures [earlier proof for strict angle structures].
See more: ghrs-1-efficient-triangulations p.49
Convention: both triangulations are oriented by the numberings of their tetrahedra, which agree through the move; another orientation of some boundary torus is the same as reversing the components of `γ` on it. -/
theorem isIndexSum_twoThreeMove (T T' : GluedTetrahedra M) {r : ℕ} (hr : 0 < r)
    (hM : Nonempty (Manifold3.BoundaryTori M r)) (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal)
    (h : T.IsOneEfficient) (h' : T'.IsOneEfficient) (m : TwoThreeMove T T')
    (γ : T.NormalMulticurve) :
    (∀ Q k, ∀ s ∈ T.cuspLattice,
      T.quadSummand Q γ.turningNumber (k + s) = T.quadSummand Q γ.turningNumber k) ∧
    (∃! γ' : T'.NormalMulticurve, m.IsInduced γ γ') ∧
    (∀ γ' : T'.NormalMulticurve, m.IsInduced γ γ' →
      (∀ Q k, ∀ s ∈ T'.cuspLattice,
        T'.quadSummand Q γ'.turningNumber (k + s) = T'.quadSummand Q γ'.turningNumber k) ∧
      ∃ I, T.IsIndexSum γ.turningNumber I ∧ T'.IsIndexSum γ'.turningNumber I) ∧
    (m.Avoids γ → ∀ γ' : T'.NormalMulticurve,
      (∀ t a c, γ'.arcs (m.keep t).1 a c = γ.arcs t.1 a c) →
      (∀ k a c, γ'.arcs (m.newTet k) a c = []) →
      ∃ I, T.IsIndexSum γ.turningNumber I ∧ T'.IsIndexSum γ'.turningNumber I) := sorry

/-- Let `T` and `T'` be 1-efficient ideal triangulations of the interior of a compact connected
oriented 3-manifold with boundary a non-empty union of tori, `T'` obtained from `T` by a 0–2 move.
The move identifies the peripheral homology of the two, and at corresponding classes the two
indices are defined and equal.

Catalogue: qt-thm-w-invariance-of-the-3d-index-under-02-moves
First proved or stated (we believe): Garoufalidis, Hodgson, Rubinstein, Segerman (2013), 1-efficient triangulations and the index of a cusped hyperbolic 3-manifold.
See more: ghrs-1-efficient-triangulations p.29
Convention: both triangulations are oriented by the numberings of their tetrahedra, which agree through the move; `hT`, `hT'` say that all vertices are ideal and fix these orientations. -/
theorem isPeripheralIndex_zeroTwoMove (T T' : GluedTetrahedra M) {r : ℕ} (hr : 0 < r)
    (hM : Nonempty (Manifold3.BoundaryTori M r)) (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal)
    (h : T.IsOneEfficient) (h' : T'.IsOneEfficient) (m : ZeroTwoMove T T') :
    (∀ x, ∃! x', m.Identifies x x') ∧ (∀ x', ∃! x, m.Identifies x x') ∧
      ∀ x x', m.Identifies x x' →
        ∃ I, T.IsPeripheralIndex x I ∧ T'.IsPeripheralIndex x' I := sorry

end TuraevViro.GluedTetrahedra
