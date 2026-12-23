/-
Invariance of the 3D index under a 0–2 move: the proof.
-/
import Canon.ThreeDIndex.Moves.Statements
import Canon.Lemmas.ThreeDIndex.Homology.Turning
import Canon.Lemmas.ThreeDIndex.EssentialRep
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Identifies
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Invariance
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Straight
import Canon.Bridge.Proofs.TuraevViro.TorusBoundary

/-!
# Invariance of the 3D index under a 0–2 move: proof

A multicurve that goes straight through the pillow represents the identified class, and its
turning numbers and the edge rows are those under which the quadratic identity turns the sum over
the weight of the new edge into the old summand where the two halves of the split edge agree.
-/

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **Invariance of the 3D index under 0–2 moves between 1-efficient triangulations**
(Garoufalidis, Hodgson, Rubinstein and Segerman, Theorem on 0–2 invariance).

Route: the proof of GHRS. Their alternative form of the index, with the symmetric summands, is the
definition of `IsIndexSum`. The multicurve drawn straight across the pillow is
`ZeroTwoMove.exists_straight`; with it the three turning numbers of the new tetrahedra are `0` at
the new edge and exchanged at the other two. The sum over the weight of the new edge is their
quadratic identity, `ThreeDIndex.Moves.IsZeroTwoData.exists_fibre` from
`ThreeDIndex.exists_family_symmetricIndex_quadratic` and the symmetry of the summands in their three
arguments (`ThreeDIndex.symmetricIndex_comm_left`, `ThreeDIndex.symmetricIndex_rev`), which leaves
the weights with equal halves of the split edge, and `ThreeDIndex.Moves.IsZeroTwoData.hsum_eq`
regroups the state sum; the edge rows are those of `ZeroTwoMove.isZeroTwoData`. Summability comes
from 1-efficiency by `IsTorusCusped.isOneEfficient_iff` and `IsTorusCusped.exists_isIndexSum`.
Departures: in place of their two cases of excluded edges (from their theorem on picking edges), the
index is summed over classes of weights modulo the cusp lattices, which correspond by
`ZeroTwoMove.exists_extendWeight_mem` and `ZeroTwoMove.mem_cuspLattice_of_restrict`; the
identification of peripheral homology, which they take from the homeomorphism, is proved on the
cycles (`ZeroTwoMove.existsUnique_identifies`), and independence of the representative is
`IsTorusCusped.isIndexSum_of_homologyClass_eq`; the manifold enters only through its boundary tori,
which make every cusp a torus by `IsOrientedIdeal.isTorusCusped`. -/
theorem isPeripheralIndex_zeroTwoMove_proved (T T' : GluedTetrahedra M) {r : ℕ} (_hr : 0 < r)
    (hM : Nonempty (Manifold3.BoundaryTori M r)) (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal)
    (h : T.IsOneEfficient) (h' : T'.IsOneEfficient) (m : ZeroTwoMove T T') :
    (∀ x, ∃! x', m.Identifies x x') ∧ (∀ x', ∃! x, m.Identifies x x') ∧
      ∀ x x', m.Identifies x x' →
        ∃ I, T.IsPeripheralIndex x I ∧ T'.IsPeripheralIndex x' I := by
  replace hT := hT.isTorusCusped hM
  replace hT' := hT'.isTorusCusped hM
  obtain ⟨hone, hinv⟩ := m.existsUnique_identifies hT.1 hT'.1
  refine ⟨hone, hinv, fun x x' hx => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := exists_essential_homologyClass hT.1 x
  obtain ⟨γ', hγ', hid, hkeep, hfirst, hexch⟩ := m.exists_straight hT.1 hT'.1 γ hγ
  obtain rfl : x' = γ'.homologyClass := (hone _).unique hx hid
  obtain ⟨I, hI, hI'⟩ := m.exists_isIndexSum hT hT' h h' hkeep hfirst hexch
  exact ⟨I, ⟨⟨γ, hγ, rfl⟩, fun δ hδ e => hT.isIndexSum_of_homologyClass_eq hγ hδ e.symm hI⟩,
    ⟨γ', hγ', rfl⟩, fun δ hδ e => hT'.isIndexSum_of_homologyClass_eq hγ' hδ e.symm hI'⟩

end TuraevViro.GluedTetrahedra
