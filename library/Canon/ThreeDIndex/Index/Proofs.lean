/-
The 3D index converges exactly for 1-efficient triangulations: the proof.
-/
import Canon.ThreeDIndex.Index.Statements
import Canon.Lemmas.ThreeDIndex.BasicEdges
import Canon.Lemmas.ThreeDIndex.PeripheralBasis
import Canon.Bridge.Proofs.TuraevViro.TorusBoundary

/-!
# The 3D index converges exactly for 1-efficient triangulations: proof

The order of the summand is piecewise quadratic in the edge weights.  Farkas' lemma makes it
proper at every row modulo the cusp relations unless some weights obstruct an index structure, and
such weights are the coordinates of a normal surface with a quadrilateral and non-negative Euler
characteristic, one of whose components then has the same properties.
-/

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **The 3D index converges exactly for 1-efficient triangulations** (Garoufalidis, Hodgson,
Rubinstein and Segerman, Theorem 1.2).

Route: the proof of GHRS, through index structures. The degree of the summand and its non-zero
coefficient there, their Theorem on the degree of the tetrahedron index, is `indexSummand_order`.
The theorem that the index is well defined exactly if there is an index structure, which the source
takes from Garoufalidis, is `forall_finite_classes_iff`, by
`ThreeDIndex.forall_finite_differences_iff`, with `IsTorusCusped.isWellDefinedAt` and
`IsTorusCusped.isOneEfficient_of_isWellDefinedAt`: index structures give properness at every
peripheral row, and without one the rows at charge zero are not proper. Farkas' lemma, from
Luo–Tillmann, is `ThreeDIndex.mem_cone_or_exists_neg`; it gives index structures in
`ThreeDIndex.exists_angles_pos`. The correspondence of obstructions with normal surfaces, which the
source takes from Kang–Rubinstein and Luo–Tillmann, is `hasObstruction_iff_exists_vector`, with
components by `exists_component_with_quad`, giving `IsTorusCusped.isOneEfficient_iff`. Basic edges
and their kernel are `exists_omittedEdges` and `IsTorusCusped.exists_isBasicEdges`, in place of the
rank theorem of Neumann–Zagier. Departures: the surfaces correspond by counting discs at edges, not
through the dimension of the solution space of the matching equations; the equality of the numbers
of edges and tetrahedra and the Euler characteristic zero of the links are read from the cusp
triangulations (`IsTorusCusped.card_edge_eq_card_tet`, `IsTorusCusped.hasFlatLinks`); meridians and
longitudes exist by `IsTorusCusped.exists_isPeripheralBasis`, from the homology of the dual cell
structure of each cusp; the manifold enters only through its boundary tori, which make every cusp a
torus by `IsOrientedIdeal.isTorusCusped`. -/
theorem isWellDefinedAt_iff_isOneEfficient_proved (T : GluedTetrahedra M) {r : ℕ} (_hr : 0 < r)
    (hM : Nonempty (Manifold3.BoundaryTori M r)) (hT : T.IsOrientedIdeal) :
    Fintype.card T.Edge = Fintype.card T.Tet ∧
      (∀ Q, ∃ B, T.IsBasicEdges Q B) ∧ (∃ μ lam, T.IsPeripheralBasis μ lam) ∧
      ∀ Q B μ lam, T.IsBasicEdges Q B → T.IsPeripheralBasis μ lam →
        ((∀ m e, T.IsWellDefinedAt Q B (T.chargeTurning μ lam m e)) ↔ T.IsOneEfficient) := by
  replace hT := hT.isTorusCusped hM
  refine ⟨hT.card_edge_eq_card_tet, hT.exists_isBasicEdges, hT.exists_isPeripheralBasis,
    fun Q B μ lam hB _ => ⟨fun h => ?_, fun h m e => hT.isWellDefinedAt h hB _⟩⟩
  have h0 : T.chargeTurning μ lam 0 0 = 0 := by
    funext t j
    simp [chargeTurning]
  exact hT.isOneEfficient_of_isWellDefinedAt hB (h0 ▸ h 0 0)

end TuraevViro.GluedTetrahedra
