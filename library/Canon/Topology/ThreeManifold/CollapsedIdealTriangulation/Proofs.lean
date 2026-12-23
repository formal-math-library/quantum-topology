/-
Proof of the Matveev–Piergallini theorem for ideal triangulations.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GluingChainReduced
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.IdealRealisation
import Canon.Lemmas.Topology.TetrahedralGluing.EndpointConditions
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.Lemmas.Topology.TetrahedralGluing.IdealMoves
import Canon.Lemmas.Topology.TetrahedralGluing.MoveEquivalence
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation.Statements

/-!
# The Matveev–Piergallini theorem for ideal triangulations: proof

Off their vertices the glued spaces of two ideal triangulations of one manifold are the interior
of the manifold.  So the second subdivisions are piecewise-linearly homeomorphic, original
vertices going to original vertices, and the gluings are joined by moves keeping every vertex,
which 2–3 and 3–2 moves replace.

* `Matveev.exists_idealMoves_proved`: the theorem.
-/

open scoped Manifold

namespace Matveev

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

open TetrahedralGluing in
set_option linter.unusedSectionVars false in
/-- The Matveev–Piergallini theorem for ideal triangulations.

Route: the proof of Rubinstein, Segerman and Tillmann, without material vertices.  Moise's theorem
is `Manifold3.hauptvermutung_proved` off the vertices and `Canon.Ends.exists_bijOn_of_homeomorph`
over the ends.  Alexander's theorem on stellar moves is `Canon.exists_stellarEquivalent_pendant`,
with `TetrahedralGluing.markedEquivalent_secondSubdivision`, and Pachner's theorem with fixed
vertices for pseudo-manifolds is `TetrahedralGluing.markedEquivalent_of_plHomeomorph`.  Matveev's
V-move is `TetrahedralGluing.Patch.moveEquivalent_thick`; a 1–4 move followed by an arch is
`TetrahedralGluing.moveEquivalent_arching_oneFour`; arches pass through 2–3 moves by
`TetrahedralGluing.moveEquivalent_arching_carry` and stand anywhere by
`TetrahedralGluing.archEquivalent_of_isMaterial`; the 1–4 and 4–1 moves are removed by
`TetrahedralGluing.moveEquivalent_of_rootedEquivalent`.  Invariance under the moves is
`CollapsedIdealTriangulation.exists_of_twoThreeMove`.  Departures: pendant edges keep the original
vertices, in place of the refinement and isotopy of Banagl and Friedman; tables of moves along a
path of tetrahedra replace Matveev's lemmas on a membrane that sweeps across a ball; the induction
on the number of material vertices is empty. -/
theorem exists_idealMoves_proved (_hb : ((𝓡∂ 3).boundary M).Nonempty) :
    (∀ (A : CollapsedIdealTriangulation M) (m : ℕ) (L : TetrahedralGluing (Fin m)),
      A.gluing.IsTwoThreeMove L ∨ L.IsTwoThreeMove A.gluing →
        ∃ B : CollapsedIdealTriangulation M, B.gluing.IsIso L) ∧
    ∀ T T' : CollapsedIdealTriangulation M, 2 ≤ T.n → 2 ≤ T'.n →
      ∃ S : CollapsedIdealTriangulation M,
        Relation.ReflTransGen
          (fun A B : CollapsedIdealTriangulation M =>
            A.gluing.IsTwoThreeMove B.gluing ∨ B.gluing.IsTwoThreeMove A.gluing) T S ∧
        S.gluing.IsIso T'.gluing := by
  refine ⟨fun A m L h => (A.exists_of_twoThreeMove h).imp fun _ hB => hB.2,
    fun T T' hn hn' => T.exists_reflTransGen_of_moveEquivalent ?_⟩
  have := Fin.nontrivial_iff_two_le.2 hn
  have := Fin.nontrivial_iff_two_le.2 hn'
  have := T.gluing.t2Space_space
  obtain ⟨e⟩ := T.nonempty_homeomorph_offVertices T'
  obtain ⟨c⟩ := T.nonempty_chartedSpace
  exact moveEquivalent_of_homeomorph T.hasNoReversedEdge T'.hasNoReversedEdge T.isJoined e

end Matveev
