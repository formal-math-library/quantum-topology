import Canon.HigherCat.FreeWithDuals
import Canon.HigherFusion.Condensation.Proofs.Completion
import Canon.Lemmas.FurtherNotions.Proofs.FreeTangles.CompleteTargets
import Canon.Tangle.Higher.Empty
import Canon.Tangle.Higher.Point
import Canon.TangleGeneral.Free.Proofs.Adjoints.CellAdjoints
import Canon.TangleGeneral.Free.Proofs.Completion.Basic
import Canon.TangleGeneral.Free.Proofs.Segal.SegalSpace

/-!
# The framed tangles are free

## Main results

* `HigherTangle.isFreeKMonoidalWithDualsOn_point`: the framed tangles are the free `k`-tuply monoidal
  higher category with duals on the framed point.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat TangleGeneral FurtherNotions.FreeTangles

noncomputable section

namespace HigherTangle

/-- **The framed tangles are the free `k`-tuply monoidal higher category with duals on the framed
point.**

Route: departs from the sources.  Schommer-Pries gives no proof, and Lurie deduces Theorem 4.4.4
through Remark 4.4.6 from Theorem 4.4.7, and that from the cobordism hypothesis with singularities
(Theorem 4.3.11) in higher categories of correspondences.  Neither the latter theorem nor
correspondences are used, and Remark 4.4.6 is built into the statement, whose monoidal functors
are pointed maps of deloopings.

That the tangles form a category with duals, tacit in the sources, is proved directly.  The
continuous families of framed tangles are equivalent to them at every level
(`TangleGeneral.Continuous.isWeakEquivalence_tangToDiagram`); their levels are Kan complexes, they
have the Segal conditions by gluing members along a cut
(`TangleGeneral.Segal.isNFoldSegal_diagram`) and are connected below `k`
(`TangleGeneral.Continuous.isJConnected_diagram`).  Every cell is joined to a normal one, which is
the image of two steep steps of planar grids, one with a left and one with a right adjoint, so it
has both adjoints in every injectively fibrant space under the tangles
(`TangleGeneral.Free.hasAdjointsAt_map_labelDiagram`).
Hence the completion in the last `n` directions is monoidal with adjoints
(`TangleGeneral.Free.exists_isDwyerKanEquivalence_isKMonoidal_hasAdjoints`), and its completion in
all directions is one of the tangles too.

That they are free is the pointed tangle hypothesis in every codimension and dimension
(`TangleGeneral.Higher.evOriginEquivalence`), for targets in the universe of the tangles, and in
every universe by small subdiagrams onto which the countable ones retract
(`FurtherNotions.FreeTangles.isWeakEquivalence_map_point`). -/
theorem isFreeKMonoidalWithDualsOn_point (n k : ℕ) :
    IsFreeKMonoidalWithDualsOn.{u} (Tang.empty 0 k n) (Tang.point 0 k n) := by
  obtain ⟨T, c, hc, hT, hA⟩ := Free.exists_isDwyerKanEquivalence_isKMonoidal_hasAdjoints
    (Segal.isNFoldSegal_diagram k n) (Segal.kanComplex_diagram _)
    (Continuous.isJConnected_diagram k n)
    (fun R Φ hR j hj hjn x ↦ Free.hasAdjointsAt_map_labelDiagram hj hjn hR Φ x)
  obtain ⟨Y, d, hd, -⟩ := HigherFusion.Condensation.exists_isCompletion_of_kan hT.1.1
    fun K ↦ hT.1.2.1 K.unop
  have hcd : IsCompletion (c ≫ d) :=
    ⟨Segal.isNFoldSegal_diagram k n, hd.2.1, hc.comp_of_isNFoldSegal hd.2.2 hd.2.1.1⟩
  exact ⟨HigherBord.IntN.isWeakEquivalence_toUnit (k + n),
    ⟨_, T, Y, Continuous.tangToDiagram k n, c ≫ d, d, Continuous.isWeakEquivalence_tangToDiagram,
      hcd, hd, hT, hA⟩,
    pointBoundary k n, boundaryι_desc_point k n, isWeakEquivalence_map_point n k⟩

end HigherTangle
