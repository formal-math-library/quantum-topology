import Canon.Lemmas.FurtherTheorems.NormalTangle.Comparison
import Canon.Lemmas.FurtherTheorems.NormalTangle.FreeDiagrams
import Canon.Lemmas.FurtherTheorems.NormalTangle.PlaneModel
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Model
import Canon.FurtherTheorems.NormalTangle.Proofs.Points
import Canon.Tangle.Higher.Evaluation.Proofs.Free
import Canon.Tangle.Higher.Evaluation.Statements
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Model

/-!
# Proof of the Baez–Dolan tangle hypothesis

The proof of `exists_isKMonoidal_and_isWeakEquivalence_evalAt_point`.
-/

universe u v w

open HigherCat FurtherTheorems

namespace HigherTangle

/-- **The Baez–Dolan tangle hypothesis.**

Route: departs from the sources.  Baez and Dolan state the hypothesis without a proof, and
Schommer-Pries repeats it.  For the tangles of his Definition 4.4.1 Lurie deduces Theorem 4.4.4
through Remark 4.4.6 from Theorem 4.4.7, and that from the cobordism hypothesis (Theorem 2.4.6) and
its form with singularities (Theorem 4.3.11), for functors to higher categories of correspondences.
Neither these theorems nor correspondences are used, and Remark 4.4.6 is built into the statement,
whose monoidal functors are pointed maps of deloopings.  Theorem 4.4.7 is
`TangleGeneral.Higher.evOriginEquivalence`, by an induction on the dimension of the tangles like the
one of Lurie's Section 3.4 for bordisms, and `FurtherNotions.FreeTangles.isWeakEquivalence_map_point`
extends it to targets in every universe.  That the tangles form a `k`-tuply monoidal higher category
with duals is tacit in the sources.  Here they are shown to be Segal spaces
(`TangleGeneral.Segal.isNFoldSegal_diagram`), connected below dimension `k`
(`TangleGeneral.Continuous.isJConnected_diagram`) and with adjoints for all cells
(`TangleGeneral.Free.hasAdjointsAt_map_labelDiagram`), and are completed by
`TangleGeneral.Free.exists_isDwyerKanEquivalence_isKMonoidal_hasAdjoints`.  All this is put together
in `HigherTangle.isFreeKMonoidalWithDualsOn_point`.

For tangles framed by trivialisations of the normal bundle Baez and Dolan describe the isotopy
classes of points, which are words of signs in codimension one and pairs of numbers in higher
codimension (`FurtherTheorems.FramedPoints.exists_isFreeStarMonoidOn`), and cite others for curves.
The result of Freyd and Yetter on curves in the plane is `FurtherTheorems.planeModel` with
`FurtherTheorems.isFreeOn_plane`: isotopy classes are the words of cups and caps up to zigzags.  That
of Turaev and Yetter on curves in space is `FurtherTheorems.FramedCurves.spaceModel` with
`FurtherTheorems.isFreeOn_space`: they are the words of cups, caps and crossings up to the moves of
framed diagrams, by Reidemeister's theorem for framed tangles
(`TangleB.FT.classFunctor_map_bijective`).  In higher dimensions crossings can be undone
(`FieldTheoryResults.FramedCurves.highModel` with `FurtherTheorems.isFreeOn_high`).  There the sources appeal to
general position; here the classes are told apart by their numbers of colourings, which count lifts
of the framings to the spin group (`FieldTheoryResults.FramedCurves.isIsotopic_of_numColourings_eq`). -/
theorem exists_isKMonoidal_and_isWeakEquivalence_evalAt_point_proved :
    (∀ n k : ℕ, IsFreeKMonoidalWithDualsOn.{u} (Tang.empty 0 k n) (Tang.point 0 k n)) ∧
      ∀ k : ℕ,
        (∃ S : FramedPoints k, S.carrier.ncard = 1 ∧
          IsFreeStarMonoidOn.{v, 0} k (M := FramedPoints.IsotopyClass k) (Quotient.mk _ S)) ∧
        (∃ C : CategoryWithDuals.{0, 0} k, Nonempty (TangleModel C)) ∧
        ∀ (C : CategoryWithDuals.{0, 0} k) (T : TangleModel C),
          C.IsFreeOn.{0, 0, v, w} (T.signs.symm [true]) := by
  refine ⟨isFreeKMonoidalWithDualsOn_point, fun k =>
    ⟨FramedPoints.exists_isFreeStarMonoidOn k, ?_⟩⟩
  match k with
  | 0 => exact ⟨⟨_, ⟨planeModel⟩⟩, fun _ T => planeModel.isFreeOn T isFreeOn_plane⟩
  | 1 => exact ⟨⟨_, ⟨FramedCurves.spaceModel⟩⟩, fun _ T =>
      FramedCurves.spaceModel.isFreeOn T isFreeOn_space⟩
  | k + 2 => exact ⟨⟨_, ⟨FieldTheoryResults.FramedCurves.highModel k⟩⟩, fun _ T =>
      (FieldTheoryResults.FramedCurves.highModel k).isFreeOn T (isFreeOn_high (by omega))⟩

end HigherTangle
