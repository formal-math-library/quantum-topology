import Canon.TangleGeneral.Assembly.Proofs.Induction
import Canon.TangleGeneral.DimensionOne.Proofs.AlignedForcing
import Canon.TangleGeneral.DimensionOne.Proofs.OriginForcing
import Canon.TangleGeneral.DimensionOne.Statements

/-!
# Proof of the tangle hypothesis for tangles of dimension one

The proof of `isWeakEquivalence_evalAt_point_dimension_one`.
-/

open CategoryTheory Opposite Simplicial HigherCat HigherTangle

noncomputable section

namespace TangleGeneral

/-- Evaluation at the origin is a weak equivalence for framed tangles of dimension one.

Route: departs from the source. Not used are the cobordism hypothesis with singularities
(Theorem 4.3.11), correspondences, the action of the orthogonal groups and Morita completeness,
so every target of the statement is covered; nor factorization homology and Conjecture 1.2 of
Ayala and Francis, and tangles are not completed. The steps below adapt the proof by framed
functions of the cobordism hypothesis. Remark 4.4.6 is built into the statement, whose monoidal
functors are pointed maps of deloopings: the delooping is a target complete from direction `k` on
(`isTangleTarget_of_isKMonoidal`) and the cell at the origin gives its objects
(`isWeakEquivalence_evalAt_point_of_evOrigin`).
(1) In place of Theorem 3.4.7, by an h-principle proved here, marked curves with framed height are
local in all marked curves (`FramedFunctions.isLocal_framedCurves_ι`), forgetting the marks is
local (`Generation.Marked.isLocal_forget`), and those with the form of at most one pair are local
among those with framed height (`Generation.isLocal_pairCurves_le_framedCurves`). (2) Curves
without horizontal points are configurations of coloured points, with values in the endomorphisms
of the base (`DimensionOne.isWeakEquivalence_curveValues`, in place of 3.4.11). (3) Minima, maxima
and then births of pairs are attached along cells with turns as parameters, as in 3.4.12 and
3.4.17 (`Generation.isAttached_minimumFamily`, `Generation.isAttached_maximumFamily`,
`DimensionOne.isAttached_birthCell`). (4) The boundary of a birth is read through the halves of a
zigzag (`DimensionOne.exists_reading_of_faceEnds`). At aligned turns the two chiralities of births
are the triangle identities: pairs of fillers exist exactly over universal caps
(`DimensionOne.ForcingData.exists_pairs_iff`) and are then unique
(`DimensionOne.ForcingData.isWeakEquivalence_toUnit_pairFillers`,
`DimensionOne.exists_isWeakEquivalence_pairFillers_fibre_of_basedData`), in place of 3.4.14 and
3.4.19. (5) At aligned turns configurations with universal caps are the endomorphisms of the base
(`DimensionOne.isWeakEquivalence_atTurn_alignedBoundary`), and so, as every component of turns has
such a turn, are the pairs of curves and caps over them
(`DimensionOne.isWeakEquivalence_pairs_configurations_of_turns`). The hypothesis `ha` concerns no
direction, so it is empty. -/
theorem isWeakEquivalence_evalAt_point_dimension_one_proved (k : ℕ) (hk : 1 ≤ k)
    (X : NUpleSimplicialSpace.{0} (k + 1)) (hX : IsKMonoidal k 0 X)
    (hd : AdmitsAdjoints k X)
    (ha : ∀ j : ℕ, k < j → j < k + 1 → AdmitsAdjoints j X) (x : X.Obj) :
    IsWeakEquivalence (pointedMapSpace.evalAt (Tang.empty 0 k 1) X x
      (op fun i : Fin (k + 1) => if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌) (Tang.point 0 k 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine EvOriginEquivalence.evalAt_point (n := 1) (fun C hC y ↦ ?_) hX hd ha x
  obtain ⟨φ, hφ, hcorner⟩ := DimensionOne.exists_reading_with_forcingData hC
  exact DimensionOne.isWeakEquivalence_evOrigin_of_forcingData hC φ hφ hcorner y

end TangleGeneral
