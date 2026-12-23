import Canon.Tangle.Higher.Monoidal.Proofs.Deloopings
import Canon.Tangle.Higher.Monoidal.Statements

/-!
# Proof of the tangle hypothesis for `E_k`-monoidal higher categories

The proof of `isWeakEquivalence_evalAt_point`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherTangle

/-- **Evaluation at the framed point is a weak equivalence on monoidal functors out of the framed
tangles of every dimension.**

Route: departs from both sources, which deduce the monoidal form from the pointed one. Remark 4.4.6,
the full faithfulness of delooping and Proposition 3.22 of Ayala and Francis are not used, since
monoidal functors are pointed maps of deloopings by definition: an iterated monoid has a levelwise
equivalence to a delooping with one object
(`FurtherNotions.Deloopings.isIteratedMonoid_iff_isKMonoidal`), along which the pointed maps are carried
because for `k ≥ 1` they are all coherent maps
(`FurtherNotions.Deloopings.isWeakEquivalence_forget_of_isIteratedMonoid`). That delooping is a Segal
space complete and with adjoints from direction `k` on
(`TangleGeneral.Freeness.exists_isTangleTarget_iso_ulift`), and its cell map identifies the
endomorphisms of the base with the objects
(`TangleGeneral.isWeakEquivalence_evalAt_point_of_isTangleTarget`, by
`TangleGeneral.CubeBoundary.isWeakEquivalence_toCell`). The pointed form, Lurie's Theorem 4.4.7 and
Corollary 3.16 of Ayala and Francis, is `TangleGeneral.Higher.evOriginEquivalence`, proved without
the cobordism hypothesis (Theorem 2.4.6), the one with singularities (Theorem 4.3.11), higher
categories of correspondences, Morita completeness, Conjecture 1.2 (Conjecture 2.35), factorization
homology (Theorem 2.32), Lemma 3.3 or univalent completion of the tangles. Its proof is the
induction of Lurie's Section 3.4 for embedded manifolds, from dimension zero
(`TangleGeneral.evOriginEquivalence_dimensionZero`) and dimension one
(`TangleGeneral.Higher.evOriginEquivalence_dimensionOne`) by the step
`TangleGeneral.Higher.nonempty_stepInputs_rowMarks`, with Theorem 3.4.7 replaced by an h-principle
(`TangleGeneral.FramedFunctions.isLocal_completionMarks_forget`), Example 3.4.11 by slices
(`TangleGeneral.Slices.isWeakEquivalence_toRegular_app`) and labels glued along open sets
(`TangleGeneral.Labels.isExcisive_labelTheories`,
`TangleGeneral.isWeakEquivalence_reading_originPlanes`), Claim 3.4.12 and Corollary 3.4.13 by
`TangleGeneral.Higher.isAttached_capTop`, Claim 3.4.17 by pairs on the meets of slope classes
(`TangleGeneral.Higher.exists_classes_hasPairs_stepOldCells`,
`TangleGeneral.Higher.hasAlignedPairs_rowMark`,
`TangleGeneral.Higher.hasAlignedPairs_signedOldCells_top`), Lemma 3.4.14 and Proposition 3.4.19 by
`TangleGeneral.Values.extendsOver_cubePair` and `TangleGeneral.Values.mem_pointClasses_of_births`,
Lemma 3.4.15 by `TangleGeneral.Higher.isWeakEquivalence_precomp_of_alignedPairs`, Proposition 3.4.20
by `TangleGeneral.Higher.exists_forcedFamily_later` with
`TangleGeneral.Values.classesOver_cubeUnitClasses_eq_univ_of_solid`, Lemma 3.4.21 by
`TangleGeneral.Values.isUnitSquare_of_rows`, and the action of orthogonal groups by
`TangleGeneral.Values.sphereCaps` and `TangleGeneral.isWeakEquivalence_base_of_regularValues`. All
this is for targets in the universe of the tangles; a target in another universe is exhausted by
small diagrams onto which the countable ones retract, and these are targets again
(`TangleGeneral.isWeakEquivalence_evalAt_point_ulift_of_le`). The bound `1 ≤ k` is used only to pass
to a delooping with one object. -/
theorem isWeakEquivalence_evalAt_point_proved (n k : ℕ) (hk : 1 ≤ k)
    (X : EnMonoidalCategory.{u} k n) (hd : AdmitsAdjoints k X.carrier)
    (ha : ∀ j : ℕ, k < j → j < k + n → AdmitsAdjoints j X.carrier) (x : X.carrier.Obj) :
    IsWeakEquivalence (pointedMapSpace.evalAt
      (Functor.whiskerRight (Tang.empty 0 k n) SSet.uliftFunctor.{u, 0}) X.carrier x
      (op fun i : Fin (k + n) => if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌)
      (ULift.up (Tang.point 0 k n))) :=
  FurtherNotions.Deloopings.isWeakEquivalence_pointedEvalAt_of_enMonoidalCategory n k hk X hd ha x

end HigherTangle
