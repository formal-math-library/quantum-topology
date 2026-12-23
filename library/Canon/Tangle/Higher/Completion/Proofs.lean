import Canon.Tangle.Higher.Completion.Statements
import Canon.TangleGeneral.Assembly.Proofs.AllDimensions

/-!
# Proof of the tangle hypothesis for pointed higher categories with adjoints

The proof of `isWeakEquivalence_evOrigin`.
-/

open CategoryTheory Simplicial Opposite HigherCat TangleGeneral

noncomputable section

namespace HigherTangle

/-- **Evaluation at the origin is a weak equivalence for framed tangles of every dimension and
codimension.**

Route: departs from both sources.  Theorem 4.4.4, for `E_k`-monoidal categories, and Remark 4.4.6,
from which Lurie has the statement, are not used, nor are the ingredients of his proof: neither the
cobordism hypothesis (Theorem 2.4.6) in higher categories of correspondences, nor the one with
singularities (Theorem 4.3.11), nor Morita completeness; so every target is covered, and the
inverse discussed in Remark 4.4.8 is not built, as evaluation is shown an equivalence directly
(`TangleGeneral.Higher.evOriginEquivalence`).  Of Ayala and Francis nothing is used either:
Theorem 3.14 is replaced by that theorem, so Conjecture 1.2 (Conjecture 2.35), factorization
homology (Theorem 2.32), Lemma 3.3 and the Yoneda step do not occur, and the univalent completion
of the tangles (Definition 3.15) with its universal property is not needed, as the target is
complete.

Instead the induction of Lurie's Section 3.4 is carried out for embedded manifolds, with planes
and paths in Grassmannians as labels, for Segal spaces complete and with adjoints from direction
`k` on (`TangleGeneral.isTangleTarget_of_isCompleteNFoldSegal`).  Codimension zero is apart
(`TangleGeneral.evOriginEquivalence_codimensionZero`); otherwise the induction starts from
dimension zero (`TangleGeneral.evOriginEquivalence_dimensionZero`) and dimension one
(`TangleGeneral.Higher.evOriginEquivalence_dimensionOne`), with the step
`TangleGeneral.Higher.nonempty_stepInputs_rowMarks`.  In the step Theorem 3.4.7, proved there from
Igusa's connectivity and obstruction theory, is replaced by an h-principle proved here
(`TangleGeneral.FramedFunctions.exists_deformation_isAdaptedData_tracked`,
`TangleGeneral.FramedFunctions.isLocal_completionMarks_forget`); Example 3.4.11 is
`TangleGeneral.Slices.isWeakEquivalence_toRegular_app`, and the hypothesis with structures one
dimension down is replaced by gluing over open sets of labels and reading at the origin
(`TangleGeneral.Labels.isExcisive_labelTheories`,
`TangleGeneral.isWeakEquivalence_reading_originPlanes`); Claim 3.4.12 and Corollary 3.4.13 are
`TangleGeneral.Higher.isAttached_capTop`; in place of Claim 3.4.17 slope classes of matrices cover
the steps and cancelling pairs are attached on their meets
(`TangleGeneral.Higher.exists_classes_hasPairs_stepOldCells`,
`TangleGeneral.Higher.hasAlignedPairs_rowMark`,
`TangleGeneral.Higher.hasAlignedPairs_signedOldCells_top`); Proposition 3.4.19 is
`TangleGeneral.Values.extendsOver_cubePair`, giving Lemma 3.4.14 with the universality of caps
forced by a birth and a mirrored birth (`TangleGeneral.Values.mem_pointClasses_of_births`);
Lemma 3.4.15, Proposition 3.4.20 and Lemma 3.4.21 are
`TangleGeneral.Higher.isWeakEquivalence_precomp_of_alignedPairs`,
`TangleGeneral.Higher.exists_forcedFamily_later` and
`TangleGeneral.Values.classesOver_cubeUnitClasses_eq_univ_of_solid`; and in place of the deduction
of Theorem 2.4.6 from Theorem 3.1.8 by actions of orthogonal groups, the spheres around caps carry
the invariant `TangleGeneral.Values.sphereCaps` and pairs with universal caps are read at the
origin (`TangleGeneral.isWeakEquivalence_base_of_regularValues`). -/
theorem isWeakEquivalence_evOrigin_proved (n k : ℕ) (C : NUpleSimplicialSpace.{0} (k + n))
    (hC : IsCompleteNFoldSegal C) (hA : HasAdjoints C) (x : C.Obj) :
    IsWeakEquivalence (evOrigin k n C x) :=
  (Higher.evOriginEquivalence k n).evOrigin hC hA x

end HigherTangle
