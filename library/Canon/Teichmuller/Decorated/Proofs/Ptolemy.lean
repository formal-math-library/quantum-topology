/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PtolemyRelation
import Canon.Teichmuller.Decorated.Statements

/-!
# Proof of the Ptolemy relation

The flip is the straight diagonal exchange; the relation is Ptolemy's equality for the horocycle
vectors at the four corners of a lift of the quadrilateral.
-/

namespace Teichmuller.DecoratedSpace

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {F E : Type*}

/-- The Ptolemy relation.

Route: the source quotes the relation from Penner, who computes with one vector for each
horocycle at the corners of a lift of the quadrilateral to the universal cover.  Here the vectors
are in the plane up to sign (`Teichmuller.exists_isVectorModel_of_point`) and not in the light
cone, the signed length is twice the logarithm of the absolute determinant
(`Teichmuller.IsVectorModel.signedLength_edgeSet`, with
`Teichmuller.DecoratedSpace.HasSignedLength.unique`), and the relation is the Plücker relation of
four vectors in cyclic order (`Teichmuller.abs_vecDet_mul_abs_vecDet`); the new arc lifts to the
other diagonal by `FareySet.IdealTriangulation.IsGeometricLift.exists_isFlip`. -/
theorem lambdaLength_ptolemy_proved [DecidableEq F] (hS : Surface.IsPuncturedSurface ι g n)
    (_hn : 1 ≤ n) (_hgn : 2 < 2 * g + n) (T : Surface.IdealTriangulation S F E) {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂) (he : T.side f₁ k₁ = T.side f₂ k₂) :
    (∃ T' : Surface.IdealTriangulation S F E, T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) ∧
      ∀ T' : Surface.IdealTriangulation S F E, T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ →
        ∀ x : DecoratedSpace ι,
          let lam : Set S → ℝ := lambdaLength x
          lam (T.edgeSet (T.side f₁ k₁)) * lam (T'.edgeSet (T.side f₁ k₁)) =
              lam (T.edgeSet (T.side f₁ (k₁ + 1))) * lam (T.edgeSet (T.side f₂ (k₂ + 1))) +
                lam (T.edgeSet (T.side f₁ (k₁ + 2))) * lam (T.edgeSet (T.side f₂ (k₂ + 2))) ∧
            ∀ e, e ≠ T.side f₁ k₁ → lam (T'.edgeSet e) = lam (T.edgeSet e) :=
  ⟨⟨T.diagonalExchange hne he, T.isDiagonalExchange_diagonalExchange hne he⟩,
    fun T' h x => ptolemy_of_isDiagonalExchange hS T T' hne h x⟩

end Teichmuller.DecoratedSpace
