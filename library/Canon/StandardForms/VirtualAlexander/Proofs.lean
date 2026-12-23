/-
The standard form of the invariance of the generalised Alexander polynomial: proof.
-/
import Canon.StandardForms.VirtualAlexander.Statements
import Canon.Lemmas.StandardForms.VirtualAlexander.Invariance
import Canon.Lemmas.StandardForms.VirtualAlexander.Numbering

/-!
# The generalised Alexander polynomial of virtual links: proof

Invariance without a sign, independence of the numbering and the comparison with the crossing
relations.
-/

namespace StandardForms.VirtualAlexander

open Virtual Virtual.OrientedDiagram

/-- **Invariance of the generalised Alexander polynomial of virtual links**: up to powers of `st`
without a sign, independence of the numbering of the crossings, and the comparison with the
determinant of the crossing relations.

Route: the page states the invariance without proof.  Here it is that of the determinant of the
classical Gauss code (`Virtual.Alexander.codeAlexander_of_equivalent`, move by move); the sign
between the two determinants is `-1` to the number of components
(`StandardForms.VirtualAlexander.generalizedAlexanderPolynomial_eq_neg_one_pow_mul`), which the
moves keep (`StandardForms.VirtualAlexander.componentCount_of_equivalent`).  A numbering renames
rows and columns alike
(`StandardForms.VirtualAlexander.det_crossingBlocks_sub_successorMatrix`), and the relations are
row combinations crossing by crossing
(`StandardForms.VirtualAlexander.generalizedAlexanderPolynomial_eq_relationDeterminant`). -/
theorem generalizedAlexanderPolynomial_standard_proved :
    (∀ X Y : OrientedDiagram, X.Equivalent Y → ∃ k : ℤ,
      Y.generalizedAlexanderPolynomial sUnit tUnit =
        (((sUnit * tUnit) ^ k : AlexanderRingˣ) : AlexanderRing) *
          X.generalizedAlexanderPolynomial sUnit tUnit) ∧
    (∀ (X : OrientedDiagram) (n : ℕ) (ν : Numbering X n),
      X.numCrossingFreeComponents = 0 →
        (crossingBlocks X ν sUnit tUnit - successorMatrix X ν).det =
          X.generalizedAlexanderPolynomial sUnit tUnit) ∧
    ∀ (X : OrientedDiagram) (n : ℕ) (ν : Numbering X n),
      X.generalizedAlexanderPolynomial sUnit tUnit =
        (-1) ^ numPositive X *
          (((sUnit * tUnit) ^ numNegative X : AlexanderRingˣ) : AlexanderRing) *
            relationDeterminant X ν
              !![(↑tUnit⁻¹ : AlexanderRing), 1 - ↑sUnit⁻¹ * ↑tUnit⁻¹; 0, ↑sUnit⁻¹] := by
  refine ⟨fun X Y h => exists_zpow_mul_of_equivalent sUnit tUnit h, fun X n ν hm => ?_,
    fun X n ν => generalizedAlexanderPolynomial_eq_relationDeterminant X ν sUnit tUnit⟩
  rw [det_crossingBlocks_sub_successorMatrix, generalizedAlexanderPolynomial, if_pos hm]

end StandardForms.VirtualAlexander
