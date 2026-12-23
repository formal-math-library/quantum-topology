import Canon.Other.Proofs.Lemmas.TQFT.Extended.UnorientedEquivalence
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Equivalence
import Canon.Other.Proofs.TQFT.Extended.Presentation.Oriented
import Canon.Other.Proofs.TQFT.Extended.Presentation.Unoriented
import Canon.Other.Proofs.TQFT.Extended.SymmetricMonoidal

/-!
# Proof: the presentation of the unoriented 2-dimensional bordism bicategory
-/

noncomputable section

namespace Canon

/-- Evaluation at the point and the elbows is an equivalence from the unoriented presentation to
the unoriented bordism bicategory.

Route: the homomorphism out of the free bicategory (Theorem 2.78) is
`SymmetricMonoidalPresentation.Free.evalHomomorphism` at `Bord2.Unoriented.pointModel`. The
Whitehead theorem (Theorem 2.25) is the definition of
`SymmetricMonoidalHomomorphism.IsEquivalence`, reduced by duals of points and adjoints of elbows,
`Bord2.Unoriented.isEquivalence_of_unit`, to objects, 1-morphisms out of the unit and 2-morphisms
out of the identity of the unit. Departures: in place of the planar decomposition (Theorem 3.47),
the comparison with diagrams (Lemma 3.48) and the computadic semistrict model (Proposition 3.49),
objects and 1-morphisms are reached by `Bord2.Unoriented.exists_obj_areEquivalentObjects` and
`Bord2.Unoriented.exists_map_iso`, and the 2-morphisms follow the alternative route through the
classification of surfaces: the oriented cusps read in the presentation are coherent,
`Bord2.Unoriented.exists_isShuffle_orientedReading`, the involution and crosscap of the circle
satisfy their relations, `Bord2.Unoriented.isCrosscap_circleTwist`, and these relations are
complete for surfaces, `Bord2.Unoriented.bijective_evalCell_unit`. -/
theorem unorientedBordism_presentation_proved :
    ∃ φ : SymmetricMonoidalHomomorphism Bord2.Unoriented.presentation.Free
      (BordismPoints PUnit.{1}), φ.IsEquivalence :=
  ⟨_, Bord2.Unoriented.isEquivalence_evalHomomorphism⟩

end Canon
