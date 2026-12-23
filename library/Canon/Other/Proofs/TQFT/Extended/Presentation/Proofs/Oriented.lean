import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.CuspCoherence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedEquivalence
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Equivalence
import Canon.Other.Proofs.TQFT.Extended.Presentation.Oriented
import Canon.Other.Proofs.TQFT.Extended.Presentation.Unoriented
import Canon.Other.Proofs.TQFT.Extended.SymmetricMonoidal

/-!
# Proof: the presentation of the oriented 2-dimensional bordism bicategory
-/

noncomputable section

namespace Canon

/-- The oriented bordism bicategory is equivalent to the symmetric monoidal bicategory presented
by the points of both signs, the two elbows, the Morse cells and the cusps.

Route: the homomorphism out of the free bicategory (Theorem 2.78) is
`SymmetricMonoidalPresentation.Free.evalHomomorphism` at `Bord2.Oriented.pointModel`. The Whitehead
theorem (Theorem 2.25) is the definition of `SymmetricMonoidalHomomorphism.IsEquivalence`, reduced
by duals of points and adjoints of elbows, `Bord2.Oriented.isEquivalence_of_unit`, to objects,
1-morphisms out of the unit and 2-morphisms out of the identity of the unit. Departures: in place
of the planar decomposition (Theorem 3.47), the comparison with diagrams (Lemma 3.48) and the
computadic semistrict model (Proposition 3.49), objects are reached by
`Bord2.Oriented.exists_obj_areEquivalentObjects` and 1-morphisms by cutting into arcs,
`Bord2.Oriented.exists_map_iso`; the 2-morphisms follow the alternative route through the
classification of surfaces: composites of cusps and coherence cells between powers of the circle
are shuffles, `Bord2.Oriented.cuspCoherence`, so evaluation is bijective by normal forms of
Frobenius words and their realisation by surfaces, `Bord2.Oriented.bijective_evalCell_unit`. -/
theorem orientedBordism_presentation_proved :
    SymmetricMonoidalBiequivalent Bord2.Oriented.presentation.Free (BordismPoints ℤˣ) :=
  ⟨_, Bord2.Oriented.isEquivalence_evalHomomorphism Bord2.Oriented.cuspCoherence⟩

end Canon
