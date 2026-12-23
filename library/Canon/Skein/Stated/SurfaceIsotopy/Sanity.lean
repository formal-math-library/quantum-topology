import Canon.Lemmas.ComplementaryLemmas.SkeinStated.SurfaceIsotopy

/-!
# Tests for isotopies of a marked surface

The two halves of a square are isotopic to the square. A full twist of an annulus is homotopic to
the identity, but it is not isotopic to it, and no way of filling up undoes it. -/

noncomputable section

namespace SurfaceIsotopySanity

open ComplementaryLemmas ComplementaryLemmas.SurfaceIsotopy AnnulusPunctures

/-- A bigon without holes is filled up as its coproduct asks: each half is isotopic to the whole
bigon, and the embedding is the identity. -/
theorem fillsToId_bigon : FillsToId GluedBigons.bigon true (GluedBigons.half false) (.id _) ∧
    FillsToId GluedBigons.bigon false (GluedBigons.half true) (.id _) :=
  ⟨fillsToId_half false, fillsToId_half true⟩

/-- A full twist is not undone by filling up, so braided arcs are excluded. -/
theorem not_fillsToId_annulus :
    ¬FillsToId AnnulusTwist.ringThree (2 : Fin 3) (.id Ann) AnnulusTwist.twist :=
  not_fillsToId_twist

/-- Without the conditions on the boundary the twist would be isotopic to the identity. -/
theorem not_isIsotopicToId_annulus : (ContinuousMap.id Ann).Homotopic AnnulusTwist.twist ∧
    ¬IsIsotopicToId AnnulusTwist.ringTwo {true} AnnulusTwist.twist :=
  ⟨AnnulusTwist.homotopic_twist, not_isIsotopicToId_twist⟩

end SurfaceIsotopySanity

end
