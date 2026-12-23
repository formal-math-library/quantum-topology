/-
Tests for the mirror image of a tangle diagram.
-/
import Canon.Lemmas.Diagram.RationalShift
import Canon.Lemmas.Tangle.LinkCode
import Canon.Published2.TangleDiagram.Mirror

/-!
# Tests for the mirror image of a tangle diagram

The mirror image of a rational tangle is the rational tangle with the negative entries, and for
diagrams without ends it is the mirror image of link diagrams.
-/

namespace Published2.TangleDiagram.MirrorSanity

open Diagram

/-- Property. The mirror image of the mirror image is the given diagram. -/
theorem mirror_mirror {a b : ℕ} (T : TangleB.PD a b) : mirror (mirror T) = T := by
  simp [mirror]

/-- Value. The mirror image of the rational tangle `T(aₙ, …, a₁)` is `T(-aₙ, …, -a₁)`. -/
theorem mirror_rationalTangle (a : List ℤ) :
    mirror (rationalTangle a) = rationalTangle (a.map Neg.neg) :=
  (rationalAux_map_neg true a).symm

/-- Value. At both crossings of the rational tangle `T(2)` the strand of positive slope, through the
ends `1` and `3`, is in front, and in the mirror image it is behind. -/
theorem oddOver_mirror_two :
    (∀ c, (rationalTangle [2]).oddOver c = true) ∧
      ∀ c, (mirror (rationalTangle [2])).oddOver c = false := by
  decide

/-- Property. Closing the mirror image of a tangle with two ends on each line gives the mirror image
of the closed diagram. -/
theorem numerator_mirror (T : TangleB.PD 2 2) : numerator (mirror T) = (numerator T).mirror :=
  numerator_switchCrossings T

/-- Link. For diagrams without ends the mirror image is that of link diagrams. -/
theorem mirror_ofLinkCode (D : Diagram.PD) :
    mirror (TangleB.PD.ofLinkCode D) = TangleB.PD.ofLinkCode D.mirror :=
  rfl

end Published2.TangleDiagram.MirrorSanity
