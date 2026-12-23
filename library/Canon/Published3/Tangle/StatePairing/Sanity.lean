/-
Tests of the crossingless pairing that a resolution of a plane tangle diagram gives.
-/
import Canon.Lemmas.Tangle.ExampleCodes
import Canon.Published3.Tangle.StatePairing
import Canon.Tangle.Resolution

/-!
# The pairing of the end points by a resolution, tested

Values on one crossing, on a curl and on two strands that cross twice; a diagram without crossings
keeps its pairing; the pairing agrees with the arcs of the resolved diagram, and the bracket of a
tangle diagram is the sum over the resolutions of their pairings with weights.
-/

namespace Published3.StatePairingSanity

open TangleB.PD TangleB.PD.Example LaurentPolynomial

variable {a b : ℕ}

/-- The crossing whose strand from the lower left to the upper right is in front: its
`0`-resolution is the pair of vertical strands, its `1`-resolution the cup and the cap. -/
theorem statePairing_crossing_true :
    (statePairing (crossing true) fun _ => false).1 = TemperleyLiebB.idPartner 2 ∧
      (statePairing (crossing true) fun _ => true).1 =
        TemperleyLiebB.cupCapPartner 0 Nat.one_lt_two := by
  decide

/-- The other crossing: its `0`-resolution is the cup and the cap, its `1`-resolution the pair of
vertical strands. -/
theorem statePairing_crossing_false :
    (statePairing (crossing false) fun _ => false).1 =
        TemperleyLiebB.cupCapPartner 0 Nat.one_lt_two ∧
      (statePairing (crossing false) fun _ => true).1 = TemperleyLiebB.idPartner 2 := by
  decide

/-- Both resolutions of a curl give the vertical strand. -/
theorem statePairing_curl : ∀ ov s, (statePairing (curl ov) s).1 = TemperleyLiebB.idPartner 1 := by
  decide

/-- Two strands that cross twice, and could be pulled apart: one of the four resolutions gives the
pair of vertical strands, the other three give the cup and the cap. -/
theorem statePairing_bigon : ∀ s, (statePairing bigon s).1 =
    if s = ![false, true] then TemperleyLiebB.idPartner 2
    else TemperleyLiebB.cupCapPartner 0 Nat.one_lt_two := by
  decide

/-- Vertical strands without crossings give the identity diagram. -/
theorem statePairing_strands (n : ℕ) (s : (strands n).State) :
    (statePairing (strands n) s).1 = TemperleyLiebB.idPartner n := by
  funext p
  cases p <;> rfl

/-- The pairing is that of the arcs of the resolved diagram. -/
theorem resolution_edge (D : TangleB.PD a b) (s : D.State) (p : Fin a ⊕ Fin b) :
    (D.resolution s).edge (Sum.inr p) = Sum.inr ((statePairing D s).1 p) :=
  rfl

/-- The bracket of a tangle diagram is the sum over its resolutions `s` of the Temperley–Lieb
diagram of `s` times `(-q⁻¹)` to the number of `1`-resolutions times `q + q⁻¹` to the number of
closed curves. -/
theorem bracket_eq_sum (D : TangleB.PD a b) :
    D.bracket = ∑ s : D.State, Finsupp.single (statePairing D s)
      ((-T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
        (T 1 + T (-1)) ^ D.numCircles s) :=
  Finset.sum_congr rfl fun s _ => dif_pos (D.partner_isDiagram s)

end Published3.StatePairingSanity
