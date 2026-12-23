import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairCorner

/-!
# Faces of one vertex in the shapes of pairs and corners

Each box left out of the parts of a cancelling pair or of its corner has two vertices in the first
direction, so the parts have the same faces of one vertex there as the whole: the hypothesis of
base change along a seam.

## Main results

* `TangleGeneral.Values.mem_pairLong_of_card_eq_one`
* `TangleGeneral.Values.mem_cornerLeft_of_card_eq_one`
-/

namespace TangleGeneral.Values

open CobordismLow.Local

/-- A face of one vertex in the first direction avoids every box of more. -/
theorem mem_avoiding_of_card_eq_one {G : Face 1 pairIndex} {a : Finset (Fin 4)}
    {b : Finset (Fin 3)} (h : (G.1 0).card = 1) (ha : 1 < a.card) :
    G ∈ avoiding (k := pairIndex) a b :=
  fun e ↦ (Nat.lt_of_lt_of_le ha (Finset.card_le_card e.2.1)).ne' h

/-- The data with the long box has all faces of one vertex in the first direction. -/
theorem mem_pairLong_of_card_eq_one {G : Face 1 pairIndex} (hG : G ∈ pairRegion)
    (h : (G.1 0).card = 1) : G ∈ pairLong :=
  ⟨⟨hG, mem_avoiding_of_card_eq_one h (by decide)⟩, mem_avoiding_of_card_eq_one h (by decide)⟩

/-- The left sides of a corner have all its faces of one vertex in the first direction. -/
theorem mem_cornerLeft_of_card_eq_one {G : Face 1 pairIndex} (hG : G ∈ pairCorner)
    (h : (G.1 0).card = 1) : G ∈ cornerLeft :=
  ⟨⟨⟨hG, mem_avoiding_of_card_eq_one h (by decide)⟩, mem_avoiding_of_card_eq_one h (by decide)⟩,
    mem_avoiding_of_card_eq_one h (by decide)⟩

end TangleGeneral.Values
