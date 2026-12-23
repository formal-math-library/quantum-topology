import Canon.Published3.Triangulation.Double

/-!
# The double of a triangulation: tests

Two faces that are glued stay glued in both copies, and a free face is glued to its twin. A face is
glued within its copy exactly when it was not free, and exchanging the copies is a symmetry. The
example is one tetrahedron with two free faces.
-/

namespace Published3.DoubleSanity

variable {n : ℕ} (G : PartialGluing n)

/-- The double has twice as many tetrahedra. -/
theorem card_tetrahedra : Fintype.card (Fin n × Bool) = 2 * n := by
  simp [mul_comm]

/-- Each face that is glued in `G` keeps its partner and its bijection of the labels in both
copies. -/
theorem partner_of_some {t : Fin n} {a : Fin 4} {u : Fin n} {b : Fin 4} {σ : Equiv.Perm (Fin 4)}
    (h : G.pairing (t, a) = some ((u, b), σ)) (i : Bool) :
    (doubledGluing G).partner ((t, i), a) = ((u, i), b) ∧
      (doubledGluing G).vertexMap ((t, i), a) = σ := by
  simp only [doubledGluing, doubledPairing_of_some G h i, and_self]

/-- Each free face of `G` is glued to its twin in the other copy, by the identity of the labels. -/
theorem partner_of_none {t : Fin n} {a : Fin 4} (h : G.pairing (t, a) = none) (i : Bool) :
    (doubledGluing G).partner ((t, i), a) = ((t, !i), a) ∧
      (doubledGluing G).vertexMap ((t, i), a) = 1 := by
  simp only [doubledGluing, doubledPairing_of_none G h i, and_self]

/-- A face of the double is glued to a face of the same copy exactly when it is not free in `G`. -/
theorem copy_eq_iff (t : Fin n) (a : Fin 4) (i : Bool) :
    ((doubledGluing G).partner ((t, i), a)).1.2 = i ↔ G.pairing (t, a) ≠ none := by
  obtain h | ⟨⟨⟨u, b⟩, σ⟩, h⟩ := (G.pairing (t, a)).eq_none_or_eq_some
  · simp [(partner_of_none G h i).1, h]
  · simp [(partner_of_some G h i).1, h]

/-- The exchange of the two copies is a symmetry of the double. -/
theorem partner_exchange (t : Fin n) (a : Fin 4) (i : Bool) :
    (doubledGluing G).partner ((t, !i), a) =
      ((((doubledGluing G).partner ((t, i), a)).1.1, !((doubledGluing G).partner ((t, i), a)).1.2),
        ((doubledGluing G).partner ((t, i), a)).2) ∧
      (doubledGluing G).vertexMap ((t, !i), a) = (doubledGluing G).vertexMap ((t, i), a) := by
  obtain h | ⟨⟨⟨u, b⟩, σ⟩, h⟩ := (G.pairing (t, a)).eq_none_or_eq_some
  · simp [partner_of_none G h]
  · simp [partner_of_some G h]

/-- The example: one tetrahedron whose faces `0` and `1` are glued by the exchange of the labels `0`
and `1`, while its faces `2` and `3` are free. -/
def book : PartialGluing 1 where
  pairing f := if f.2 < 2 then some ((0, Equiv.swap 0 1 f.2), Equiv.swap 0 1) else none
  pairing_symm := by decide
  pairing_ne := by decide
  pairing_opposite := by decide

/-- In the double of the example the face `0` of a copy is glued to the face `1` of that copy, and
the face `2` to the face `2` of the other copy, with all labels kept. -/
theorem partner_book (i : Bool) :
    (doubledGluing book).partner ((0, i), 0) = ((0, i), 1) ∧
      (doubledGluing book).partner ((0, i), 2) = ((0, !i), 2) ∧
      (doubledGluing book).vertexMap ((0, i), 2) = 1 := by
  revert i
  decide

end Published3.DoubleSanity
