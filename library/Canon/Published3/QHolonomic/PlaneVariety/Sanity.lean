import Canon.Published3.QHolonomic.PlaneVariety
import Canon.QHolonomic.CharacteristicVariety.Sanity

/-!
# Tests for the characteristic variety in the plane

The coloured Jones function `n ↦ [n]` of the unknot gives the whole line `L = 1`, with its point
`M = 0` outside the torus.  The zero sequence gives the empty set, and a sequence without
recurrences the plane.  The variety in the plane is the smallest algebraic set that contains the
characteristic variety, and it has no further points in the torus.
-/

namespace Published3.PlaneVarietySanity

open MvPolynomial _root_.QHolonomic Published3.QHolonomic

variable {R : Type*} [CommRing R]

/-- The unknot at `t = -1`: the line `L = 1` of the plane. -/
theorem planeCharacteristicVariety_unknot (t : (LaurentPolynomial ℂ)ˣ)
    (ht : (t : LaurentPolynomial ℂ) = LaurentPolynomial.T 1)
    (h : LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1) (t : LaurentPolynomial ℂ) *
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1) (t : LaurentPolynomial ℂ) = 1) :
    planeCharacteristicVariety (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1)) t h (unknotSeq t) =
      {p : Fin 2 → ℂ | p 0 = 1} :=
  closure_characteristicVariety_recurrenceIdeal_unknotSeq _ t h fun _ hk =>
    laurent_zpow_eq_one t ht hk

/-- The point `(1, 0)` belongs to the variety of the unknot, but not to the torus. -/
theorem one_zero_mem (t : (LaurentPolynomial ℂ)ˣ)
    (ht : (t : LaurentPolynomial ℂ) = LaurentPolynomial.T 1)
    (h : LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1) (t : LaurentPolynomial ℂ) *
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1) (t : LaurentPolynomial ℂ) = 1) :
    ![1, 0] ∈ planeCharacteristicVariety (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1)) t h
        (unknotSeq t) ∧
      ![1, 0] ∉ characteristicVariety (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1)) t h
        (recurrenceIdeal t (unknotSeq t)) := by
  refine ⟨?_, fun hp => hp.2.1 rfl⟩
  rw [planeCharacteristicVariety_unknot t ht]
  rfl

/-- The zero sequence satisfies every recurrence, also `1 = 0`. -/
theorem planeCharacteristicVariety_zero (φ : R →+* ℂ) (t : Rˣ) (ht : φ t * φ t = 1) :
    planeCharacteristicVariety φ t ht 0 = ∅ := by
  have h : recurrenceIdeal t (0 : ℤ → R) = ⊤ := by
    rw [Ideal.eq_top_iff_one, mem_recurrenceIdeal, map_zero]
  rw [planeCharacteristicVariety, h, characteristicVariety_top, vanishingIdeal_empty, zeroLocus_top,
    Set.bot_eq_empty]

/-- A sequence that satisfies no recurrence gives the whole plane. -/
theorem planeCharacteristicVariety_of_eq_bot (φ : R →+* ℂ) (t : Rˣ) (ht : φ t * φ t = 1)
    {f : ℤ → R} (hf : recurrenceIdeal t f = ⊥) : planeCharacteristicVariety φ t ht f = Set.univ := by
  rw [planeCharacteristicVariety, hf, closure_characteristicVariety_bot]

/-- The points of the variety in the torus are those of the characteristic variety. -/
theorem mem_characteristicVariety_iff (φ : R →+* ℂ) (t : Rˣ) (ht : φ t * φ t = 1) (f : ℤ → R) (p : Fin 2 → ℂ) :
    p ∈ characteristicVariety φ t ht (recurrenceIdeal t f) ↔
      p ∈ planeCharacteristicVariety φ t ht f ∧ p 0 ≠ 0 ∧ p 1 ≠ 0 :=
  mem_closure_characteristicVariety_iff φ t ht _ p

/-- The variety in the plane is the smallest algebraic set that contains the characteristic
variety. -/
theorem isLeast_planeCharacteristicVariety (φ : R →+* ℂ) (t : Rˣ) (ht : φ t * φ t = 1) (f : ℤ → R) :
    IsLeast {V : Set (Fin 2 → ℂ) | (∃ I : Ideal (MvPolynomial (Fin 2) ℂ), V = zeroLocus ℂ I) ∧
        characteristicVariety φ t ht (recurrenceIdeal t f) ⊆ V}
      (planeCharacteristicVariety φ t ht f) := by
  refine ⟨⟨⟨_, rfl⟩, fun p hp => ((mem_characteristicVariety_iff φ t ht f p).1 hp).1⟩, ?_⟩
  rintro _ ⟨⟨I, rfl⟩, hI⟩ p hp q hq
  exact hp q fun r hr => hI hr q hq

end Published3.PlaneVarietySanity
