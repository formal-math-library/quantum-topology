import Canon.Lemmas.StrandChord.Erase
import Canon.Lemmas.StrandChord.PullComp
import Canon.StrandChord.Cabling

/-!
# Tests for the cabling maps of chord diagrams

Values of `ChordAlgebra.pull` on classes of diagrams for the maps of strands that double a
strand, delete a strand, add a strand and permute the strands; the cabling map keeps the degree,
is compatible with composition of maps of strands, and is the identity along the identity.
-/

namespace StrandChord

namespace ChordAlgebra

open Diagram

section Values

variable (R : Type*) [CommRing R]

/-- The value of a cabling map on the class of a diagram is the sum of the classes of its
liftings. -/
theorem pull_of_eq_sum {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    (f : κ → Option ι) (D : Diagram ι) :
    pull R f (of R ι D) = ((D.lifts f).map (of R κ)).sum :=
  pull_of R f D

/-- Doubling the first of two strands: the chord joining the two strands goes to the sum of the
two chords that join a copy of the first strand to the last strand. -/
theorem pull_double_chord :
    pull ℚ ![some 0, some 0, some 1] (of ℚ (Fin 2) (chord 0 1)) =
      of ℚ (Fin 3) (chord 0 2) + of ℚ (Fin 3) (chord 1 2) := by
  rw [pull_of, show lifts ![some 0, some 0, some 1] (chord (0 : Fin 2) 1) =
    {chord (0 : Fin 3) 2, chord 1 2} by decide]
  show of ℚ (Fin 3) (chord 0 2) + (of ℚ (Fin 3) (chord 1 2) + 0) = _
  rw [add_zero]

/-- Doubling the strand of a chord with both end points on it: each end point goes to either
copy, and the chord joining the two copies arises twice. -/
theorem pull_double_chord_self :
    pull R ![some 0, some 0] (of R (Fin 1) (chord 0 0)) =
      of R (Fin 2) (chord 0 0) + 2 * of R (Fin 2) (chord 0 1) + of R (Fin 2) (chord 1 1) := by
  rw [pull_of, show lifts ![some 0, some 0] (chord (0 : Fin 1) 0) =
    {chord (0 : Fin 2) 0, chord 0 1, chord 0 1, chord 1 1} by decide]
  show of R (Fin 2) (chord 0 0) + (of R (Fin 2) (chord 0 1) +
    (of R (Fin 2) (chord 0 1) + (of R (Fin 2) (chord 1 1) + 0))) = _
  rw [add_zero, two_mul, add_assoc, add_assoc]

/-- Doubling is multiplicative: two chords stacked on the doubled strand go to the four stacks of
their liftings. -/
theorem pull_double_chord_mul_chord :
    pull R ![some 0, some 0, some 1] (of R (Fin 2) (chord 0 1 * chord 0 1)) =
      (of R (Fin 3) (chord 0 2) + of R (Fin 3) (chord 1 2)) *
        (of R (Fin 3) (chord 0 2) + of R (Fin 3) (chord 1 2)) := by
  have h : pull R ![some 0, some 0, some 1] (of R (Fin 2) (chord 0 1)) =
      of R (Fin 3) (chord 0 2) + of R (Fin 3) (chord 1 2) := by
    rw [pull_of, show lifts ![some 0, some 0, some 1] (chord (0 : Fin 2) 1) =
      {chord (0 : Fin 3) 2, chord 1 2} by decide]
    show of R (Fin 3) (chord 0 2) + (of R (Fin 3) (chord 1 2) + 0) = _
    rw [add_zero]
  rw [map_mul, map_mul, h]

/-- Deleting the second of two strands kills the chord that has an end point on it. -/
theorem pull_delete_chord : pull R ![some 0] (of R (Fin 2) (chord 0 1)) = 0 := by
  rw [pull_of, show lifts ![some 0] (chord (0 : Fin 2) 1) = 0 by decide]
  rfl

/-- The value `0` of the deletion on the chord that joins the two strands, a sum over no
lifting, is not forced by its values on the other diagrams: erasing the chords with an end point
on the second strand gives an algebra map with the values of the deletion on the diagrams
without end point on that strand, and it sends that chord to `1`. -/
theorem exists_algHom_eq_pull_delete_of_count_eq_zero :
    ∃ φ : ChordAlgebra ℚ (Fin 2) →ₐ[ℚ] ChordAlgebra ℚ (Fin 1),
      (∀ D : Diagram (Fin 2), D.count 1 = 0 →
        φ (of ℚ (Fin 2) D) = pull ℚ ![some 0] (of ℚ (Fin 2) D)) ∧
      φ (of ℚ (Fin 2) (chord 0 1)) = 1 := by
  obtain ⟨φ, hφ⟩ := exists_algHom_liftSum_eraseChordsOn ℚ (![some 0] : Fin 1 → Option (Fin 2))
    (· = 1)
  refine ⟨φ, fun D hD => ?_, ?_⟩
  · rw [hφ, pull_of, eraseChordsOn_eq_self]
    intro c hc x hx h1
    have h2 := (D.mem_points_iff x.1 x.2).mp (Raw.mem_points.mpr ⟨c, hc, Sym2.mem_toFinset.mp hx⟩)
    rw [h1, hD] at h2
    exact Nat.not_lt_zero _ h2
  · rw [hφ, show eraseChordsOn (· = 1) (chord (0 : Fin 2) 1) = 1 by decide]
    exact liftSum_one ℚ _

/-- Deleting the second of two strands keeps a chord that has no end point on it. -/
theorem pull_delete_chord_self :
    pull R ![some 0] (of R (Fin 2) (chord 0 0)) = of R (Fin 1) (chord 0 0) := by
  rw [pull_of, show lifts ![some 0] (chord (0 : Fin 2) 0) = {chord (0 : Fin 1) 0} by decide]
  show of R (Fin 1) (chord 0 0) + 0 = _
  rw [add_zero]

/-- Adding a strand in the middle: the new strand gets no end point. -/
theorem pull_add_strand_chord :
    pull R ![some 0, none, some 1] (of R (Fin 2) (chord 0 1)) = of R (Fin 3) (chord 0 2) := by
  rw [pull_of, show lifts ![some 0, none, some 1] (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 2} by
    decide]
  show of R (Fin 3) (chord 0 2) + 0 = _
  rw [add_zero]

/-- Exchanging the first two of three strands moves the end points along. -/
theorem pull_swap_chord_mul_chord :
    pull R ![some 1, some 0, some 2] (of R (Fin 3) (chord 0 0 * chord 1 2)) =
      of R (Fin 3) (chord 1 1 * chord 0 2) := by
  rw [pull_of, show lifts ![some 1, some 0, some 2] (chord (0 : Fin 3) 0 * chord 1 2) =
    {chord (1 : Fin 3) 1 * chord 0 2} by decide]
  show of R (Fin 3) (chord 1 1 * chord 0 2) + 0 = _
  rw [add_zero]

end Values

section Laws

variable (R : Type*) [CommRing R] {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  [Fintype κ] [Fintype μ]

/-- A cabling map sends the class of the diagram without chords to the unit. -/
theorem pull_of_one (f : κ → Option ι) : pull R f (of R ι 1) = 1 := by
  rw [map_one, map_one]

/-- A cabling map keeps the degree. -/
theorem pull_mem_degreePart_of_mem (f : κ → Option ι) {d : ℕ} {x : ChordAlgebra R ι}
    (hx : x ∈ degreePart R ι d) : pull R f x ∈ degreePart R κ d :=
  pull_mem_degreePart R f d x hx

/-- Cabling along `f` and then along `g` is cabling along the composite map of strands. -/
theorem pull_pull_eq (f : κ → Option ι) (g : μ → Option κ) (x : ChordAlgebra R ι) :
    pull R g (pull R f x) = pull R (fun c => (g c).bind f) x :=
  pull_pull R f g x

/-- Cabling along the identity map of strands is the identity. -/
theorem pull_some_eq [Fintype ι] (x : ChordAlgebra R ι) : pull R (some : ι → Option ι) x = x := by
  rw [pull_some]
  rfl

/-- Doubling a strand and then deleting one of the two copies gives back the element. -/
theorem pull_delete_pull_double (x : ChordAlgebra R (Fin 2)) :
    pull R ![some 1, some 2] (pull R ![some 0, some 0, some 1] x) = x := by
  rw [pull_pull, show (fun c => (![some 1, some 2] c).bind ![some 0, some 0, some 1]) =
    (some : Fin 2 → Option (Fin 2)) by decide, pull_some]
  rfl

end Laws

end ChordAlgebra

end StrandChord
