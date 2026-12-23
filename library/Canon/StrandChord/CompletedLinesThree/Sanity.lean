/-
Tests for the completed algebra of chord diagrams on three lines.
-/
import Canon.StrandChord.CompletedLinesThree
import Canon.StrandChord.KZAssociator.Sanity
import Canon.Lemmas.StrandChord.BraidWeight
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.StrandChord.DegreeOne
import Canon.Lemmas.StrandChord.Lines

/-!
# Tests for the algebra `Â(3)`

* The formal sums: an element of `Â(3)` has one term in each degree `n`, an element of
  `A_n(3, 0)`; every family of such terms is the family of terms of exactly one element; the
  terms of degree one fill a space of dimension six, spanned by the six diagrams with one chord
  on three lines.
* The product: the term of degree `n` of a product is the sum of the products of the terms of
  degrees `i` and `j` with `i + j = n`; the classes of two diagrams multiply by gluing the
  lines, and the class of the diagram without chords is the unit.
* The relations: the chord joining the first two lines commutes with the sum of the chords from
  these lines to the third; the chords joining the first line to the other two do not commute;
  the class of a diagram with an isolated chord is not zero.
* Elements: the exponential of half a chord begins with `1`, half the chord and one eighth of
  its square; the Knizhnik–Zamolodchikov associator is an element of `Â(3)` over the complex
  numbers, with first terms `1`, `0` and `[u₁₂, u₂₃] / 24`, and it is invertible.
* `Â(3)` is not `A(3)`: over the rational numbers it is not countable.
-/

namespace StrandChord

namespace CompletedLinesThreeSanity

open Diagram CompletedChordAlgebra

/-! ### The formal sums -/

section Sums

variable (R : Type*) [CommRing R]

/-- Link: `Â(3)` is the completed algebra of chord diagrams on the strands `0, 1, 2`. -/
theorem coe_eq_completedChordAlgebra : CompletedLinesThree R = CompletedChordAlgebra R (Fin 3) :=
  rfl

/-- The term of degree `n` of an element of `Â(3)` lies in `A_n(3, 0)`, the span of the classes
of the diagrams with `n` chords. -/
theorem component_mem_degreePart (x : CompletedLinesThree R) (n : ℕ) :
    GradedCompletion.component _ n x ∈ ChordAlgebra.degreePart R (Fin 3) n :=
  GradedCompletion.component_mem n x

/-- Every family `a₀, a₁, a₂, …` with `a_n` in `A_n(3, 0)` is the family of the terms of exactly
one element of `Â(3)`: the formal sum `a₀ + a₁ + a₂ + ⋯`. -/
theorem existsUnique_component_eq (a : ∀ n, ChordAlgebra.degreePart R (Fin 3) n) :
    ∃! x : CompletedLinesThree R, ∀ n, GradedCompletion.component _ n x = a n := by
  refine ⟨GradedCompletion.mk _ a, fun n => GradedCompletion.component_mk a n, fun y hy => ?_⟩
  exact GradedCompletion.ext fun n => by rw [hy n, GradedCompletion.component_mk]

/-- Two elements of `Â(3)` with the same terms are equal. -/
theorem eq_of_component_eq {x y : CompletedLinesThree R}
    (h : ∀ n, GradedCompletion.component _ n x = GradedCompletion.component _ n y) : x = y :=
  GradedCompletion.ext h

/-- Over the rational numbers the terms of degree one of the elements of `Â(3)` form a space of
dimension six: there are six diagrams with one chord on three lines, and no four-term relation
between them.  This is the number of lines: on `p` lines the dimension is `p (p + 1) / 2`. -/
theorem finrank_map_component_one :
    Module.finrank ℚ (Submodule.map (GradedCompletion.component _ 1)
      (⊤ : Submodule ℚ (CompletedLinesThree ℚ))) = 6 := by
  rw [Submodule.map_top, GradedCompletion.range_component]
  exact ChordAlgebra.finrank_degreePart_one_fin_three ℚ

/-- The term of degree one of an element of `Â(3)` is a combination of the classes of the six
diagrams with one chord: a chord on one of the three lines or between two of them. -/
theorem component_one_mem_span (x : CompletedLinesThree R) :
    GradedCompletion.component _ 1 x ∈ Submodule.span R (Set.range fun k : Fin 6 =>
      ChordAlgebra.of R (Fin 3)
        (![chord 0 0, chord 0 1, chord 0 2, chord 1 1, chord 1 2, chord 2 2] k)) := by
  have h := GradedCompletion.component_mem 1 x
  rw [ChordAlgebra.degreePart_one_fin_three] at h
  exact h

end Sums

/-! ### The product -/

section Product

variable (R : Type*) [CommRing R]

/-- The product is extended degree by degree: the term of degree `n` of a product is the sum of
the products of the terms of degrees `i` and `j` with `i + j = n`. -/
theorem component_mul (x y : CompletedLinesThree R) (n : ℕ) :
    GradedCompletion.component _ n (x * y) =
      ∑ p ∈ Finset.antidiagonal n,
        GradedCompletion.component _ p.1 x * GradedCompletion.component _ p.2 y :=
  GradedCompletion.component_mul n x y

/-- The class of a diagram is the element of `Â(3)` with one term, the class of the diagram in
`A(3)`, in the degree of the diagram. -/
theorem eq_ofDiagram_iff (D : Diagram (Fin 3)) (x : CompletedLinesThree R) :
    x = ofDiagram R D ↔ ∀ n, GradedCompletion.component _ n x =
      if n = D.degree then ChordAlgebra.of R (Fin 3) D else 0 := by
  constructor
  · rintro rfl n
    exact CompletedChordAlgebra.component_ofDiagram R n D
  · intro h
    exact GradedCompletion.ext fun n => by
      rw [h n, CompletedChordAlgebra.component_ofDiagram]

/-- The classes of two diagrams multiply by gluing the lines, the first diagram on top, and the
class of the diagram without chords is the unit. -/
theorem ofDiagram_mul_ofDiagram (D E : Diagram (Fin 3)) :
    ofDiagram R D * ofDiagram R E = (ofDiagram R (stack D E) : CompletedLinesThree R) ∧
      ofDiagram R 1 = (1 : CompletedLinesThree R) :=
  ⟨(ofDiagram_mul R D E).symm, ofDiagram_one R⟩

/-- The chord joining the first two lines times the chord on the first line: the joining chord
ends above the other chord, since the first factor is on top.  So along the first line, from its
top to its bottom, the end point of the first factor comes before the end points of the second
factor: the line of the first factor is continued by the line of the second. -/
theorem ofDiagram_chord_mul_chord (x y : CompletedLinesThree R)
    (hx : x = ofDiagram R (chord 0 1)) (hy : y = ofDiagram R (chord 0 0)) :
    x * y = ofDiagram R (ofRaw {s((0, 0), (0, 1)), s((0, 2), (1, 0))}) ∧
      y * x = ofDiagram R (ofRaw {s((0, 0), (1, 0)), s((0, 1), (0, 2))}) := by
  subst hx hy
  rw [← ofDiagram_mul, ← ofDiagram_mul]
  exact ⟨congrArg _ (by decide), congrArg _ (by decide)⟩

end Product

/-! ### The relations -/

section Relations

variable (R : Type*) [CommRing R]

/-- The four-term relation in commutator form: the chord joining the first two lines commutes
with the sum of the chords from these two lines to the third. -/
theorem ofDiagram_chord_mul_add_comm :
    (ofDiagram R (chord 0 1) * (ofDiagram R (chord 0 2) + ofDiagram R (chord 1 2)) :
        CompletedLinesThree R) =
      (ofDiagram R (chord 0 2) + ofDiagram R (chord 1 2)) * ofDiagram R (chord 0 1) := by
  apply GradedCompletion.ext
  intro n
  rw [mul_add, add_mul, ← ofDiagram_mul, ← ofDiagram_mul, ← ofDiagram_mul, ← ofDiagram_mul,
    map_add, map_add, CompletedChordAlgebra.component_ofDiagram,
    CompletedChordAlgebra.component_ofDiagram, CompletedChordAlgebra.component_ofDiagram,
    CompletedChordAlgebra.component_ofDiagram]
  simp only [degree_mul, degree_chord]
  split_ifs
  · have h := ChordAlgebra.of_chord_mul_add (R := R) (i := (0 : Fin 3)) (j := 1) (k := 2)
      (by decide) (by decide) (by decide)
    rwa [mul_add, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at h
  · rw [add_zero]

/-- The chords joining the first line to the second and to the third do not commute. -/
theorem ofDiagram_chord_mul_ne :
    (ofDiagram ℚ (chord 0 2) * ofDiagram ℚ (chord 0 1) : CompletedLinesThree ℚ) ≠
      ofDiagram ℚ (chord 0 1) * ofDiagram ℚ (chord 0 2) := by
  intro h
  have h2 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 2) h
  rw [← ofDiagram_mul, ← ofDiagram_mul, CompletedChordAlgebra.component_ofDiagram,
    CompletedChordAlgebra.component_ofDiagram, if_pos (by decide), if_pos (by decide),
    map_mul, map_mul] at h2
  exact ChordAlgebra.chord_mul_chord_ne ℚ h2

/-- Framing independence is not imposed: over a nontrivial ring the class of the diagram with
one chord that has both end points next to each other on the first line is not zero. -/
theorem ofDiagram_chord_self_ne_zero [Nontrivial R] :
    ofDiagram R (chord 0 0) ≠ (0 : CompletedLinesThree R) := by
  intro h
  have h1 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1) h
  rw [CompletedChordAlgebra.component_ofDiagram, if_pos (degree_chord _ _).symm, map_zero] at h1
  exact ChordAlgebra.of_ne_zero R (Fin 3) _ h1

end Relations

/-! ### Elements -/

section Elements

/-- The exponential of half the chord joining the first two lines is an element of `Â(3)` with
infinitely many terms; the first three are `1`, half the chord and one eighth of its square. -/
theorem component_rMatrix (x : CompletedLinesThree ℚ) (hx : x = (rMatrix ℚ 0 1).val) :
    GradedCompletion.component _ 0 x = 1 ∧
      GradedCompletion.component _ 1 x = (2⁻¹ : ℚ) • ChordAlgebra.of ℚ (Fin 3) (chord 0 1) ∧
      GradedCompletion.component _ 2 x =
        (8⁻¹ : ℚ) •
          (ChordAlgebra.of ℚ (Fin 3) (chord 0 1) * ChordAlgebra.of ℚ (Fin 3) (chord 0 1)) := by
  subst hx
  exact ⟨component_zero_rMatrix ℚ 0 1, component_one_rMatrix ℚ 0 1, component_two_rMatrix ℚ 0 1⟩

/-- The Knizhnik–Zamolodchikov associator is an element of `Â(3)` over the complex numbers; its
first terms are `1`, `0` and `[u₁₂, u₂₃] / 24`. -/
theorem component_kzAssociator (x : CompletedLinesThree ℂ) (hx : x = kzAssociator) :
    GradedCompletion.component _ 0 x = 1 ∧
      GradedCompletion.component _ 1 x = 0 ∧
      GradedCompletion.component _ 2 x =
        (24⁻¹ : ℂ) •
          (ChordAlgebra.of ℂ (Fin 3) (chord 0 1) * ChordAlgebra.of ℂ (Fin 3) (chord 1 2) -
            ChordAlgebra.of ℂ (Fin 3) (chord 1 2) * ChordAlgebra.of ℂ (Fin 3) (chord 0 1)) := by
  subst hx
  exact ⟨component_zero_kzAssociator, component_one_kzAssociator, component_two_kzAssociator⟩

/-- An element of `Â(3)` whose term of degree zero is `1` is invertible. -/
theorem isUnit_of_component_zero_eq_one (R : Type*) [CommRing R] (x : CompletedLinesThree R)
    (hx : GradedCompletion.component _ 0 x = 1) : IsUnit x :=
  GradedCompletion.isUnit_of_component_zero_eq_one _ hx

/-- The Knizhnik–Zamolodchikov associator is an invertible element of `Â(3)` over the complex
numbers. -/
theorem isUnit_kzAssociator (x : CompletedLinesThree ℂ) (hx : x = kzAssociator) : IsUnit x :=
  isUnit_of_component_zero_eq_one ℂ x (hx ▸ component_zero_kzAssociator)

end Elements

/-! ### Not the algebra of finite sums -/

section Countable

/-- Over the rational numbers `Â(3)` is not countable: its elements are formal sums of terms of
all degrees, not finite combinations of diagrams. -/
theorem not_countable_rat : ¬ Countable (CompletedLinesThree ℚ) :=
  CompletedChordAlgebra.not_countable ℚ (Fin 3)

end Countable

end CompletedLinesThreeSanity

end StrandChord
