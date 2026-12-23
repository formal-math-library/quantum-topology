/-
Tests for the algebra of chord diagrams on `p` lines.
-/
import Canon.StrandChord.LinesAlgebra
import Canon.Lemmas.StrandChord.Lines
import Canon.Lemmas.StrandChord.BraidWeight
import Canon.Lemmas.StrandChord.Chords
import Canon.Lemmas.StrandChord.OneStrand
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the algebra `A(p)` of chord diagrams on `p` lines

* The module: the classes of the chord diagrams on the `p` lines span `A(p)`, and `A(p)` is the
  free module on these diagrams divided by the span of the four-term relations: a function on
  diagrams extends to exactly one linear map when its values satisfy the four-term relations
  (`existsUnique_linearMap`).  No class of a diagram is zero: a diagram with an isolated chord
  is not set to zero.
* The product: the classes multiply by gluing the lines, the first factor on top, and the empty
  diagram is the unit; examples on one and on two lines.
* The four-term relations: on one line two chords side by side and two nested chords have the
  same class; on three lines the chord joining two lines commutes with the sum of the two
  chords from these lines to the third.
* The grading: `A(p)` is the direct sum of the parts `A_n(p, 0)` spanned by the diagrams with
  `n` chords, degrees add under products, each part is finitely generated, the part of degree
  zero consists of the scalars, and on two lines the part of degree one has the three diagrams
  with one chord as a basis.
* Few lines: `A(0)` consists of the scalars, so that it is finite over a finite ring; `A(1)` does
  not, and it is infinite over every nontrivial ring; `A(3)` is not commutative.
* `A(p)` is not its completion: over the rational numbers it is countable.
* The relations: `A(1)` is commutative, which the diagrams under gluing are not; `A(3)` is not
  commutative; no one-term relation is imposed, the diagram with one chord on a line and the
  diagram with two chords side by side having different classes.
-/

namespace StrandChord

namespace LinesAlgebraSanity

open Diagram

open LinesAlgebra (cls)

/-- The part `A_n(p, 0)` of `A(p)`: the span of the classes of the diagrams with `n` chords. -/
noncomputable abbrev part (R : Type*) [CommRing R] (p n : ℕ) : Submodule R (LinesAlgebra R p) :=
  Submodule.span R (cls R '' {D : Diagram (Fin p) | D.chords.card = n})

/-! ### The module -/

section Module

variable (R : Type*) [CommRing R] (p : ℕ)

/-- Link: the algebra of chord diagrams on `p` lines is the algebra of chord diagrams on the
strands `0, …, p - 1`. -/
theorem coe_eq_chordAlgebra : LinesAlgebra R p = ChordAlgebra R (Fin p) :=
  rfl

/-- The classes of the chord diagrams on the `p` lines span the algebra. -/
theorem span_range_of :
    Submodule.span R (Set.range fun D : Diagram (Fin p) => cls R D) = ⊤ :=
  ChordAlgebra.span_range_of R

/-- The four-term relation holds in the algebra: for a chord `{x, y}` of a diagram on the `p`
lines and a place `r` for the other end of a moving chord, the classes of the diagrams with the
moving end just below `x` and just below `y` add up to the same as those with the moving end
just above `x` and just above `y`. -/
theorem of_fourTerm_add {D : Diagram (Fin p)} {x y : Fin p × ℕ} (hxy : s(x, y) ∈ D.chords)
    (r : Fin p × ℕ) :
    cls R (D.fourTerm x y r 0) + cls R (D.fourTerm x y r 2) =
      cls R (D.fourTerm x y r 1) + cls R (D.fourTerm x y r 3) :=
  ChordAlgebra.of_fourTerm R hxy r

/-- The algebra is, as a module, the free module on the chord diagrams on the `p` lines divided
by the span of the four-term relations: a function on the diagrams, with values in any module,
whose values satisfy the four-term relations is the restriction of exactly one linear map on
the algebra. -/
theorem existsUnique_linearMap {V : Type*} [AddCommGroup V] [Module R V]
    (g : Diagram (Fin p) → V)
    (hg : ∀ (D : Diagram (Fin p)) (x y r : Fin p × ℕ), s(x, y) ∈ D.chords →
      g (D.fourTerm x y r 0) + g (D.fourTerm x y r 2) =
        g (D.fourTerm x y r 1) + g (D.fourTerm x y r 3)) :
    ∃! Φ : LinesAlgebra R p →ₗ[R] V, ∀ D, Φ (cls R D) = g D :=
  ChordAlgebra.existsUnique_linearMap R g hg

/-- Over a nontrivial ring no class of a diagram is zero; in particular a diagram with an
isolated chord is not set to zero. -/
theorem of_ne_zero [Nontrivial R] (D : Diagram (Fin p)) :
    cls R D ≠ 0 :=
  ChordAlgebra.of_ne_zero R (Fin p) D

end Module

/-! ### The product -/

section Product

variable (R : Type*) [CommRing R] (p : ℕ)

/-- The product of the classes of two diagrams is the class of the diagram on the glued lines,
the first diagram on top, and the class of the diagram without chords is the unit. -/
theorem of_mul_of (D E : Diagram (Fin p)) :
    cls R D * cls R E = cls R (stack D E) ∧ cls R (1 : Diagram (Fin p)) = 1 :=
  ⟨(map_mul _ D E).symm, map_one _⟩

/-- On one line the square of the diagram with one chord is the diagram with two chords side by
side. -/
theorem of_chord_mul_of_chord_one :
    cls R (chord (0 : Fin 1) 0) * cls R (chord (0 : Fin 1) 0) =
      cls R (ofRaw {s(((0 : Fin 1), 0), (0, 1)), s((0, 2), (0, 3))}) := by
  show ChordAlgebra.of R (Fin 1) _ * ChordAlgebra.of R (Fin 1) _ = ChordAlgebra.of R (Fin 1) _
  rw [← map_mul]
  exact congrArg _ (by decide)

/-- On two lines, the chord joining the lines times the chord on the first line: the joining
chord ends above the other chord on the first line, since the first factor is on top; the
product in the other order is another diagram, with the joining chord below. -/
theorem stack_chord_chord_two :
    stack (chord (0 : Fin 2) 1) (chord 0 0) = ofRaw {s((0, 0), (0, 1)), s((0, 2), (1, 0))} ∧
      stack (chord (0 : Fin 2) 0) (chord 0 1) = ofRaw {s((0, 0), (1, 0)), s((0, 1), (0, 2))} ∧
      stack (chord (0 : Fin 2) 1) (chord 0 0) ≠ stack (chord (0 : Fin 2) 0) (chord 0 1) := by
  decide

end Product

/-! ### The four-term relations -/

section FourTerm

variable (R : Type*) [CommRing R]

/-- On one line two chords side by side and two nested chords have the same class: the
four-term relation moves an end of a chord past the two ends of the other chord. -/
theorem of_parallel_eq_of_nested :
    cls R (ofRaw {s(((0 : Fin 1), 0), (0, 1)), s((0, 2), (0, 3))}) =
      cls R (ofRaw {s(((0 : Fin 1), 0), (0, 3)), s((0, 1), (0, 2))}) := by
  show ChordAlgebra.of R (Fin 1) _ = ChordAlgebra.of R (Fin 1) _
  have h := ChordAlgebra.of_fourTerm R (D := chord (0 : Fin 1) 0) (p := (0, 0)) (q := (0, 1))
    (by decide) (0, 2)
  rw [show fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 2) 0 =
      ofRaw {s((0, 0), (0, 3)), s((0, 1), (0, 2))} by decide,
    show fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 2) 2 =
      fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 2) 1 by decide,
    show fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 2) 3 =
      ofRaw {s((0, 0), (0, 1)), s((0, 2), (0, 3))} by decide, add_comm] at h
  exact (add_left_cancel h).symm

/-- On three lines the chord joining the first two lines commutes with the sum of the chords
from these two lines to the third: the four-term relation in commutator form. -/
theorem of_chord_mul_add_comm :
    cls R (chord (0 : Fin 3) 1) * (cls R (chord (0 : Fin 3) 2) + cls R (chord (1 : Fin 3) 2)) =
      (cls R (chord (0 : Fin 3) 2) + cls R (chord (1 : Fin 3) 2)) * cls R (chord (0 : Fin 3) 1) :=
  ChordAlgebra.of_chord_mul_add (R := R) (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide)
    (by decide) (by decide)

end FourTerm

/-! ### The grading -/

section Grading

variable (R : Type*) [CommRing R] (p : ℕ)

/-- The algebra is the direct sum of its parts `A_n(p, 0)`, spanned by the classes of the
diagrams with `n` chords. -/
theorem isInternal_degreePart : DirectSum.IsInternal (part R p) :=
  ChordAlgebra.isInternal_degreePart R (Fin p)

/-- Over a nontrivial ring the class of a diagram lies in the part of degree `n` exactly when the
diagram has `n` chords. -/
theorem of_mem_degreePart_iff [Nontrivial R] (D : Diagram (Fin p)) (n : ℕ) :
    cls R D ∈ part R p n ↔ D.chords.card = n :=
  ⟨ChordAlgebra.degree_eq_of_of_mem R (Fin p),
    fun h => h ▸ ChordAlgebra.of_mem_degreePart R (Fin p) D⟩

/-- Degrees add under products: the product of an element of degree `m` and an element of
degree `n` has degree `m + n`. -/
theorem mul_mem_degreePart {m n : ℕ} {x y : LinesAlgebra R p}
    (hx : x ∈ part R p m) (hy : y ∈ part R p n) : x * y ∈ part R p (m + n) :=
  SetLike.mul_mem_graded (A := ChordAlgebra.degreePart R (Fin p)) hx hy

/-- Each part `A_n(p, 0)` is a finitely generated module: there are finitely many diagrams with
`n` chords on `p` lines. -/
theorem finite_degreePart (n : ℕ) : Module.Finite R (part R p n) :=
  ChordAlgebra.finite_degreePart R (Fin p) n

/-- The part of degree zero consists of the scalar multiples of the unit. -/
theorem degreePart_zero :
    part R p 0 = Submodule.span R {(1 : LinesAlgebra R p)} :=
  ChordAlgebra.degreePart_zero R (Fin p)

/-- On two lines the part of degree one is spanned by the classes of the three diagrams with
one chord: the chord on the first line, the chord joining the lines and the chord on the second
line. -/
theorem degreePart_one_two :
    part R 2 1 =
      Submodule.span R {cls R (chord (0 : Fin 2) 0), cls R (chord (0 : Fin 2) 1),
        cls R (chord (1 : Fin 2) 1)} := by
  show ChordAlgebra.degreePart R (Fin 2) 1 =
    Submodule.span R {ChordAlgebra.of R (Fin 2) (chord 0 0),
      ChordAlgebra.of R (Fin 2) (chord 0 1), ChordAlgebra.of R (Fin 2) (chord 1 1)}
  rw [ChordAlgebra.degreePart_one]
  congr 1
  ext x
  simp only [Set.mem_range, Prod.exists, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, rfl⟩
    fin_cases i <;> fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl (congrArg _ (chord_comm (by decide))))
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨1, 1, rfl⟩

/-- On two lines the classes of the three diagrams with one chord are linearly independent:
there is no four-term relation in degree one. -/
theorem linearIndependent_chords_two [Nontrivial R] :
    LinearIndependent R ![cls R (chord (0 : Fin 2) 0), cls R (chord (0 : Fin 2) 1),
      cls R (chord (1 : Fin 2) 1)] := by
  have key : ∀ E : Diagram (Fin 2), E.degree = 1 → ∃ Φ : LinesAlgebra R 2 →ₗ[R] R,
      ∀ D, Φ (ChordAlgebra.of R (Fin 2) D) = if D = E then 1 else 0 := by
    intro E hE
    obtain ⟨Φ, hΦ, -⟩ := ChordAlgebra.existsUnique_linearMap R
      (fun D : Diagram (Fin 2) => if D = E then (1 : R) else 0) (by
        intro D x y r _
        have hne : ∀ k, D.fourTerm x y r k ≠ E := fun k h => by
          have h1 := degree_fourTerm D x y r k
          rw [h, hE] at h1
          have h2 : 0 < D.degree := Finset.card_pos.mpr ⟨_, ‹s(x, y) ∈ D.chords›⟩
          omega
        simp only [if_neg (hne _)])
    exact ⟨Φ, hΦ⟩
  obtain ⟨Φ₀, h₀⟩ := key (chord 0 0) (degree_chord _ _)
  obtain ⟨Φ₁, h₁⟩ := key (chord 0 1) (degree_chord _ _)
  obtain ⟨Φ₂, h₂⟩ := key (chord 1 1) (degree_chord _ _)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  change c 0 • ChordAlgebra.of R (Fin 2) (chord 0 0) +
    c 1 • ChordAlgebra.of R (Fin 2) (chord 0 1) +
    c 2 • ChordAlgebra.of R (Fin 2) (chord 1 1) = 0 at hc
  have e₀ := congrArg Φ₀ hc
  have e₁ := congrArg Φ₁ hc
  have e₂ := congrArg Φ₂ hc
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero, h₀, h₀, h₀, if_pos rfl,
    if_neg (by decide), if_neg (by decide), smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
    mul_zero, mul_zero, add_zero, add_zero] at e₀
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero, h₁, h₁, h₁,
    if_neg (by decide), if_pos rfl, if_neg (by decide), smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_one, mul_zero, mul_zero, zero_add, add_zero] at e₁
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero, h₂, h₂, h₂,
    if_neg (by decide), if_neg (by decide), if_pos rfl, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_one, mul_zero, mul_zero, zero_add, zero_add] at e₂
  intro i
  fin_cases i
  · exact e₀
  · exact e₁
  · exact e₂

end Grading

/-! ### Few lines -/

section FewLines

/-- On no lines the algebra consists of the scalars: the only diagram is the diagram without
chords. -/
theorem exists_eq_algebraMap_zero (R : Type*) [CommRing R] (x : LinesAlgebra R 0) :
    ∃ r : R, x = algebraMap R (LinesAlgebra R 0) r :=
  ChordAlgebra.exists_eq_algebraMap_of_isEmpty R x

/-- Over the rational numbers the algebra on no lines consists of the scalars. -/
theorem forall_exists_eq_algebraMap_rat_zero :
    ∀ x : LinesAlgebra ℚ 0, ∃ r : ℚ, x = algebraMap ℚ (LinesAlgebra ℚ 0) r :=
  exists_eq_algebraMap_zero ℚ

/-- On one line the class of the diagram with one chord is not a scalar. -/
theorem of_chord_ne_algebraMap (r : ℚ) :
    cls ℚ (chord (0 : Fin 1) 0) ≠ algebraMap ℚ (LinesAlgebra ℚ 1) r := by
  intro h
  have h0 := ChordAlgebra.degree_eq_zero_of_of_eq_algebraMap ℚ h
  rw [degree_chord] at h0
  exact one_ne_zero h0

/-- On one line the algebra does not consist of the scalars. -/
theorem exists_forall_ne_algebraMap_rat_one :
    ∃ x : LinesAlgebra ℚ 1, ∀ r : ℚ, x ≠ algebraMap ℚ (LinesAlgebra ℚ 1) r :=
  ⟨_, of_chord_ne_algebraMap⟩

/-- On three lines the algebra is not commutative: the chord joining the first and the last
line and the chord joining the first two lines do not commute. -/
theorem of_chord_mul_of_chord_ne :
    cls ℚ (chord (0 : Fin 3) 2) * cls ℚ (chord (0 : Fin 3) 1) ≠
      cls ℚ (chord (0 : Fin 3) 1) * cls ℚ (chord (0 : Fin 3) 2) :=
  ChordAlgebra.chord_mul_chord_ne ℚ

/-- Over the integers modulo two the algebra on no lines is finite: it consists of the two
scalars. -/
theorem finite_zmod_two_zero : Finite (LinesAlgebra (ZMod 2) 0) :=
  ChordAlgebra.finite_of_isEmpty (ZMod 2) (Fin 0)

/-- Over the integers modulo two the algebra on one line is infinite: the powers of the diagram
with one chord have different classes. -/
theorem infinite_zmod_two_one : Infinite (LinesAlgebra (ZMod 2) 1) :=
  ChordAlgebra.infinite (ZMod 2) (Fin 1)

end FewLines

/-! ### Not the completion -/

section Countable

/-- Over the rational numbers the algebra is countable: its elements are finite combinations of
diagrams, not formal sums of terms of all degrees. -/
theorem countable_rat (p : ℕ) : Countable (LinesAlgebra ℚ p) :=
  ChordAlgebra.countable ℚ (Fin p)

/-- Over the rational numbers the algebra on one line is countable. -/
theorem countable_rat_one : Countable (LinesAlgebra ℚ 1) :=
  countable_rat 1

end Countable

/-! ### The relations are imposed, and the lines are kept apart -/

section Relations

/-- On one line the algebra is commutative.  This is a consequence of the four-term relations:
the diagrams themselves do not commute under gluing, a chord below two crossing chords being
another diagram than the chord above them. -/
theorem mul_comm_rat_one (x y : LinesAlgebra ℚ 1) : x * y = y * x :=
  ChordAlgebra.mul_comm_of_unique ℚ x y

/-- On three lines the algebra is not commutative, so the chords remember the lines on which
they end: were all the end points put on one line, every two elements would commute. -/
theorem exists_mul_ne_rat_three : ∃ x y : LinesAlgebra ℚ 3, x * y ≠ y * x :=
  ⟨_, _, of_chord_mul_of_chord_ne⟩

/-- Only the four-term relations are imposed: on one line the diagram with one chord and the
diagram with two chords side by side have different classes.  Were the diagrams with an isolated
chord set to zero as well, as they are for knots without framing, both classes would be zero. -/
theorem of_chord_ne_of_parallel :
    cls ℚ (chord (0 : Fin 1) 0) ≠
      cls ℚ (ofRaw {s(((0 : Fin 1), 0), (0, 1)), s((0, 2), (0, 3))}) := by
  intro h
  have h1 : cls ℚ (ofRaw {s(((0 : Fin 1), 0), (0, 1)), s((0, 2), (0, 3))}) ∈ part ℚ 1 1 :=
    h ▸ (of_mem_degreePart_iff ℚ 1 _ 1).mpr (degree_chord _ _)
  exact absurd ((of_mem_degreePart_iff ℚ 1 _ 1).mp h1) (by decide)

end Relations

end LinesAlgebraSanity

end StrandChord
