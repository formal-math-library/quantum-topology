/-
Tests for the algebra of chord diagrams on `n` strands.
-/
import Canon.StrandChord.StringAlgebra
import Canon.StrandChord.Algebra.Sanity
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.StrandChord.BraidWeight
import Canon.Lemmas.StrandChord.FourTerm

/-!
# Tests for the algebra `P_n` of chord diagrams on `n` strands

* Formal sums: a power series over the algebra of chord diagrams lies in `P_n` exactly when its
  term of degree `d` is a combination of diagrams with `d` chords; every such sequence of terms
  is the sequence of terms of exactly one element, and the terms of a product are the sums of the
  products of terms.
* Stacking: the class of a diagram is an element with one term, the classes multiply by
  stacking, the first factor above the second, and the empty diagram is the unit.
* Elements and power series that are not elements: the sum of all powers of the chord on one
  strand, a chord on two strands in degree one; a chord in degree zero, the empty diagram in
  degree one.
* The algebra: on no strands it consists of the scalars and is countable over the rational
  numbers; on one strand it is not countable; on three strands it is not commutative, and the
  four-term relation holds in commutator form; over a field it is a local ring, an element being
  invertible exactly when its term of degree zero is not zero.
* `P_n` is the completed algebra `StrandChord.CompletedChordAlgebra` on the strands `Fin n`.
* Diagrams as elements of `P_n`: the product of two diagrams is the first stacked above the
  second, with the value of the product of two chords in `P_3` in both orders; two chords of
  `P_3` that do not commute; the four-term relation in commutator form; in `P_1` the geometric
  series of the chord is the inverse of `1 - θ`.
-/

namespace StrandChord

namespace StringChordAlgebraSanity

open Diagram PowerSeries

/-! ### Formal sums -/

section FormalSums

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The algebra `P_n` is the completed algebra of chord diagrams on the strands `0, …, n - 1`. -/
theorem coe_eq_completedChordAlgebra :
    (StringChordAlgebra R n : Type _) = CompletedChordAlgebra R (Fin n) :=
  rfl

/-- A formal sum `∑ x_d` of elements of the algebra of chord diagrams on `n` strands is an
element of `P_n` exactly when every `x_d` is a combination of classes of diagrams with `d`
chords. -/
theorem mk_mem_iff (x : ℕ → ChordAlgebra R (Fin n)) :
    PowerSeries.mk x ∈ StringChordAlgebra R n ↔
      ∀ d, x d ∈ Submodule.span R (ChordAlgebra.of R (Fin n) '' {D | D.degree = d}) := by
  refine GradedCompletion.mem_iff.trans (forall_congr' fun d => ?_)
  rw [coeff_mk]
  rfl

/-- Every sequence of terms, the `d`-th a combination of diagrams with `d` chords, is the
sequence of terms of exactly one element of `P_n`: infinitely many terms may be different from
zero. -/
theorem existsUnique_coeff_eq (x : ∀ d, ChordAlgebra.degreePart R (Fin n) d) :
    ∃! f : PowerSeries (ChordAlgebra R (Fin n)),
      f ∈ StringChordAlgebra R n ∧ ∀ d, coeff d f = x d := by
  refine ⟨PowerSeries.mk fun d => (x d : ChordAlgebra R (Fin n)), ⟨fun d => ?_, fun d => ?_⟩,
    fun g hg => ?_⟩
  · rw [coeff_mk]
    exact (x d).2
  · rw [coeff_mk]
  · ext d
    rw [hg.2 d, coeff_mk]

/-- The term of degree `d` of a product in `P_n` is the sum of the products of the terms of
degrees `i` and `j` with `i + j = d`. -/
theorem coeff_mul_eq (f g : StringChordAlgebra R n) (d : ℕ) :
    coeff d ((f * g : StringChordAlgebra R n) : PowerSeries (ChordAlgebra R (Fin n))) =
      ∑ p ∈ Finset.antidiagonal d,
        coeff p.1 (f : PowerSeries (ChordAlgebra R (Fin n))) *
          coeff p.2 (g : PowerSeries (ChordAlgebra R (Fin n))) :=
  coeff_mul d _ _

end FormalSums

/-! ### Stacking -/

section Stacking

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The class of a diagram with `d` chords, put in degree `d`, is an element of `P_n`. -/
theorem monomial_of_mem (D : Diagram (Fin n)) :
    monomial D.degree (ChordAlgebra.of R (Fin n) D) ∈ StringChordAlgebra R n := by
  intro d
  rw [coeff_monomial]
  split_ifs with h
  · rw [h]
    exact ChordAlgebra.of_mem_degreePart R (Fin n) D
  · exact Submodule.zero_mem _

/-- The product of the classes of two diagrams is the class of the first diagram stacked above
the second. -/
theorem monomial_of_mul_monomial_of (D E : Diagram (Fin n)) :
    monomial D.degree (ChordAlgebra.of R (Fin n) D) *
        monomial E.degree (ChordAlgebra.of R (Fin n) E) =
      monomial (stack D E).degree (ChordAlgebra.of R (Fin n) (stack D E)) := by
  rw [monomial_mul_monomial, ← map_mul, ← degree_mul]
  rfl

/-- The class of the diagram without chords, in degree zero, is the unit. -/
theorem monomial_of_one :
    monomial (1 : Diagram (Fin n)).degree (ChordAlgebra.of R (Fin n) 1) = 1 := by
  rw [degree_one, map_one, monomial_zero_eq_C_apply, map_one]

/-- In a stack the first diagram is the upper one: on three strands, the chord joining the first
two strands stacked above the chord joining the last two strands has its end point on the middle
strand above that of the other chord; it is not the stack in the other order. -/
theorem stack_chord_chord :
    stack (chord (0 : Fin 3) 1) (chord 1 2) = ofRaw {s((0, 0), (1, 1)), s((1, 0), (2, 0))} ∧
      stack (chord (0 : Fin 3) 1) (chord 1 2) ≠ stack (chord 1 2) (chord 0 1) := by
  decide

end Stacking

/-! ### Elements -/

section Elements

/-- The powers of the chord on one strand are not zero. -/
theorem of_chord_pow_ne_zero (d : ℕ) : ChordAlgebra.of ℚ (Fin 1) (chord 0 0) ^ d ≠ 0 := by
  rw [← map_pow]
  exact ChordAlgebra.of_ne_zero ℚ (Fin 1) _

/-- The sum of all the powers of the chord on one strand is an element of `P_1`; by the test
before none of its terms is zero, so it is not a finite combination of diagrams. -/
theorem mk_of_chord_pow_mem :
    PowerSeries.mk (fun d => ChordAlgebra.of ℚ (Fin 1) (chord 0 0) ^ d) ∈
      StringChordAlgebra ℚ 1 := by
  intro d
  rw [coeff_mk]
  have h := SetLike.pow_mem_graded d (ChordAlgebra.of_chord_mem_degreePart ℚ (0 : Fin 1) 0)
  rwa [smul_eq_mul, mul_one] at h

/-- The chord joining two strands, in degree one, is an element of `P_2`. -/
theorem monomial_of_chord_mem :
    monomial 1 (ChordAlgebra.of ℚ (Fin 2) (chord 0 1)) ∈ StringChordAlgebra ℚ 2 := by
  intro d
  rw [coeff_monomial]
  split_ifs with h
  · rw [h]
    exact ChordAlgebra.of_chord_mem_degreePart ℚ (0 : Fin 2) 1
  · exact Submodule.zero_mem _

/-- A chord in degree zero is not an element of `P_1`: a term of degree zero has no chords. -/
theorem C_of_chord_notMem :
    C (ChordAlgebra.of ℚ (Fin 1) (chord 0 0)) ∉ StringChordAlgebra ℚ 1 := by
  intro h
  have h0 := h 0
  rw [coeff_C, if_pos rfl] at h0
  exact absurd (ChordAlgebra.degree_eq_of_of_mem ℚ (Fin 1) h0) (by decide)

/-- The diagram without chords in degree one is not an element of `P_1`: a term of degree one
has one chord. -/
theorem monomial_one_notMem :
    monomial 1 (ChordAlgebra.of ℚ (Fin 1) 1) ∉ StringChordAlgebra ℚ 1 := by
  intro h
  have h1 := h 1
  rw [coeff_monomial, if_pos rfl] at h1
  exact absurd (ChordAlgebra.degree_eq_of_of_mem ℚ (Fin 1) h1) (by decide)

end Elements

/-! ### The algebra -/

section Algebra

/-- On no strands `P_0` consists of the scalars. -/
theorem exists_eq_algebraMap_zero (R : Type*) [CommRing R] (x : StringChordAlgebra R 0) :
    ∃ r : R, x = algebraMap R (StringChordAlgebra R 0) r :=
  CompletedChordAlgebra.exists_eq_algebraMap_of_isEmpty R x

/-- Over the rational numbers `P_0` is countable. -/
theorem countable_zero : Countable (StringChordAlgebra ℚ 0) :=
  CompletedChordAlgebra.countable_fin_zero

/-- Over the rational numbers `P_1` is not countable. -/
theorem not_countable_one : ¬ Countable (StringChordAlgebra ℚ 1) :=
  CompletedChordAlgebra.not_countable_fin_one

/-- The algebra `P_3` is not commutative: the chord joining the first two strands and the chord
joining the first and the last strand do not commute. -/
theorem monomial_of_chord_mul_ne :
    monomial 1 (ChordAlgebra.of ℚ (Fin 3) (chord 0 2)) *
        monomial 1 (ChordAlgebra.of ℚ (Fin 3) (chord 0 1)) ≠
      monomial 1 (ChordAlgebra.of ℚ (Fin 3) (chord 0 1)) *
        monomial 1 (ChordAlgebra.of ℚ (Fin 3) (chord 0 2)) := by
  rw [monomial_mul_monomial, monomial_mul_monomial]
  intro h
  have h2 := congrArg (coeff 2) h
  rw [coeff_monomial, coeff_monomial, if_pos rfl] at h2
  exact ChordAlgebra.chord_mul_chord_ne ℚ h2

/-- The four-term relation in `P_3`, in commutator form: the chord joining the last two strands
commutes with the sum of the two chords that start on the first strand. -/
theorem monomial_of_chord_mul_add_comm (R : Type*) [CommRing R] :
    monomial 1 (ChordAlgebra.of R (Fin 3) (chord 1 2)) *
        (monomial 1 (ChordAlgebra.of R (Fin 3) (chord 0 1)) +
          monomial 1 (ChordAlgebra.of R (Fin 3) (chord 0 2))) =
      (monomial 1 (ChordAlgebra.of R (Fin 3) (chord 0 1)) +
          monomial 1 (ChordAlgebra.of R (Fin 3) (chord 0 2))) *
        monomial 1 (ChordAlgebra.of R (Fin 3) (chord 1 2)) := by
  rw [← map_add, monomial_mul_monomial, monomial_mul_monomial, ChordAlgebra.chord_mul_add_comm]

/-- Over a field an element of `P_n` is invertible exactly when its term of degree zero is not
zero. -/
theorem isUnit_iff_coeff_zero_ne_zero (K : Type*) [Field K] (n : ℕ)
    (x : StringChordAlgebra K n) :
    IsUnit x ↔ coeff 0 (x : PowerSeries (ChordAlgebra K (Fin n))) ≠ 0 :=
  CompletedChordAlgebra.isUnit_iff_component_zero_ne_zero K x

/-- Over a field `P_n` is a local ring. -/
theorem isLocalRing (K : Type*) [Field K] (n : ℕ) : IsLocalRing (StringChordAlgebra K n) :=
  CompletedChordAlgebra.isLocalRing_of_field K

end Algebra

/-! ### Diagrams as elements -/

section Diagrams

/-- The class of a chord diagram on `n` strands as an element of `P_n`: the formal sum whose
only term is the class of the diagram, in the degree given by its number of chords. -/
noncomputable def ofDiagram (R : Type*) [CommRing R] (n : ℕ) (D : Diagram (Fin n)) :
    StringChordAlgebra R n :=
  ⟨monomial D.degree (ChordAlgebra.of R (Fin n) D), monomial_of_mem R n D⟩

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The product in `P_n` of the classes of two diagrams `D₁` and `D₂` is the class of the
diagram `D₁` stacked above `D₂`, and the class of the diagram without chords is the unit. -/
theorem ofDiagram_mul_ofDiagram (D₁ D₂ : Diagram (Fin n)) :
    (ofDiagram R n D₁ * ofDiagram R n D₂ : StringChordAlgebra R n) =
        ofDiagram R n (stack D₁ D₂) ∧
      (ofDiagram R n 1 : StringChordAlgebra R n) = 1 := by
  constructor
  · exact Subtype.ext (monomial_of_mul_monomial_of R n D₁ D₂)
  · exact Subtype.ext (monomial_of_one R n)

/-- Value. In `P_3` the chord joining the first two strands times the chord joining the last two
strands is the diagram with these two chords in which, on the middle strand, the end point of
the first chord lies above that of the second: the first factor of a product is the upper
diagram.  The product in the other order is the diagram with the end points on the middle strand
exchanged. -/
theorem ofDiagram_chord_mul_ofDiagram_chord :
    (ofDiagram R 3 (chord 0 1) * ofDiagram R 3 (chord 1 2) : StringChordAlgebra R 3) =
        ofDiagram R 3 (ofRaw {s((0, 0), (1, 1)), s((1, 0), (2, 0))}) ∧
      (ofDiagram R 3 (chord 1 2) * ofDiagram R 3 (chord 0 1) : StringChordAlgebra R 3) =
        ofDiagram R 3 (ofRaw {s((0, 0), (1, 0)), s((1, 1), (2, 0))}) := by
  rw [(ofDiagram_mul_ofDiagram R 3 _ _).1, (ofDiagram_mul_ofDiagram R 3 _ _).1,
    show stack (chord (0 : Fin 3) 1) (chord 1 2) =
      ofRaw {s((0, 0), (1, 1)), s((1, 0), (2, 0))} by decide,
    show stack (chord (1 : Fin 3) 2) (chord 0 1) =
      ofRaw {s((0, 0), (1, 0)), s((1, 1), (2, 0))} by decide]
  exact ⟨rfl, rfl⟩

/-- Non-example. The algebra `P_3` is not commutative: over the rational numbers the chord
joining the first two strands and the chord joining the first and the last strand do not
commute, so a product is not the product in the other order. -/
theorem ofDiagram_chord_mul_ne :
    (ofDiagram ℚ 3 (chord 0 2) * ofDiagram ℚ 3 (chord 0 1) : StringChordAlgebra ℚ 3) ≠
      ofDiagram ℚ 3 (chord 0 1) * ofDiagram ℚ 3 (chord 0 2) := fun h =>
  monomial_of_chord_mul_ne (congrArg Subtype.val h)

/-- Value. The four-term relation in `P_3`, in commutator form: the chord joining the last two
strands commutes with the sum of the two chords that start on the first strand. -/
theorem ofDiagram_chord_mul_add_comm :
    (ofDiagram R 3 (chord 1 2) * (ofDiagram R 3 (chord 0 1) + ofDiagram R 3 (chord 0 2)) :
        StringChordAlgebra R 3) =
      (ofDiagram R 3 (chord 0 1) + ofDiagram R 3 (chord 0 2)) * ofDiagram R 3 (chord 1 2) :=
  Subtype.ext (monomial_of_chord_mul_add_comm R)

/-- Value. An infinite sum in `P_1`: the geometric series `1 + θ + θ² + ⋯` of the chord `θ` on
one strand is an element, and it is the inverse of `1 - θ`. -/
theorem one_sub_ofDiagram_chord_mul_mk :
    ((1 - ofDiagram ℚ 1 (chord 0 0)) *
        ⟨PowerSeries.mk fun d => ChordAlgebra.of ℚ (Fin 1) (chord 0 0) ^ d,
          mk_of_chord_pow_mem⟩ : StringChordAlgebra ℚ 1) = 1 := by
  apply Subtype.ext
  show (1 - monomial (chord (0 : Fin 1) 0).degree (ChordAlgebra.of ℚ (Fin 1) (chord 0 0))) *
      PowerSeries.mk (fun d => ChordAlgebra.of ℚ (Fin 1) (chord 0 0) ^ d) = 1
  ext d
  rw [degree_chord, sub_mul, one_mul, map_sub, coeff_mk, coeff_one]
  rcases d with _ | d
  · rw [show (monomial 1 (ChordAlgebra.of ℚ (Fin 1) (chord 0 0)) : PowerSeries _) =
        X * C (ChordAlgebra.of ℚ (Fin 1) (chord 0 0)) from ?_]
    · rw [mul_assoc, coeff_zero_X_mul, pow_zero, sub_zero, if_pos rfl]
    · rw [← PowerSeries.monomial_zero_eq_C_apply, X_eq, monomial_mul_monomial, one_mul]
  · rw [show (monomial 1 (ChordAlgebra.of ℚ (Fin 1) (chord 0 0)) : PowerSeries _) =
        X * C (ChordAlgebra.of ℚ (Fin 1) (chord 0 0)) from ?_]
    · rw [mul_assoc, coeff_succ_X_mul, coeff_C_mul, coeff_mk, if_neg (Nat.succ_ne_zero d),
        pow_succ', sub_self]
    · rw [← PowerSeries.monomial_zero_eq_C_apply, X_eq, monomial_mul_monomial, one_mul]

end Diagrams

end StringChordAlgebraSanity

end StrandChord
