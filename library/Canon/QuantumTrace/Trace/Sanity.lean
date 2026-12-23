/-
Tests for the quantum trace of Bonahon and Wong.
-/
import Canon.QuantumTrace.Trace
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Skein.GluingFinite
import Canon.Lemmas.Skein.TangleAlgebra
import Canon.Lemmas.Skein.TangleSkeinHom
import Canon.Lemmas.Surface.EdgeForm
import Canon.Lemmas.QuantumTrace.GluingHom
import Canon.Lemmas.QuantumTrace.SelfFaceArc
import Canon.Lemmas.QuantumTrace.SquareArc
import Canon.Lemmas.QuantumTrace.TriangleArc
import Canon.Lemmas.Surface.IdealRealization.MirroredSmooth
import Canon.QuantumTrace.Gluing.Sanity
import Canon.Lemmas.Skein.TangleStates
import Canon.Skein.TangleGluing.Sanity
import Canon.Skein.VerticalArc.Sanity
import Canon.Surface.IdealTriangulation.Smooth.Sanity
import Mathlib.Tactic.FinCases

/-!
# Tests for the quantum trace

The values that the Elementary Cases prescribe are computed: the scalars of an arc returning to
its side, with the relations `-A ^ 2` and `-A ^ 3` between them that the skein relations force,
and the Weyl ordered monomials of an arc turning around a corner, written in the generators of
the triangle algebra as in the sources.  Arcs of the ideal triangle with these values are
exhibited, a quantum trace takes the values on them, and a family that sends every tangle to `1`
is not a quantum trace.  Over the complex numbers, at a non-zero complex number `ω`, these are
the values of the sources: `0`, `-ω⁻⁵`, `ω⁻¹` on the returning arcs and `ω⁻¹ Z₁ Z₂` on the arc
around a corner with states `+`, `+`.

The order of the product is tested on two arcs around consecutive corners of the ideal triangle,
one above the other: a quantum trace sends their union to the product of the two values with
the value of the lower arc on the left, which is `w [Z₀ Z₁² Z₂]` for one order of the heights
and `w⁻¹ [Z₀ Z₁² Z₂]` for the other.  The order of the sides is tested against the orientation:
for the opposite orientation of the ideal triangle its mirror image is the smooth triangulation,
and a quantum trace gives the same arc around a corner the value with the roles of its two end
points exchanged, so that an arc killed for one orientation is not killed for the other.

The conventions are tested against each other: when an arc returning to a side of a triangle is
pushed across another side into a triangle glued there, the State Sum Property, the Elementary
Cases for the pieces and the order of the product give a sum of products of the prescribed
values, and this sum is the value that the Elementary Cases prescribe for the arc itself, for
all states; with the products in the other order it is not, unless `w⁸ = 1`.
The values of two arcs around consecutive corners satisfy the identity that the skein relation
would give if the two crossed, for `A = w⁻²` and all states, and not for `A = w²` unless
`w⁴ = 1`.  The value of an arc around a corner is also the sum that the same comparison gives
when the arc is pushed across the third side, for all states, and it is not with the two states
of the returning arc in the other order, unless `w⁴ = -1`.

The sums of the State Sum Property are computed: they are always sums over a finite set of
compatible states; for the arc across a strip cut along its middle line the sum runs over the
states of the middle point, two terms for the states `+` and `-`, and likewise when the strip
is glued from the disjoint union of two strips, a gluing of one surface to itself; for the
empty tangle the sum has one term, along every gluing of triangulated surfaces.  The State Sum
Property of a gluing of two surfaces, an identity in the tensor product of the Chekhov–Fock
algebras of the two pieces, is the same identity read in the tensor product of their balanced
algebras, which is contained in it.

Over the square cut by a diagonal the two properties work together.  For the arc that enters
through a side of one triangle, crosses the diagonal and leaves through a side of the other
triangle, the stated tangles of the two triangles that glue to it are found: the two arcs
around a corner, with a common state at the diagonal.  So the State Sum Property and the
Elementary Cases give the value of every quantum trace on this arc: the Weyl ordered monomial
`[Z₀⁻¹ Z₁ ^ ε₁ Z₃ ^ ε₂]`, plus `[Z₀ Z₁ Z₃]` when both states are `+`.  An arc of the square
that turns around a corner of one triangle without meeting the diagonal has one compatible
pair, itself and the empty tangle, and so the value that the Elementary Cases give in that
triangle.

The family of a quantum trace has members for the surfaces that are not connected.  The
disjoint union of two triangles is such a surface, and it becomes the square when a side of one
triangle is glued to a side of the other.  The State Sum Property of this gluing of a surface to
itself gives the value of every quantum trace on an arc around a corner of one of the two
disjoint triangles: the value that the Elementary Cases prescribe in a single triangle.  In the
other direction, the members of a quantum trace for the connected surfaces have the State Sum
Property and the Elementary Cases among connected surfaces, the form that the sources give
them.
-/

namespace Skein.QuantumTraceSanity

open scoped Manifold ContDiff
open IsQuantumTrace

/-! ### The scalars of a returning arc -/

/-- An arc that returns to its side with the same state at both ends has value `0`. -/
theorem returnValue_self {R : Type*} [CommRing R] (w : Rˣ) (ε : ℤˣ) : returnValue w ε ε = 0 :=
  if_pos rfl

/-- A returning arc with state `+` at its higher end and `-` at its lower end has value
`-w⁻⁵`. -/
theorem returnValue_pos_neg {R : Type*} [CommRing R] (w : Rˣ) :
    returnValue w 1 (-1) = -((w⁻¹ ^ 5 : Rˣ) : R) := by
  rw [returnValue, if_neg (by decide), if_pos rfl]

/-- A returning arc with state `-` at its higher end and `+` at its lower end has value `w⁻¹`. -/
theorem returnValue_neg_pos {R : Type*} [CommRing R] (w : Rˣ) :
    returnValue w (-1) 1 = ((w⁻¹ : Rˣ) : R) := by
  rw [returnValue, if_neg (by decide), if_neg (by decide)]

/-- The two non-zero values of a returning arc differ by the factor `-A ^ 2`, where `A = w⁻²`
is the skein parameter. -/
theorem returnValue_pos_neg_eq_mul {R : Type*} [CommRing R] (w : Rˣ) :
    returnValue w 1 (-1) = -((w⁻¹ ^ 2 : Rˣ) : R) ^ 2 * returnValue w (-1) 1 := by
  rw [returnValue_pos_neg, returnValue_neg_pos]
  push_cast
  ring

/-- The product of the two non-zero values of a returning arc is `-A ^ 3`, where `A = w⁻²`: the
factor by which a twist of the framing multiplies a skein. -/
theorem returnValue_neg_pos_mul_pos_neg {R : Type*} [CommRing R] (w : Rˣ) :
    returnValue w (-1) 1 * returnValue w 1 (-1) = -((w⁻¹ ^ 2 : Rˣ) : R) ^ 3 := by
  rw [returnValue_pos_neg, returnValue_neg_pos]
  push_cast
  ring

/-- At `w = 1` the values of a returning arc are the entries `0, -1, 1, 0` of a rotation by a
quarter of a turn. -/
theorem returnValue_one {R : Type*} [CommRing R] :
    returnValue (1 : Rˣ) 1 (-1) = (-1 : R) ∧ returnValue (1 : Rˣ) (-1) 1 = (1 : R) := by
  rw [returnValue_pos_neg, returnValue_neg_pos]
  simp

/-- The value of a returning arc with two different states is a unit, so it is not zero over a
nontrivial ring. -/
theorem isUnit_returnValue {R : Type*} [CommRing R] (w : Rˣ) {ε₁ ε₂ : ℤˣ} (h : ε₁ ≠ ε₂) :
    IsUnit (returnValue w ε₁ ε₂) := by
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl
  · exact absurd rfl h
  · rw [returnValue_pos_neg]
    exact (w⁻¹ ^ 5).isUnit.neg
  · rw [returnValue_neg_pos]
    exact w⁻¹.isUnit
  · exact absurd rfl h

/-! ### The monomials of an arc around a corner -/

/-- In a single triangle with three different edges, the edge form of the sides `k + 1` and `k`
is `1`. -/
theorem edgeForm_corner {F E : Type*} [Fintype F] [Subsingleton F] (side : F → Fin 3 → E) (f : F)
    (hside : Function.Injective (side f)) (k : Fin 3) (m n : ℤ) :
    open Classical in
    Surface.edgeForm side (Pi.single (side f (k + 1)) m) (Pi.single (side f k) n) = m * n := by
  classical
  rw [Surface.edgeForm_apply, Fintype.sum_subsingleton _ f, Fin.sum_univ_three]
  fin_cases k <;> simp [hside.eq_iff]

/-- The generators of the two sides of a corner: `Z₁ Z₂ = w² Z₂ Z₁`, where `Z₁` is the generator
of the side `k + 1` and `Z₂` that of the side `k`, which follows it clockwise. -/
theorem gen_mul_gen_corner {F E : Type*} [Fintype F] [Subsingleton F] {R : Type*} [CommRing R]
    (w : Rˣ) (side : F → Fin 3 → E) (f : F) (hside : Function.Injective (side f)) (k : Fin 3) :
    open Classical in
    (ChekhovFock.gen w side (side f (k + 1)) : ChekhovFock R w side) *
        ChekhovFock.gen w side (side f k) =
      ((w ^ 2 : Rˣ) : R) • ((ChekhovFock.gen w side (side f k) : ChekhovFock R w side) *
        ChekhovFock.gen w side (side f (k + 1))) := by
  classical
  rw [ChekhovFock.gen_mul_gen, edgeForm_corner side f hside k 1 1]
  norm_num

/-- An arc around a corner with states `-` and `+` has value `0`. -/
theorem cornerValue_neg_pos {F E : Type*} [Fintype F] {R : Type*} [CommRing R] (w : Rˣ)
    (side : F → Fin 3 → E) (f : F) (k : Fin 3) :
    cornerValue (R := R) w side f k (-1) 1 = 0 :=
  if_pos ⟨rfl, rfl⟩

/-- The value of an arc around a corner in the generators: for states other than `(-, +)` it is
`w ^ (-ε₁ ε₂) Z₁ ^ ε₁ Z₂ ^ ε₂`, where `Z₁` is the generator of the side `k + 1`, at which the
state is `ε₁`, and `Z₂` that of the side `k`. -/
theorem cornerValue_eq_smul {F E : Type*} [Fintype F] [Subsingleton F] {R : Type*} [CommRing R]
    (w : Rˣ) (side : F → Fin 3 → E) (f : F) (hside : Function.Injective (side f)) (k : Fin 3)
    (ε₁ ε₂ : ℤˣ) (h : ¬ (ε₁ = -1 ∧ ε₂ = 1)) :
    open Classical in
    cornerValue w side f k ε₁ ε₂ =
      ((w ^ (-((ε₁ : ℤ) * (ε₂ : ℤ))) : Rˣ) : R) •
        (((ChekhovFock.gen w side (side f (k + 1)) ^ (ε₁ : ℤ) : (ChekhovFock R w side)ˣ) :
            ChekhovFock R w side) *
          ((ChekhovFock.gen w side (side f k) ^ (ε₂ : ℤ) : (ChekhovFock R w side)ˣ) :
            ChekhovFock R w side)) := by
  classical
  rw [cornerValue, if_neg h, ChekhovFock.monomial_single_add_single,
    edgeForm_corner side f hside k 1 1]
  norm_num

/-- The same value with the generators in the other order: `w ^ (ε₁ ε₂) Z₂ ^ ε₂ Z₁ ^ ε₁`. -/
theorem cornerValue_eq_smul' {F E : Type*} [Fintype F] [Subsingleton F] {R : Type*} [CommRing R]
    (w : Rˣ) (side : F → Fin 3 → E) (f : F) (hside : Function.Injective (side f)) (k : Fin 3)
    (ε₁ ε₂ : ℤˣ) (h : ¬ (ε₁ = -1 ∧ ε₂ = 1)) :
    open Classical in
    cornerValue w side f k ε₁ ε₂ =
      ((w ^ ((ε₁ : ℤ) * (ε₂ : ℤ)) : Rˣ) : R) •
        (((ChekhovFock.gen w side (side f k) ^ (ε₂ : ℤ) : (ChekhovFock R w side)ˣ) :
            ChekhovFock R w side) *
          ((ChekhovFock.gen w side (side f (k + 1)) ^ (ε₁ : ℤ) : (ChekhovFock R w side)ˣ) :
            ChekhovFock R w side)) := by
  classical
  have hform : Surface.edgeForm side (Pi.single (side f k) 1) (Pi.single (side f (k + 1)) 1)
      = -1 := by
    rw [Surface.edgeForm_antisymm, edgeForm_corner side f hside k 1 1]
    norm_num
  rw [cornerValue, if_neg h, add_comm, ChekhovFock.monomial_single_add_single, hform]
  norm_num [mul_comm]

/-- With states `+` and `+` the value is `[Z₁ Z₂] = w⁻¹ Z₁ Z₂`. -/
theorem cornerValue_pos_pos {F E : Type*} [Fintype F] [Subsingleton F] {R : Type*} [CommRing R]
    (w : Rˣ) (side : F → Fin 3 → E) (f : F) (hside : Function.Injective (side f)) (k : Fin 3) :
    open Classical in
    cornerValue w side f k 1 1 =
      ((w⁻¹ : Rˣ) : R) • ((ChekhovFock.gen w side (side f (k + 1)) : ChekhovFock R w side) *
        ChekhovFock.gen w side (side f k)) := by
  classical
  rw [cornerValue_eq_smul w side f hside k 1 1 (by decide)]
  norm_num

/-- With states `+` and `+` the value is also `w Z₂ Z₁`. -/
theorem cornerValue_pos_pos' {F E : Type*} [Fintype F] [Subsingleton F] {R : Type*} [CommRing R]
    (w : Rˣ) (side : F → Fin 3 → E) (f : F) (hside : Function.Injective (side f)) (k : Fin 3) :
    open Classical in
    cornerValue w side f k 1 1 =
      (w : R) • ((ChekhovFock.gen w side (side f k) : ChekhovFock R w side) *
        ChekhovFock.gen w side (side f (k + 1))) := by
  classical
  rw [cornerValue_eq_smul' w side f hside k 1 1 (by decide)]
  norm_num

/-- With states `+` and `-` the value is `[Z₁ Z₂⁻¹] = w Z₁ Z₂⁻¹`. -/
theorem cornerValue_pos_neg {F E : Type*} [Fintype F] [Subsingleton F] {R : Type*} [CommRing R]
    (w : Rˣ) (side : F → Fin 3 → E) (f : F) (hside : Function.Injective (side f)) (k : Fin 3) :
    open Classical in
    cornerValue w side f k 1 (-1) =
      (w : R) • ((ChekhovFock.gen w side (side f (k + 1)) : ChekhovFock R w side) *
        ((ChekhovFock.gen w side (side f k))⁻¹ : (ChekhovFock R w side)ˣ)) := by
  classical
  rw [cornerValue_eq_smul w side f hside k 1 (-1) (by decide)]
  norm_num

/-- Over a nontrivial ring the value of an arc around a corner is not zero, unless the states
are `-` and `+`. -/
theorem cornerValue_ne_zero {F E : Type*} [Fintype F] {R : Type*} [CommRing R] [Nontrivial R]
    (w : Rˣ) (side : F → Fin 3 → E) (f : F) (k : Fin 3) (ε₁ ε₂ : ℤˣ)
    (h : ¬ (ε₁ = -1 ∧ ε₂ = 1)) : cornerValue (R := R) w side f k ε₁ ε₂ ≠ 0 := by
  rw [cornerValue, if_neg h]
  exact ChekhovFock.monomial_ne_zero w side _

/-- The values of an arc around a corner lie in the balanced Chekhov–Fock algebra: the exponents
of the three sides of the triangle add up to `ε₁ + ε₂`, which is even. -/
theorem cornerValue_mem_balanced {F E : Type*} [Fintype F] [Subsingleton F] {R : Type*}
    [CommRing R] (w : Rˣ) (side : F → Fin 3 → E) (f : F) (hside : Function.Injective (side f))
    (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    cornerValue (R := R) w side f k ε₁ ε₂ ∈ ChekhovFock.balanced w side := by
  classical
  rw [cornerValue]
  split_ifs with h
  · exact zero_mem _
  · refine ChekhovFock.monomial_mem_balanced w side fun f' => ?_
    obtain rfl := Subsingleton.elim f f'
    rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or ε₂ with rfl | rfl <;>
      fin_cases k <;> simp [hside.eq_iff]

/-! ### The Elementary Cases agree with the State Sum Property -/

section Consistency

variable {F E : Type*} [Fintype F] [Subsingleton F] {R : Type*} [CommRing R]

/-- In a single triangle with three different edges, the edge form on the exponents carried by
the sides `k + 1` and `k`. -/
theorem edgeForm_corner_add (side : F → Fin 3 → E) (f : F)
    (hside : Function.Injective (side f)) (k : Fin 3) (a b c d : ℤ) :
    open Classical in
    Surface.edgeForm side (Pi.single (side f (k + 1)) a + Pi.single (side f k) b)
      (Pi.single (side f (k + 1)) c + Pi.single (side f k) d) = a * d - b * c := by
  classical
  rw [Surface.edgeForm_apply, Fintype.sum_subsingleton _ f, Fin.sum_univ_three]
  fin_cases k <;> simp [hside.eq_iff]

/-- The product of the values of two arcs around the same corner, neither with states
`(-, +)`: the monomial whose exponents are the sums of the states, with the power of `w` given by
the edge form. -/
theorem cornerValue_mul_cornerValue (w : Rˣ) (side : F → Fin 3 → E) (f : F)
    (hside : Function.Injective (side f)) (k : Fin 3) {ε₁ ε₂ s₁ s₂ : ℤˣ}
    (h₁ : ¬ (ε₁ = -1 ∧ s₁ = 1)) (h₂ : ¬ (ε₂ = -1 ∧ s₂ = 1)) :
    open Classical in
    cornerValue (R := R) w side f k ε₂ s₂ * cornerValue w side f k ε₁ s₁ =
      ((w ^ ((ε₂ : ℤ) * s₁ - s₂ * ε₁) : Rˣ) : R) •
        ChekhovFock.monomial w side (Pi.single (side f (k + 1)) ((ε₂ : ℤ) + ε₁) +
          Pi.single (side f k) ((s₂ : ℤ) + s₁)) := by
  classical
  rw [cornerValue, if_neg h₂, cornerValue, if_neg h₁, ChekhovFock.monomial_mul_monomial,
    edgeForm_corner_add side f hside]
  congr 2
  rw [Pi.single_add, Pi.single_add]
  abel

/-- **The Elementary Cases agree with the State Sum Property and with the order of the
product.**  Let a vertical arc return to the side `k + 1` of a triangle, its end point with
state `ε₁` being the higher one and the first one along the side, as in the Elementary Cases.
Pushed across the side `k` into a triangle glued there, it is cut into two arcs around the
corner, from the side `k + 1` with states `ε₁` and `ε₂` to the side `k`, the first above the
second, and into an arc of the other triangle that returns to the glued side, again with its
higher end point first.  The State Sum Property, with the value of the lower arc on the left
(`tr_stack_corner`), then gives the sum over the states `s₁`, `s₂` at the glued side of
`returnValue w s₁ s₂` times `cornerValue ε₂ s₂ * cornerValue ε₁ s₁`, and the Elementary Cases
give `returnValue w ε₁ ε₂` for the arc itself.  The two agree for all states. -/
theorem sum_returnValue_smul_cornerValue_mul (w : Rˣ) (side : F → Fin 3 → E) (f : F)
    (hside : Function.Injective (side f)) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∑ s₁ : ℤˣ, ∑ s₂ : ℤˣ, returnValue w s₁ s₂ •
        (cornerValue w side f k ε₂ s₂ * cornerValue w side f k ε₁ s₁) =
      algebraMap R (ChekhovFock R w side) (returnValue w ε₁ ε₂) := by
  classical
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [hu, Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    returnValue_self, returnValue_self, zero_smul, zero_smul, zero_add, add_zero,
    returnValue_pos_neg, returnValue_neg_pos]
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl
  · rw [cornerValue_mul_cornerValue w side f hside k (by decide) (by decide),
      cornerValue_mul_cornerValue w side f hside k (by decide) (by decide), returnValue_self,
      map_zero, smul_smul, smul_smul]
    have h1 : ((w⁻¹ : Rˣ) : R) * (w : R) = 1 := Units.inv_mul w
    have e : ((w⁻¹ : Rˣ) : R) ^ 5 * (w : R) ^ 2 = ((w⁻¹ : Rˣ) : R) * ((w⁻¹ : Rˣ) : R) ^ 2 :=
      calc ((w⁻¹ : Rˣ) : R) ^ 5 * (w : R) ^ 2
          = ((w⁻¹ : Rˣ) : R) ^ 3 * (((w⁻¹ : Rˣ) : R) * (w : R)) ^ 2 := by ring
        _ = ((w⁻¹ : Rˣ) : R) * ((w⁻¹ : Rˣ) : R) ^ 2 := by rw [h1]; ring
    norm_num
    rw [e, neg_add_cancel]
  · rw [cornerValue_mul_cornerValue w side f hside k (by decide) (by decide),
      cornerValue_neg_pos, zero_mul, smul_zero, add_zero, returnValue_pos_neg]
    norm_num
    rw [ChekhovFock.monomial_zero, Algebra.smul_def, mul_one, map_pow]
  · rw [cornerValue_neg_pos, mul_zero, smul_zero, zero_add,
      cornerValue_mul_cornerValue w side f hside k (by decide) (by decide), returnValue_neg_pos]
    norm_num
    rw [ChekhovFock.monomial_zero, Algebra.smul_def, mul_one]
  · rw [cornerValue_neg_pos, mul_zero, zero_mul, smul_zero, smul_zero, add_zero,
      returnValue_self, map_zero]

/-- With the two values multiplied in the other order the agreement fails: for the states `+`,
`+` the sum is `(w - w⁻⁷) [Z₁²]`, where `Z₁` is the generator of the side `k + 1`, and this is
not the value `0` of the returning arc unless `w⁸ = 1`. -/
theorem sum_returnValue_smul_cornerValue_mul_swap_ne (w : Rˣ) (hw : w ^ 8 ≠ 1)
    (side : F → Fin 3 → E) (f : F) (hside : Function.Injective (side f)) (k : Fin 3) :
    ∑ s₁ : ℤˣ, ∑ s₂ : ℤˣ, returnValue w s₁ s₂ •
        (cornerValue w side f k 1 s₁ * cornerValue w side f k 1 s₂) ≠
      algebraMap R (ChekhovFock R w side) (returnValue w 1 1) := by
  classical
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [hu, Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    returnValue_self, returnValue_self, zero_smul, zero_smul, zero_add, add_zero,
    returnValue_pos_neg, returnValue_neg_pos, map_zero,
    cornerValue_mul_cornerValue w side f hside k (by decide) (by decide),
    cornerValue_mul_cornerValue w side f hside k (by decide) (by decide), smul_smul, smul_smul]
  norm_num
  intro h
  have hm := (ChekhovFock.linearIndependent_monomial (R := R) w side).smul_left_injective
    (Pi.single (side f (k + 1)) 2)
  have hab : ((w⁻¹ : Rˣ) : R) * (w : R) ^ 2 = ((w⁻¹ : Rˣ) : R) ^ 5 * ((w⁻¹ : Rˣ) : R) ^ 2 :=
    hm (neg_add_eq_zero.1 h).symm
  have h1 : ((w⁻¹ : Rˣ) : R) * (w : R) = 1 := Units.inv_mul w
  have h2 : (w : R) = ((w⁻¹ ^ 7 : Rˣ) : R) :=
    calc (w : R) = (((w⁻¹ : Rˣ) : R) * (w : R)) * w := by rw [h1, one_mul]
      _ = ((w⁻¹ : Rˣ) : R) * (w : R) ^ 2 := by ring
      _ = ((w⁻¹ ^ 7 : Rˣ) : R) := by rw [hab]; push_cast; ring
  have h3 : w ^ 8 = w ^ 7 * w⁻¹ ^ 7 :=
    (pow_succ w 7).trans (congrArg (w ^ 7 * ·) (Units.ext h2))
  exact hw (h3.trans (by rw [← mul_pow, mul_inv_cancel, one_pow]))

end Consistency

/-! ### Which tangles have a prescribed value -/

/-- The Elementary Cases prescribe no value for the empty tangle. -/
theorem not_isElementaryValue_empty {F E : Type*} [Fintype F] {R : Type*} [CommRing R] (w : Rˣ)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (lam : Surface.IdealTriangulation S F E) (f : F)
    (x : ChekhovFock R w lam.side) :
    ¬ IsElementaryValue w lam f (StatedTangle.empty _ _ ℤˣ) x := by
  rintro ⟨p₁, p₂, ε₁, ε₂, k, h, -⟩
  exact VerticalArcSanity.not_isVerticalArc_of_eq_empty rfl p₁ p₂ ε₁ ε₂ h

section Readings

open Surface.IdealTriangulation

variable {F E : Type*} [Fintype F] {R : Type*} [CommRing R] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {w : Rˣ}
  {lam : Surface.IdealTriangulation S F E} {f : F} {K : StatedSurfaceTangle (𝓡∂ 2) S}
  {p₁ p₂ : S × ℝ} {ε₁ ε₂ : ℤˣ} {k : Fin 3}

/-- **The value of an arc around a corner is well defined.**  In a face with three different
edges, let `K` be a vertical arc from a point of the side `k + 1`, with state `ε₁`, to a point
of the side `k`, with state `ε₂`.  Then the Elementary Cases prescribe exactly one value for
`K`, the value `cornerValue w lam.side f k ε₁ ε₂`: reading the arc from its other end gives
nothing. -/
theorem isElementaryValue_corner_iff (hside : Function.Injective (lam.side f))
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (h₁ : p₁.1 ∈ lam.edgeSet (lam.side f (k + 1)))
    (h₂ : p₂.1 ∈ lam.edgeSet (lam.side f k)) (x : ChekhovFock R w lam.side) :
    IsElementaryValue w lam f K x ↔ x = cornerValue w lam.side f k ε₁ ε₂ := by
  have hk1 : k + 1 ≠ k := (by decide : ∀ k : Fin 3, k + 1 ≠ k) k
  have hk2 : k + 1 + 1 ≠ k := (by decide : ∀ k : Fin 3, k + 1 + 1 ≠ k) k
  constructor
  · rintro ⟨q₁, q₂, δ₁, δ₂, k', hK', hcase⟩
    rcases VerticalArcSanity.eq_or_eq_swap hK hK' with ⟨e1, e2, rfl, rfl⟩ | ⟨e1, e2, rfl, rfl⟩
    · rcases hcase with ⟨g₁, -, rfl⟩ | ⟨-, ⟨t₁, t₂, s₁, s₂, -⟩, -⟩
      · rw [e1] at g₁
        obtain rfl : k' = k := add_right_cancel (index_eq_of_mem_edgeSet hside g₁ h₁)
        rfl
      · have a := s₁.mem_edgeSet
        have b := s₂.mem_edgeSet
        rw [e1] at a
        rw [e2] at b
        exact absurd ((index_eq_of_mem_edgeSet hside h₁ a).trans
          (index_eq_of_mem_edgeSet hside b h₂)) hk1
    · rcases hcase with ⟨g₁, g₂, -⟩ | ⟨-, ⟨t₁, t₂, s₁, s₂, -⟩, -⟩
      · rw [e1] at g₁
        rw [e2] at g₂
        obtain rfl : k' = k + 1 := index_eq_of_mem_edgeSet hside g₂ h₁
        exact absurd (index_eq_of_mem_edgeSet hside g₁ h₂) hk2
      · have a := s₁.mem_edgeSet
        have b := s₂.mem_edgeSet
        rw [e1] at a
        rw [e2] at b
        exact absurd ((index_eq_of_mem_edgeSet hside h₁ b).trans
          (index_eq_of_mem_edgeSet hside a h₂)) hk1
  · rintro rfl
    exact ⟨p₁, p₂, ε₁, ε₂, k, hK, Or.inl ⟨h₁, h₂, rfl⟩⟩

/-- **The value of a returning arc is well defined.**  In a face with three different edges,
let `K` be a vertical arc with both end points on the side `k`, whose first end point, with state
`ε₁`, is the higher one and comes before the second one, with state `ε₂`, in the direction of
the side.  Then the Elementary Cases prescribe exactly one value for `K`, the scalar
`returnValue w ε₁ ε₂`. -/
theorem isElementaryValue_return_iff (hside : Function.Injective (lam.side f)) {t₁ t₂ : ℝ}
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (h₁ : lam.IsSidePoint f k t₁ p₁.1)
    (h₂ : lam.IsSidePoint f k t₂ p₂.1) (ht : t₁ < t₂) (hh : p₂.2 < p₁.2)
    (x : ChekhovFock R w lam.side) :
    IsElementaryValue w lam f K x ↔
      x = algebraMap R (ChekhovFock R w lam.side) (returnValue w ε₁ ε₂) := by
  have hk1 : k + 1 ≠ k := (by decide : ∀ k : Fin 3, k + 1 ≠ k) k
  constructor
  · rintro ⟨q₁, q₂, δ₁, δ₂, k', hK', hcase⟩
    rcases VerticalArcSanity.eq_or_eq_swap hK hK' with ⟨e1, e2, rfl, rfl⟩ | ⟨e1, e2, rfl, rfl⟩
    · rcases hcase with ⟨g₁, g₂, -⟩ | ⟨-, -, rfl⟩
      · rw [e1] at g₁
        rw [e2] at g₂
        obtain rfl : k' = k := index_eq_of_mem_edgeSet hside g₂ h₂.mem_edgeSet
        exact absurd (index_eq_of_mem_edgeSet hside g₁ h₁.mem_edgeSet) hk1
      · rfl
    · rcases hcase with ⟨g₁, g₂, -⟩ | ⟨-, ⟨s₁, s₂, a, b, hs⟩, -⟩
      · rw [e1] at g₁
        rw [e2] at g₂
        obtain rfl : k' = k := index_eq_of_mem_edgeSet hside g₂ h₁.mem_edgeSet
        exact absurd (index_eq_of_mem_edgeSet hside g₁ h₂.mem_edgeSet) hk1
      · rw [e1] at a
        rw [e2] at b
        obtain rfl : k' = k := index_eq_of_mem_edgeSet hside a.mem_edgeSet h₂.mem_edgeSet
        rw [a.param_eq h₂, b.param_eq h₁] at hs
        exact absurd hs (not_lt.2 ht.le)
  · rintro rfl
    exact ⟨p₁, p₂, ε₁, ε₂, k, hK, Or.inr ⟨hh, ⟨t₁, t₂, h₁, h₂, ht⟩, rfl⟩⟩

/-- **A returning arc with the other order of heights has no prescribed value.**  In a face
with three different edges, let `K` be a vertical arc with both end points on the side `k`, in
one component of the boundary, whose first end point in the direction of the side is the lower
one.  Then the Elementary Cases prescribe no value for `K`: its trace follows from the other
properties. -/
theorem not_isElementaryValue_of_lt (hside : Function.Injective (lam.side f)) {t₁ t₂ : ℝ}
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (h₁ : lam.IsSidePoint f k t₁ p₁.1)
    (h₂ : lam.IsSidePoint f k t₂ p₂.1) (ht : t₁ < t₂) (hh : p₁.2 < p₂.2)
    (hc : connectedComponentIn ((𝓡∂ 2).boundary S) p₁.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) p₂.1)
    (x : ChekhovFock R w lam.side) : ¬ IsElementaryValue w lam f K x := by
  have hk1 : k + 1 ≠ k := (by decide : ∀ k : Fin 3, k + 1 ≠ k) k
  rintro ⟨q₁, q₂, δ₁, δ₂, k', hK', hcase⟩
  rcases VerticalArcSanity.eq_or_eq_swap hK hK' with ⟨e1, e2, rfl, rfl⟩ | ⟨e1, e2, rfl, rfl⟩
  · rcases hcase with ⟨g₁, g₂, -⟩ | ⟨hq, -, -⟩
    · rw [e1] at g₁
      rw [e2] at g₂
      obtain rfl : k' = k := index_eq_of_mem_edgeSet hside g₂ h₂.mem_edgeSet
      exact absurd (index_eq_of_mem_edgeSet hside g₁ h₁.mem_edgeSet) hk1
    · exact absurd ((VerticalArcSanity.lt_iff_lt hK hc (VerticalArcSanity.left_mem hK')
        (VerticalArcSanity.right_mem hK') e1 e2).2 hh) (not_lt.2 hq.le)
  · rcases hcase with ⟨g₁, g₂, -⟩ | ⟨-, ⟨s₁, s₂, a, b, hs⟩, -⟩
    · rw [e1] at g₁
      rw [e2] at g₂
      obtain rfl : k' = k := index_eq_of_mem_edgeSet hside g₂ h₁.mem_edgeSet
      exact absurd (index_eq_of_mem_edgeSet hside g₁ h₂.mem_edgeSet) hk1
    · rw [e1] at a
      rw [e2] at b
      obtain rfl : k' = k := index_eq_of_mem_edgeSet hside a.mem_edgeSet h₂.mem_edgeSet
      rw [a.param_eq h₂, b.param_eq h₁] at hs
      exact absurd hs (not_lt.2 ht.le)

end Readings

/-! ### The arcs of the Elementary Cases in the ideal triangle -/

section Triangle

open Surface Surface.IdealTriangulation MulOpposite

/-- The ideal triangle with its charts, triangulated by itself: one face, whose side `k` is the
edge `k`, and nothing glued.  Its boundary is the union of the three sides. -/
def triangle : IdealTriangulation (IdealRealization triangleSide) Unit (Fin 3) where
  side := triangleSide
  finite_faces := inferInstance
  side_surjective := fun e => ⟨(), e, rfl⟩
  side_le_two := (Fact.out : SideLeTwo triangleSide)
  toHomeomorph := Homeomorph.refl _

/-- The triangulation of the ideal triangle by itself is smooth, for the orientation given by
its charts. -/
theorem triangle_isSmooth : triangle.IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
  IdealTriangulationSmoothSanity.ofSide_isSmooth (side := triangleSide) fun e => ⟨(), e, rfl⟩

/-- The three sides of the ideal triangle are three different edges. -/
theorem injective_triangle_side : Function.Injective (triangle.side ()) := fun _ _ h => h

/-- **A real example: the arcs around a corner.**  In the thickened ideal triangle, for every
`k` and all states `ε₁`, `ε₂` there is a stated tangle `K` which is a vertical arc from the
middle of the side `k + 1`, with state `ε₁`, to the middle of the side `k`, with state `ε₂`, and
the Elementary Cases prescribe the value `cornerValue w _ () k ε₁ ε₂` for it. -/
theorem exists_isElementaryValue_corner {R : Type*} [CommRing R] (w : Rˣ) (k : Fin 3)
    (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ : IdealRealization triangleSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ triangle.IsSidePoint () (k + 1) (1 / 2) p₁.1 ∧
        triangle.IsSidePoint () k (1 / 2) p₂.1 ∧
        IsElementaryValue w triangle () K (cornerValue w triangleSide () k ε₁ ε₂) := by
  obtain ⟨K, hK⟩ := exists_isVerticalArc_corner (side := triangleSide) (L := ℤˣ)
    (fun _ _ _ h => h) () k (zero_ne_one (α := ℝ)) ε₁ ε₂
  have s₁ := triangle.isSidePoint_faceMap_sideAt () (k + 1) (t := 1 / 2) (by norm_num)
    (by norm_num)
  have s₂ := triangle.isSidePoint_faceMap_sideAt () k (t := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨K, _, _, hK, s₁, s₂, _, _, ε₁, ε₂, k, hK, Or.inl ⟨s₁.mem_edgeSet, s₂.mem_edgeSet, rfl⟩⟩

/-- **A real example: the returning arcs.**  In the thickened ideal triangle, for every `k` and
all states `ε₁`, `ε₂` there is a stated tangle `K` which is a vertical arc from the point of the
side `k` at the parameter `1 / 3`, with state `ε₁`, to the point of the same side at the
parameter `2 / 3`, with state `ε₂`, the first end point being the higher one, and the Elementary
Cases prescribe the scalar `returnValue w ε₁ ε₂` for it. -/
theorem exists_isElementaryValue_return {R : Type*} [CommRing R] (w : Rˣ) (k : Fin 3)
    (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ : IdealRealization triangleSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ triangle.IsSidePoint () k (1 / 3) p₁.1 ∧
        triangle.IsSidePoint () k (2 / 3) p₂.1 ∧ p₂.2 < p₁.2 ∧
        IsElementaryValue w triangle () K
          (algebraMap R (ChekhovFock R w triangleSide) (returnValue w ε₁ ε₂)) := by
  obtain ⟨K, hK⟩ := exists_isVerticalArc_return (side := triangleSide) (L := ℤˣ)
    (fun _ _ _ h => h) () k (one_ne_zero (α := ℝ)) ε₁ ε₂
  have s₁ := triangle.isSidePoint_faceMap_sideAt () k (t := 1 / 3) (by norm_num) (by norm_num)
  have s₂ := triangle.isSidePoint_faceMap_sideAt () k (t := 2 / 3) (by norm_num) (by norm_num)
  exact ⟨K, _, _, hK, s₁, s₂, zero_lt_one, _, _, ε₁, ε₂, k, hK,
    Or.inr ⟨zero_lt_one, ⟨1 / 3, 2 / 3, s₁, s₂, by norm_num⟩, rfl⟩⟩

/-- **Something without a prescribed value.**  In the thickened ideal triangle there is a
vertical arc with both end points on the side `k`, at the parameters `1 / 3` and `2 / 3`, whose
first end point is the lower one, and the Elementary Cases prescribe no value for it. -/
theorem exists_not_isElementaryValue_return {R : Type*} [CommRing R] (w : Rˣ) (k : Fin 3)
    (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ : IdealRealization triangleSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ triangle.IsSidePoint () k (1 / 3) p₁.1 ∧
        triangle.IsSidePoint () k (2 / 3) p₂.1 ∧ p₁.2 < p₂.2 ∧
        ∀ x : ChekhovFock R w triangleSide, ¬ IsElementaryValue w triangle () K x := by
  obtain ⟨K, hK⟩ := exists_isVerticalArc_return (side := triangleSide) (L := ℤˣ)
    (fun _ _ _ h => h) () k (zero_ne_one (α := ℝ)) ε₁ ε₂
  have s₁ := triangle.isSidePoint_faceMap_sideAt () k (t := 1 / 3) (by norm_num) (by norm_num)
  have s₂ := triangle.isSidePoint_faceMap_sideAt () k (t := 2 / 3) (by norm_num) (by norm_num)
  refine ⟨K, _, _, hK, s₁, s₂, zero_lt_one, fun x => ?_⟩
  exact not_isElementaryValue_of_lt injective_triangle_side hK s₁ s₂ (by norm_num) zero_lt_one
    (IsSidePoint.connectedComponentIn_boundary_eq (side := triangleSide)
      (hsurj := fun e => ⟨(), e, rfl⟩) (isBoundarySide_of_injective (fun _ _ _ h => h) () k)
      s₁ s₂) x

end Triangle

/-! ### The values of a quantum trace -/

section Family

open Surface Surface.IdealTriangulation MulOpposite

/-- The type of the families of homomorphisms of which `Skein.IsQuantumTrace` speaks, here over
the surfaces, faces and edges in `Type`: one homomorphism of algebras from the opposite of the
skein algebra of stated tangles at `A = w⁻²` to the balanced Chekhov–Fock algebra at `w`, for
every smooth oriented surface, connected or not, with a smooth ideal triangulation. -/
abbrev Family (R : Type*) [CommRing R] (w : Rˣ) : Type _ :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type) (E : Type) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R]
        ↥(ChekhovFock.balanced w lam.side))

variable {R : Type*} [CommRing R] {w : Rˣ} {Tr : Family R w}
  {K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide)}
  {p₁ p₂ : IdealRealization triangleSide × ℝ} {ε₁ ε₂ : ℤˣ} {k : Fin 3}

/-- A quantum trace sends a vertical arc of the ideal triangle from the side `k + 1`, with state
`ε₁`, to the side `k`, with state `ε₂`, to `cornerValue w _ () k ε₁ ε₂`. -/
theorem tr_corner (hTr : IsQuantumTrace w Tr) (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (h₁ : p₁.1 ∈ triangle.edgeSet (k + 1)) (h₂ : p₂.1 ∈ triangle.edgeSet k) :
    (Tr (IdealRealization triangleSide) IdealRealization.orientation Unit (Fin 3) triangle
        triangle_isSmooth (op (CoarseStatedSkein.mk _ R _ K)) :
      ChekhovFock R w triangle.side) = cornerValue w triangle.side () k ε₁ ε₂ :=
  hTr.2.2 _ _ Unit (Fin 3) triangle triangle_isSmooth () injective_triangle_side K _
    ⟨p₁, p₂, ε₁, ε₂, k, hK, Or.inl ⟨h₁, h₂, rfl⟩⟩

/-- A quantum trace kills the arcs around a corner of the ideal triangle with states `-` and
`+`. -/
theorem tr_corner_neg_pos (hTr : IsQuantumTrace w Tr) (hK : K.IsVerticalArc p₁ p₂ (-1) 1)
    (h₁ : p₁.1 ∈ triangle.edgeSet (k + 1)) (h₂ : p₂.1 ∈ triangle.edgeSet k) :
    (Tr (IdealRealization triangleSide) IdealRealization.orientation Unit (Fin 3) triangle
        triangle_isSmooth (op (CoarseStatedSkein.mk _ R _ K)) :
      ChekhovFock R w triangle.side) = 0 := by
  rw [tr_corner hTr hK h₁ h₂, cornerValue_neg_pos]

/-- A quantum trace sends a vertical arc of the ideal triangle with both end points on the side
`k`, the first one higher and before the second one in the direction of the side, to the scalar
`returnValue w ε₁ ε₂`. -/
theorem tr_return (hTr : IsQuantumTrace w Tr) {t₁ t₂ : ℝ} (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (h₁ : triangle.IsSidePoint () k t₁ p₁.1) (h₂ : triangle.IsSidePoint () k t₂ p₂.1)
    (ht : t₁ < t₂) (hh : p₂.2 < p₁.2) :
    (Tr (IdealRealization triangleSide) IdealRealization.orientation Unit (Fin 3) triangle
        triangle_isSmooth (op (CoarseStatedSkein.mk _ R _ K)) :
      ChekhovFock R w triangle.side) =
      algebraMap R (ChekhovFock R w triangle.side) (returnValue w ε₁ ε₂) :=
  hTr.2.2 _ _ Unit (Fin 3) triangle triangle_isSmooth () injective_triangle_side K _
    ⟨p₁, p₂, ε₁, ε₂, k, hK, Or.inr ⟨hh, ⟨t₁, t₂, h₁, h₂, ht⟩, rfl⟩⟩

/-- **Over the complex numbers, as in the sources.**  Let `c` be a non-zero complex number, the
`ω` of the sources, and `Tr` a quantum trace over `ℂ` at `c`.  It sends a vertical arc of the
ideal triangle with both end points on the side `k`, the first one higher and before the second
one in the direction of the side, to the complex number `0` if its two states are equal, `-c⁻⁵`
if they are `+` and `-`, and `c⁻¹` if they are `-` and `+`. -/
theorem tr_return_complex {c : ℂ} (hc : c ≠ 0) {Tr : Family ℂ (Units.mk0 c hc)}
    {K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide)}
    (hTr : IsQuantumTrace (Units.mk0 c hc) Tr) {t₁ t₂ : ℝ} (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (h₁ : triangle.IsSidePoint () k t₁ p₁.1) (h₂ : triangle.IsSidePoint () k t₂ p₂.1)
    (ht : t₁ < t₂) (hh : p₂.2 < p₁.2) :
    (Tr (IdealRealization triangleSide) IdealRealization.orientation Unit (Fin 3) triangle
        triangle_isSmooth (op (CoarseStatedSkein.mk _ ℂ _ K)) :
      ChekhovFock ℂ (Units.mk0 c hc) triangle.side) =
      algebraMap ℂ (ChekhovFock ℂ (Units.mk0 c hc) triangle.side)
        (if ε₁ = ε₂ then 0 else if ε₁ = 1 then -c⁻¹ ^ 5 else c⁻¹) := by
  rw [tr_return hTr hK h₁ h₂ ht hh, returnValue]
  rfl

/-- **Over the complex numbers, as in the sources.**  Let `c` be a non-zero complex number, the
`ω` of the sources, and `Tr` a quantum trace over `ℂ` at `c`.  It sends a vertical arc of the
ideal triangle from the side `k + 1` to the side `k`, with state `+` at both ends, to
`c⁻¹ Z₁ Z₂`, where `Z₁` and `Z₂` are the generators of the sides `k + 1` and `k`: the Weyl
ordered monomial `[Z₁ Z₂]`. -/
theorem tr_corner_pos_pos_complex {c : ℂ} (hc : c ≠ 0) {Tr : Family ℂ (Units.mk0 c hc)}
    {K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide)}
    (hTr : IsQuantumTrace (Units.mk0 c hc) Tr) (hK : K.IsVerticalArc p₁ p₂ 1 1)
    (h₁ : p₁.1 ∈ triangle.edgeSet (k + 1)) (h₂ : p₂.1 ∈ triangle.edgeSet k) :
    (Tr (IdealRealization triangleSide) IdealRealization.orientation Unit (Fin 3) triangle
        triangle_isSmooth (op (CoarseStatedSkein.mk _ ℂ _ K)) :
      ChekhovFock ℂ (Units.mk0 c hc) triangle.side) =
      c⁻¹ • ((ChekhovFock.gen (Units.mk0 c hc) triangle.side (k + 1) :
          ChekhovFock ℂ (Units.mk0 c hc) triangle.side) *
        ChekhovFock.gen (Units.mk0 c hc) triangle.side k) := by
  rw [tr_corner hTr hK h₁ h₂,
    cornerValue_pos_pos (Units.mk0 c hc) triangle.side () injective_triangle_side k]
  have h : ∀ e : Fin 3, triangle.side () e = e := fun _ => rfl
  rw [h, h]
  congr!

end Family

/-! ### Two arcs, one above the other: the order of a product -/

section Stack

open Surface Surface.IdealTriangulation MulOpposite

/-- The stated tangles of the thickened ideal triangle. -/
abbrev TriangleTangle : Type :=
  StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide)

/-- The value of the member for the ideal triangle of a family `Tr` on the class of a stated
tangle `K`, read in the Chekhov–Fock algebra of the triangle. -/
noncomputable abbrev trTriangle {R : Type*} [CommRing R] {w : Rˣ} (Tr : Family R w)
    (K : TriangleTangle) : ChekhovFock R w triangleSide :=
  (Tr (IdealRealization triangleSide) IdealRealization.orientation Unit (Fin 3) triangle
    triangle_isSmooth (op (CoarseStatedSkein.mk _ R _ K)) : ChekhovFock R w triangle.side)

/-- `IsStack T upper lower`: the stated tangle `T` of the thickened ideal triangle consists of
`upper` moved to the positive heights by `t ↦ exp t` and of `lower` moved to the negative heights
by `t ↦ -exp (-t)`, with their states.  So in `T` the first of the two lies above the second. -/
def IsStack (T upper lower : TriangleTangle) : Prop :=
  T.1.1 = Prod.map id Real.exp '' upper.1.1 ∪
      Prod.map id (fun t : ℝ => -Real.exp (-t)) '' lower.1.1 ∧
    ∀ s, T.1.2 s = Prod.map id Real.exp '' upper.1.2 s ∪
      Prod.map id (fun t : ℝ => -Real.exp (-t)) '' lower.1.2 s

variable {R : Type*} [CommRing R] {w : Rˣ} {Tr : Family R w} {K₁ K₂ T : TriangleTangle}
  {p₁ p₂ q₁ q₂ : IdealRealization triangleSide × ℝ} {ε₁ ε₂ δ₁ δ₂ : ℤˣ} {k l : Fin 3}

/-- **The order of a product.**  Let `K₁` and `K₂` be arcs around corners of the ideal triangle,
and let the stated tangle `T` consist of `K₁` moved to the positive heights and `K₂` moved to
the negative heights, so that `K₁` lies above `K₂`.  Then a quantum trace sends `T` to the
product of the value of the lower arc `K₂`, on the left, and the value of the upper arc `K₁`, on
the right.  So the superposition of the sources, whose first factor is the lower one, goes to
the product of the Chekhov–Fock algebra in the same order. -/
theorem tr_stack_corner (hTr : IsQuantumTrace w Tr) (hK₁ : K₁.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (h₁ : p₁.1 ∈ triangle.edgeSet (k + 1)) (h₂ : p₂.1 ∈ triangle.edgeSet k)
    (hK₂ : K₂.IsVerticalArc q₁ q₂ δ₁ δ₂) (h₃ : q₁.1 ∈ triangle.edgeSet (l + 1))
    (h₄ : q₂.1 ∈ triangle.edgeSet l) (hT : IsStack T K₁ K₂) :
    trTriangle Tr T =
      cornerValue w triangleSide () l δ₁ δ₂ * cornerValue w triangleSide () k ε₁ ε₂ := by
  obtain rfl : T = K₁.stack K₂ := Subtype.ext (Prod.ext hT.1 (funext hT.2))
  have e : trTriangle Tr (K₁.stack K₂) = trTriangle Tr K₂ * trTriangle Tr K₁ := by
    unfold trTriangle CoarseStatedSkein.mk
    rw [← TangleSkein.mk_mul_mk, op_mul, map_mul]
    rfl
  rw [e]
  exact congrArg₂ (· * ·) (tr_corner hTr hK₂ h₃ h₄) (tr_corner hTr hK₁ h₁ h₂)

/-- The values of the arcs around two consecutive corners of the ideal triangle, with states
`+`, do not commute: the product of the value `[Z₂ Z₁]` of the arc from the side `2` to the side
`1` and the value `[Z₁ Z₀]` of the arc from the side `1` to the side `0` is `w [Z₀ Z₁² Z₂]`, and
the product in the other order is `w⁻¹ [Z₀ Z₁² Z₂]`. -/
theorem cornerValue_mul_cornerValue_succ (w : Rˣ) :
    cornerValue (R := R) w triangleSide () 1 1 1 * cornerValue w triangleSide () 0 1 1 =
        (w : R) • ChekhovFock.monomial w triangleSide ![1, 2, 1] ∧
      cornerValue (R := R) w triangleSide () 0 1 1 * cornerValue w triangleSide () 1 1 1 =
        ((w⁻¹ : Rˣ) : R) • ChekhovFock.monomial w triangleSide ![1, 2, 1] := by
  have hne : ¬ ((1 : ℤˣ) = -1 ∧ (1 : ℤˣ) = 1) := by decide
  have hsum : ∀ a b : Fin 3 → ℤ, Surface.edgeForm triangleSide a b =
      (a 1 * b 0 - a 0 * b 1) + (a 2 * b 1 - a 1 * b 2) + (a 0 * b 2 - a 2 * b 0) := by
    intro a b
    rw [Surface.edgeForm_apply, Fintype.sum_subsingleton _ (), Fin.sum_univ_three]
    rfl
  have key : ∀ (a b c : Fin 3 → ℤ) (n : ℤ), Surface.edgeForm triangleSide a b = n → a + b = c →
      ChekhovFock.monomial (R := R) w triangleSide a * ChekhovFock.monomial w triangleSide b =
        ((w ^ n : Rˣ) : R) • ChekhovFock.monomial w triangleSide c := by
    rintro a b c n rfl rfl
    exact ChekhovFock.monomial_mul_monomial ..
  rw [cornerValue, if_neg hne, cornerValue, if_neg hne]
  constructor
  · refine (key _ _ ![1, 2, 1] 1 ?_ ?_).trans (by rw [zpow_one])
    · rw [hsum]; simp [triangleSide]
    · funext i; fin_cases i <;> simp [triangleSide]
  · refine (key _ _ ![1, 2, 1] (-1) ?_ ?_).trans (by rw [zpow_neg_one])
    · rw [hsum]; simp [triangleSide]
    · funext i; fin_cases i <;> simp [triangleSide]

/-- **The two orders of the heights give different values.**  Let `K₁` be a vertical arc of the
ideal triangle from the side `1` to the side `0` and `K₂` one from the side `2` to the side `1`,
with all states `+`.  A quantum trace sends `K₁` above `K₂` to `w [Z₀ Z₁² Z₂]` and `K₂` above
`K₁` to `w⁻¹ [Z₀ Z₁² Z₂]`: these are the products `[Z₂ Z₁] [Z₁ Z₀]` and `[Z₁ Z₀] [Z₂ Z₁]` of the
values of the two arcs, the lower arc first, and they are different when `w² ≠ 1`. -/
theorem tr_stack_corner_succ {T' : TriangleTangle} (hTr : IsQuantumTrace w Tr)
    (hK₁ : K₁.IsVerticalArc p₁ p₂ 1 1) (h₁ : p₁.1 ∈ triangle.edgeSet 1)
    (h₂ : p₂.1 ∈ triangle.edgeSet 0) (hK₂ : K₂.IsVerticalArc q₁ q₂ 1 1)
    (h₃ : q₁.1 ∈ triangle.edgeSet 2) (h₄ : q₂.1 ∈ triangle.edgeSet 1) (hT : IsStack T K₁ K₂)
    (hT' : IsStack T' K₂ K₁) :
    trTriangle Tr T = (w : R) • ChekhovFock.monomial w triangleSide ![1, 2, 1] ∧
      trTriangle Tr T' = ((w⁻¹ : Rˣ) : R) • ChekhovFock.monomial w triangleSide ![1, 2, 1] ∧
      (w ^ 2 ≠ 1 → trTriangle Tr T ≠ trTriangle Tr T') := by
  have h₁' : p₁.1 ∈ triangle.edgeSet (0 + 1) := h₁
  have h₃' : q₁.1 ∈ triangle.edgeSet (1 + 1) := h₃
  have e₁ : trTriangle Tr T = (w : R) • ChekhovFock.monomial w triangleSide ![1, 2, 1] := by
    rw [tr_stack_corner hTr hK₁ h₁' h₂ hK₂ h₃' h₄ hT]
    exact (cornerValue_mul_cornerValue_succ w).1
  have e₂ : trTriangle Tr T' =
      ((w⁻¹ : Rˣ) : R) • ChekhovFock.monomial w triangleSide ![1, 2, 1] := by
    rw [tr_stack_corner hTr hK₂ h₃' h₄ hK₁ h₁' h₂ hT']
    exact (cornerValue_mul_cornerValue_succ w).2
  refine ⟨e₁, e₂, fun hw h => hw ?_⟩
  rw [e₁, e₂] at h
  have h' : (w : R) = ((w⁻¹ : Rˣ) : R) :=
    (ChekhovFock.linearIndependent_monomial w triangleSide).smul_left_injective _ h
  have h'' : w = w⁻¹ := Units.ext h'
  rw [pow_two]
  nth_rewrite 2 [h'']
  exact mul_inv_cancel w

/-- **A real example: two corner arcs, one above the other.**  In the thickened ideal triangle
there are a vertical arc `K₁` from the side `1` to the side `0` and a vertical arc `K₂` from the
side `2` to the side `1`, with all states `+`, and stated tangles `T`, which is `K₁` above `K₂`,
and `T'`, which is `K₂` above `K₁`, such that every quantum trace sends `T` to `w [Z₀ Z₁² Z₂]`
and `T'` to `w⁻¹ [Z₀ Z₁² Z₂]`, the products of the values of the two arcs with the value of the
lower arc first. -/
theorem exists_tr_stack_corner (w : Rˣ) :
    ∃ (K₁ K₂ T T' : TriangleTangle) (p₁ p₂ q₁ q₂ : IdealRealization triangleSide × ℝ),
      K₁.IsVerticalArc p₁ p₂ 1 1 ∧ p₁.1 ∈ triangle.edgeSet 1 ∧ p₂.1 ∈ triangle.edgeSet 0 ∧
        K₂.IsVerticalArc q₁ q₂ 1 1 ∧ q₁.1 ∈ triangle.edgeSet 2 ∧ q₂.1 ∈ triangle.edgeSet 1 ∧
        IsStack T K₁ K₂ ∧ IsStack T' K₂ K₁ ∧
        ∀ Tr : Family R w, IsQuantumTrace w Tr →
          trTriangle Tr T = (w : R) • ChekhovFock.monomial w triangleSide ![1, 2, 1] ∧
            trTriangle Tr T' =
              ((w⁻¹ : Rˣ) : R) • ChekhovFock.monomial w triangleSide ![1, 2, 1] := by
  obtain ⟨K₁, p₁, p₂, hK₁, s₁, s₂, -⟩ := exists_isElementaryValue_corner w 0 1 1
  obtain ⟨K₂, q₁, q₂, hK₂, s₃, s₄, -⟩ := exists_isElementaryValue_corner w 1 1 1
  have h₁ : p₁.1 ∈ triangle.edgeSet (0 + 1) := s₁.mem_edgeSet
  have h₂ : p₂.1 ∈ triangle.edgeSet 0 := s₂.mem_edgeSet
  have h₃ : q₁.1 ∈ triangle.edgeSet (1 + 1) := s₃.mem_edgeSet
  have h₄ : q₂.1 ∈ triangle.edgeSet 1 := s₄.mem_edgeSet
  have t₁ : IsStack (K₁.stack K₂) K₁ K₂ := ⟨rfl, fun _ => rfl⟩
  have t₂ : IsStack (K₂.stack K₁) K₂ K₁ := ⟨rfl, fun _ => rfl⟩
  refine ⟨K₁, K₂, K₁.stack K₂, K₂.stack K₁, p₁, p₂, q₁, q₂, hK₁, h₁, h₂, hK₂, h₃, h₄, t₁, t₂,
    fun Tr hTr => ?_⟩
  have h := tr_stack_corner_succ hTr hK₁ h₁ h₂ hK₂ h₃ h₄ t₁ t₂
  exact ⟨h.1, h.2.1⟩

end Stack

/-! ### The skein relation and the third side, on the prescribed values -/

section Skein

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R]

/-- The rules by which the prescribed values of the ideal triangle are computed, with the powers
of `w` written as the values of one function `P` on the integers: `P` turns sums into products,
`P n` is `w ^ n`, two Weyl ordered monomials of the triangle algebra multiply by
`[Z ^ a] [Z ^ b] = P (σ a b) [Z ^ (a + b)]`, where
`σ a b = (a₁ b₀ - a₀ b₁) + (a₂ b₁ - a₁ b₂) + (a₀ b₂ - a₂ b₀)` is the edge form of the triangle,
and the two non-zero values of a returning arc are `-P (-5)` and `P (-1)`. -/
theorem exists_zpow_rules (w : Rˣ) :
    ∃ P : ℤ → R, (∀ a b : ℤ, P a * P b = P (a + b)) ∧ P 0 = 1 ∧
      (∀ n : ℤ, ((w ^ n : Rˣ) : R) = P n) ∧
      (∀ a b : Fin 3 → ℤ,
        ChekhovFock.monomial (R := R) w triangleSide a * ChekhovFock.monomial w triangleSide b =
          P ((a 1 * b 0 - a 0 * b 1) + (a 2 * b 1 - a 1 * b 2) + (a 0 * b 2 - a 2 * b 0)) •
            ChekhovFock.monomial w triangleSide (a + b)) ∧
      returnValue w 1 (-1) = -P (-5) ∧ returnValue w (-1) 1 = P (-1) := by
  refine ⟨fun n => ((w ^ n : Rˣ) : R), fun a b => ?_, by simp, fun n => rfl, fun a b => ?_, ?_, ?_⟩
  · rw [← Units.val_mul, ← zpow_add]
  · rw [ChekhovFock.monomial_mul_monomial, Surface.edgeForm_apply, Fintype.sum_subsingleton _ (),
      Fin.sum_univ_three]
    rfl
  · rw [returnValue_pos_neg]
    simp [zpow_neg]
  · rw [returnValue_neg_pos]
    simp [zpow_neg]

/-- The value of an arc around the corner `k` of the ideal triangle, with the exponents of the
three edges: it is `0` for the states `(-, +)`, and otherwise the Weyl ordered monomial with
exponents `(ε₂, ε₁, 0)` for `k = 0`, `(0, ε₂, ε₁)` for `k = 1` and `(ε₁, 0, ε₂)` for `k = 2`. -/
theorem cornerValue_triangle (w : Rˣ) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    cornerValue (R := R) w triangleSide () k ε₁ ε₂ =
      if ε₁ = -1 ∧ ε₂ = 1 then 0
      else ChekhovFock.monomial w triangleSide
        (if k = 0 then ![(ε₂ : ℤ), ε₁, 0] else if k = 1 then ![0, (ε₂ : ℤ), ε₁]
          else ![(ε₁ : ℤ), 0, ε₂]) := by
  rw [cornerValue]
  congr 2
  funext i
  fin_cases k <;> fin_cases i <;> simp [triangleSide]

/-- **The prescribed values satisfy the identity of the skein relation, for `A = w⁻²`.**  In the
Chekhov–Fock algebra of the ideal triangle, for every corner `k` and all states, with `A = w⁻²`:
the product of `cornerValue (k + 1) β₂ β₁` and `cornerValue k α₁ α₀` is
`A * (-A⁻³) * returnValue α₁ β₁` times `cornerValue (k + 2) α₀ β₂`, plus `A⁻¹` times the product
of `cornerValue k β₁ α₀` and `cornerValue (k + 1) β₂ α₁`.

It is the identity between values that the skein relation would give for two arcs around
consecutive corners that cross at the side `k + 1`, where their states are `α₁` and `β₁`: the
first term stands for the smoothing made of an arc around the third corner and an arc that
returns to the side `k + 1`, the second for the two arcs around the same corners with their
states at the side `k + 1` exchanged.  No tangle enters the statement. -/
theorem cornerValue_mul_cornerValue_eq_skein (w : Rˣ) (k : Fin 3) (α₁ α₀ β₂ β₁ : ℤˣ) :
    cornerValue (R := R) w triangleSide () (k + 1) β₂ β₁ * cornerValue w triangleSide () k α₁ α₀ =
      (((w⁻¹ ^ 2 : Rˣ) : R) * -(((w⁻¹ ^ 2)⁻¹ ^ 3 : Rˣ) : R) * returnValue w α₁ β₁) •
          cornerValue w triangleSide () (k + 2) α₀ β₂ +
        (((w⁻¹ ^ 2)⁻¹ : Rˣ) : R) •
          (cornerValue w triangleSide () k β₁ α₀ *
            cornerValue w triangleSide () (k + 1) β₂ α₁) := by
  obtain ⟨P, hmul, h0, hP, hmon, hr₁, hr₂⟩ := exists_zpow_rules w
  have e₁ : (w⁻¹ ^ 2 : Rˣ) = w ^ (-2 : ℤ) := by simp [zpow_neg]
  have e₂ : ((w⁻¹ ^ 2)⁻¹ ^ 3 : Rˣ) = w ^ (6 : ℤ) := by
    rw [e₁, ← zpow_neg, ← zpow_natCast, ← zpow_mul]; norm_num
  have e₃ : ((w⁻¹ ^ 2)⁻¹ : Rˣ) = w ^ (2 : ℤ) := by rw [e₁, ← zpow_neg]; norm_num
  rw [e₂, e₃, e₁, hP, hP, hP]
  simp only [cornerValue_triangle]
  fin_cases k <;> rcases Int.units_eq_one_or α₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or α₀ with rfl | rfl <;>
    rcases Int.units_eq_one_or β₂ with rfl | rfl <;>
    rcases Int.units_eq_one_or β₁ with rfl | rfl <;>
    simp [returnValue_self, hr₁, hr₂, hmon, hmul, smul_smul]

/-- **For `A = w²` the identity fails.**  With `w²` in place of `w⁻²` in
`cornerValue_mul_cornerValue_eq_skein`, for the states `+` throughout, the left side is `w` times
a Weyl ordered monomial and the right side is `w⁻³` times the same monomial: the two differ
unless `w⁴ = 1`. -/
theorem cornerValue_mul_cornerValue_ne_skein (w : Rˣ) (hw : w ^ 4 ≠ 1) (k : Fin 3) :
    cornerValue (R := R) w triangleSide () (k + 1) 1 1 * cornerValue w triangleSide () k 1 1 ≠
      (((w ^ 2 : Rˣ) : R) * -(((w ^ 2)⁻¹ ^ 3 : Rˣ) : R) * returnValue w 1 1) •
          cornerValue w triangleSide () (k + 2) 1 1 +
        (((w ^ 2)⁻¹ : Rˣ) : R) •
          (cornerValue w triangleSide () k 1 1 * cornerValue w triangleSide () (k + 1) 1 1) := by
  obtain ⟨P, hmul, h0, hP, hmon, hr₁, hr₂⟩ := exists_zpow_rules w
  have e₃ : ((w ^ 2)⁻¹ : Rˣ) = w ^ (-2 : ℤ) := by simp [zpow_neg]
  rw [returnValue_self, mul_zero, zero_smul, zero_add, e₃, hP]
  simp only [cornerValue_triangle]
  intro h
  have key : (w : R) = ((w ^ (-3 : ℤ) : Rˣ) : R) := by
    rw [hP, ← zpow_one w, hP]
    refine (ChekhovFock.linearIndependent_monomial (R := R) w triangleSide).smul_left_injective
      (if k = 0 then ![1, 2, 1] else if k = 1 then ![1, 1, 2] else ![2, 1, 1]) ?_
    fin_cases k <;> simpa [hmon, hmul, smul_smul] using h
  refine hw ?_
  have h4 : w = w ^ (-3 : ℤ) := Units.ext key
  calc w ^ 4 = w ^ (3 : ℤ) * w := by rw [← zpow_add_one]; norm_cast
    _ = w ^ (3 : ℤ) * w ^ (-3 : ℤ) := by rw [← h4]
    _ = 1 := by rw [← zpow_add]; norm_num

/-- **An arc around a corner and the third side.**  In the Chekhov–Fock algebra of the ideal
triangle, for every corner `k` and all states: the sum over the states `μ₁`, `μ₂` of
`returnValue μ₁ μ₂` times the product of `cornerValue (k + 1) μ₂ ε₁` and
`cornerValue (k + 2) ε₂ μ₁` is `cornerValue k ε₁ ε₂`.

It is the identity between values that the State Sum Property, the Elementary Cases and the
order of the product would give for an arc from the side `k + 1`, with state `ε₁`, to the side
`k`, with state `ε₂`, pushed across the side `k + 2` into a triangle glued there: the arc is
cut into an arc from the side `k + 2` to the side `k + 1`, an arc from the side `k` to the side
`k + 2`, and an arc of the other triangle that returns to the glued side, with the states `μ₁`
and `μ₂` at the two points of the glued side.  No tangle enters the statement. -/
theorem sum_returnValue_smul_cornerValue_mul_succ (w : Rˣ) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∑ μ₁ : ℤˣ, ∑ μ₂ : ℤˣ, returnValue w μ₁ μ₂ •
        (cornerValue (R := R) w triangleSide () (k + 1) μ₂ ε₁ *
          cornerValue w triangleSide () (k + 2) ε₂ μ₁) =
      cornerValue w triangleSide () k ε₁ ε₂ := by
  obtain ⟨P, hmul, h0, hP, hmon, hr₁, hr₂⟩ := exists_zpow_rules w
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [hu, Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    returnValue_self, returnValue_self, zero_smul, zero_smul, zero_add, add_zero]
  simp only [cornerValue_triangle]
  fin_cases k <;> rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε₂ with rfl | rfl <;>
    simp [hr₁, hr₂, hmon, hmul, smul_smul, h0]

/-- **The order of the two states of the returning arc matters.**  With `returnValue μ₂ μ₁` in
place of `returnValue μ₁ μ₂` in `sum_returnValue_smul_cornerValue_mul_succ`, for the states `+`,
`+` the sum is `-w⁻⁴` times the value `cornerValue k 1 1`: it is not this value unless
`w⁴ = -1`. -/
theorem sum_returnValue_smul_cornerValue_mul_succ_swap_ne (w : Rˣ) (hw : w ^ 4 ≠ -1)
    (k : Fin 3) :
    ∑ μ₁ : ℤˣ, ∑ μ₂ : ℤˣ, returnValue w μ₂ μ₁ •
        (cornerValue (R := R) w triangleSide () (k + 1) μ₂ 1 *
          cornerValue w triangleSide () (k + 2) 1 μ₁) ≠
      cornerValue w triangleSide () k 1 1 := by
  obtain ⟨P, hmul, h0, hP, hmon, hr₁, hr₂⟩ := exists_zpow_rules w
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [hu, Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    returnValue_self, returnValue_self, zero_smul, zero_smul, zero_add, add_zero]
  simp only [cornerValue_triangle]
  intro h
  fin_cases k <;> simp [hr₁, hr₂, hmon, hmul, smul_smul] at h
  all_goals
    rw [← neg_smul] at h
    have h' : -P (-4) = 1 :=
      (ChekhovFock.linearIndependent_monomial (R := R) w triangleSide).smul_left_injective _
        (h.trans (one_smul R _).symm)
    have h4 : w ^ (-4 : ℤ) = -1 :=
      Units.ext (by rw [hP, Units.val_neg, Units.val_one, ← h', neg_neg])
    refine hw ?_
    calc w ^ 4 = (w ^ (-4 : ℤ))⁻¹ := by rw [← zpow_neg]; norm_cast
      _ = -1 := by rw [h4]; simp

end Skein

/-! ### The order of the sides follows the orientation -/

section Mirror

open Surface Surface.IdealTriangulation MulOpposite

variable {R : Type*} [CommRing R] {w : Rˣ} {Tr : Family R w} {K : TriangleTangle}
  {p₁ p₂ : IdealRealization triangleSide × ℝ} {ε₁ ε₂ : ℤˣ} {k : Fin 3}

/-- The mirror image of the triangulation of the ideal triangle by itself, whose side `k` is the
edge `-k`, so that its sides `0, 1, 2` are the edges `0, 2, 1`, is smooth for the orientation
opposite to the one given by the charts: for that orientation the edges `0, 2, 1` follow each
other counterclockwise. -/
theorem triangle_mirrored_isSmooth :
    triangle.mirrored.IsSmooth (𝓡∂ 2) (-IdealRealization.orientation) :=
  triangle_isSmooth.mirrored

/-- The value of the member of a family `Tr` for the ideal triangle with the orientation opposite
to the one of the charts and with the mirror image of its triangulation, on the class of a
stated tangle `K`, read in the Chekhov–Fock algebra of the mirror image. -/
noncomputable abbrev trMirrored (Tr : Family R w) (K : TriangleTangle) :
    ChekhovFock R w triangle.mirrored.side :=
  (Tr (IdealRealization triangleSide) (-IdealRealization.orientation) Unit (Fin 3)
    triangle.mirrored triangle_mirrored_isSmooth (op (CoarseStatedSkein.mk _ R _ K)) :
    ChekhovFock R w triangle.mirrored.side)

/-- **The order of the sides follows the orientation.**  Let `K` be a vertical arc of the ideal
triangle from the edge `k + 1`, with state `ε₁`, to the edge `k`, with state `ε₂`.  For the
orientation of the charts a quantum trace sends it to `cornerValue w _ () k ε₁ ε₂`
(`tr_corner`).  For the opposite orientation, with the mirror image of the triangulation, the
two edges are met in the other order around their common vertex, and a quantum trace sends the
same arc to the value with the roles of the two end points exchanged: `K` runs from the side
`-(k + 1) + 1` of the mirror image, with state `ε₂`, to its side `-(k + 1)`, with state `ε₁`. -/
theorem tr_corner_mirrored (hTr : IsQuantumTrace w Tr) (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (h₁ : p₁.1 ∈ triangle.edgeSet (k + 1)) (h₂ : p₂.1 ∈ triangle.edgeSet k) :
    trMirrored Tr K = cornerValue w triangle.mirrored.side () (-(k + 1)) ε₂ ε₁ := by
  have hinj : Function.Injective (triangle.mirrored.side ()) := fun a b h => by
    rw [mirrored_side, mirrored_side] at h
    exact neg_injective (injective_triangle_side h)
  have e₁ : triangle.mirrored.side () (-(k + 1) + 1) = k := by
    rw [mirrored_side]
    show -(-(k + 1) + 1) = k
    abel
  have e₂ : triangle.mirrored.side () (-(k + 1)) = k + 1 := by
    rw [mirrored_side]
    show - -(k + 1) = k + 1
    abel
  refine hTr.2.2 _ _ Unit (Fin 3) triangle.mirrored triangle_mirrored_isSmooth () hinj K _
    ⟨p₂, p₁, ε₂, ε₁, -(k + 1), VerticalArcSanity.symm hK, Or.inl ⟨?_, ?_, rfl⟩⟩
  · rw [mirrored_edgeSet, e₁]
    exact h₂
  · rw [mirrored_edgeSet, e₂]
    exact h₁

/-- For the opposite orientation a quantum trace kills the arcs from the edge `k + 1` to the
edge `k` with states `+` and `-`: the vanishing case of the Elementary Cases is the one in which
the end point with state `-` lies on the side that follows the other side counterclockwise, for
the orientation at hand. -/
theorem tr_corner_mirrored_pos_neg (hTr : IsQuantumTrace w Tr)
    (hK : K.IsVerticalArc p₁ p₂ 1 (-1)) (h₁ : p₁.1 ∈ triangle.edgeSet (k + 1))
    (h₂ : p₂.1 ∈ triangle.edgeSet k) : trMirrored Tr K = 0 := by
  rw [tr_corner_mirrored hTr hK h₁ h₂, cornerValue_neg_pos]

/-- **A real example: one arc, two orientations.**  For the orientation opposite to the one of
the charts the triangulation of the ideal triangle by itself is not smooth, its sides following
each other clockwise; its mirror image is (`triangle_mirrored_isSmooth`).  In the thickened ideal
triangle there is a vertical arc `K` from the edge `1`, with state `-`, to the edge `0`, with
state `+`, which every quantum trace kills for the orientation of the charts and sends to the
Weyl ordered monomial `[Z₀ Z₁⁻¹]`, which is not zero, for the opposite orientation. -/
theorem exists_tr_corner_mirrored [Nontrivial R] (w : Rˣ) :
    ¬ triangle.IsSmooth (𝓡∂ 2) (-IdealRealization.orientation) ∧
      ∃ (K : TriangleTangle) (p₁ p₂ : IdealRealization triangleSide × ℝ),
        K.IsVerticalArc p₁ p₂ (-1) 1 ∧ p₁.1 ∈ triangle.edgeSet 1 ∧ p₂.1 ∈ triangle.edgeSet 0 ∧
          ∀ Tr : Family R w, IsQuantumTrace w Tr → trTriangle Tr K = 0 ∧
            trMirrored Tr K = ChekhovFock.monomial w triangle.mirrored.side ![1, -1, 0] ∧
            trMirrored Tr K ≠ 0 := by
  refine ⟨IdealTriangulationSmoothSanity.not_isSmooth_neg triangle_isSmooth, ?_⟩
  obtain ⟨K, p₁, p₂, hK, s₁, s₂, -⟩ := exists_isElementaryValue_corner w 0 (-1) 1
  have h₁ : p₁.1 ∈ triangle.edgeSet (0 + 1) := s₁.mem_edgeSet
  have h₂ : p₂.1 ∈ triangle.edgeSet 0 := s₂.mem_edgeSet
  refine ⟨K, p₁, p₂, hK, h₁, h₂, fun Tr hTr => ?_⟩
  have hne : ¬ ((1 : ℤˣ) = -1 ∧ (-1 : ℤˣ) = 1) := by decide
  have e : trMirrored Tr K = ChekhovFock.monomial w triangle.mirrored.side ![1, -1, 0] := by
    rw [tr_corner_mirrored hTr hK h₁ h₂, cornerValue, if_neg hne]
    congr 1
    funext i
    fin_cases i <;> simp [mirrored_side, triangle, triangleSide]
  refine ⟨tr_corner_neg_pos hTr hK h₁ h₂, e, ?_⟩
  rw [e]
  exact ChekhovFock.monomial_ne_zero w _ _

end Mirror

/-! ### A family that is not a quantum trace -/

section Augmentation

open Surface Surface.IdealTriangulation MulOpposite

/-- **Something that is not a quantum trace.**  Over a nontrivial ring in which `A + A⁻¹ = 1`
for `A = w⁻²`, there is a family of algebra homomorphisms which sends the class of every stated
tangle of every surface to `1`, and this family is not a quantum trace: a quantum trace kills
the arcs around a corner of the ideal triangle with states `-` and `+`. -/
theorem exists_family_not_isQuantumTrace {R : Type*} [CommRing R] [Nontrivial R] (w : Rˣ)
    (hw : ((w⁻¹ ^ 2 : Rˣ) : R) + (((w⁻¹ ^ 2)⁻¹ : Rˣ) : R) = 1) :
    ∃ Tr : Family R w,
      (∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type) (E : Type) [Fintype F] (lam : Surface.IdealTriangulation S F E)
        (h : lam.IsSmooth (𝓡∂ 2) o) (K : StatedSurfaceTangle (𝓡∂ 2) S),
        Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) = 1) ∧
      ¬ IsQuantumTrace w Tr := by
  have hex := fun (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) =>
    TangleSkein.exists_algHom_mk_eq_one o ((𝓡∂ 2).boundary S) ℤˣ (w⁻¹ ^ 2) hw
  have hval : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type) (E : Type) [Fintype F] (lam : Surface.IdealTriangulation S F E)
      (K : StatedSurfaceTangle (𝓡∂ 2) S),
      (Algebra.ofId R ↥(ChekhovFock.balanced w lam.side)).comp
        (AlgHom.fromOpposite (Classical.choose (hex S o)) fun _ _ => Commute.all _ _)
        (op (CoarseStatedSkein.mk o R _ K)) = 1 := by
    intro S _ _ _ o F E _ lam K
    have h1 := Classical.choose_spec (hex S o) K
    simp [h1]
  refine ⟨fun S _ _ _ o F E _ lam _ =>
    (Algebra.ofId R ↥(ChekhovFock.balanced w lam.side)).comp
      (AlgHom.fromOpposite (Classical.choose (hex S o)) fun _ _ => Commute.all _ _),
    fun S _ _ _ o F E _ lam _ K => hval S o F E lam K, fun hTr => ?_⟩
  obtain ⟨K, p₁, p₂, hK, s₁, s₂, -⟩ := exists_isElementaryValue_corner w 0 (-1) 1
  have h0 := tr_corner_neg_pos hTr hK s₁.mem_edgeSet s₂.mem_edgeSet
  rw [hval (IdealRealization triangleSide) IdealRealization.orientation Unit (Fin 3) triangle K]
    at h0
  have h1 : (1 : ChekhovFock R w triangle.side) = 0 := h0
  rw [← ChekhovFock.monomial_zero] at h1
  exact ChekhovFock.monomial_ne_zero w triangle.side 0 h1

/-- The hypothesis of the previous test can be met, so families that are not quantum traces
exist: in the integers modulo `13`, for `w = 6` the parameter `A = w⁻²` is `4` and
`A + A⁻¹ = 4 + 10 = 1`; the family that sends every stated tangle to `1` is not a quantum trace
for this `w`. -/
theorem exists_family_not_isQuantumTrace_zmod :
    ∃ (w : (ZMod 13)ˣ) (Tr : Family (ZMod 13) w),
      (w : ZMod 13) = 6 ∧ ¬ IsQuantumTrace w Tr := by
  have : Fact (1 < 13) := ⟨by norm_num⟩
  obtain ⟨Tr, -, hTr⟩ := exists_family_not_isQuantumTrace (R := ZMod 13)
    ⟨6, 11, by decide, by decide⟩ (by decide)
  exact ⟨_, Tr, rfl, hTr⟩

end Augmentation

/-! ### The State Sum Property -/

section StateSum

open Surface Surface.IdealTriangulation Set
open scoped TensorProduct

universe u

variable {R : Type*} [CommRing R] {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S₁ S₂ S : Type u}
  [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁] [TopologicalSpace S₂]
  [ChartedSpace H S₂] [IsManifold I ∞ S₂] [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {j₁ : S₁ → S} {j₂ : S₂ → S} (f₁ : StatedSurfaceTangle I S₁ → M₁)
  (f₂ : StatedSurfaceTangle I S₂ → M₂) {K : StatedSurfaceTangle I S}

/-- **The state sum over a finite set of states.**  If the pairs of stated tangles that glue to
the stated tangle `K` are exactly the members of the finite set `s`, the state sum of `K` is the
sum over `s` of the tensors of the values on the two pieces. -/
theorem stateSum_eq_sum
    (s : Finset (StatedSurfaceTangle I S₁ × StatedSurfaceTangle I S₂))
    (hs : ∀ K₁ K₂, StatedTangle.IsGluing j₁ j₂ K K₁ K₂ ↔ (K₁, K₂) ∈ s) :
    stateSum (R := R) j₁ j₂ f₁ f₂ K = ∑ q ∈ s, f₁ q.1 ⊗ₜ[R] f₂ q.2 := by
  rw [stateSum, ← finsum_mem_coe_finset]
  exact finsum_congr fun q => by simp only [hs q.1 q.2, Finset.mem_coe]

/-- **The state sums are finite sums.**  The pairs of stated tangles
that glue to a stated tangle `K` are the members of a finite set `s`, and the state sum of `K`
is the sum over `s`: the value `0` that a `finsum` takes on an infinite family is never used. -/
theorem exists_finset_stateSum_eq_sum :
    ∃ s : Finset (StatedSurfaceTangle I S₁ × StatedSurfaceTangle I S₂),
      (∀ K₁ K₂, StatedTangle.IsGluing j₁ j₂ K K₁ K₂ ↔ (K₁, K₂) ∈ s) ∧
      stateSum (R := R) j₁ j₂ f₁ f₂ K = ∑ q ∈ s, f₁ q.1 ⊗ₜ[R] f₂ q.2 := by
  have hs : ∀ K₁ K₂, StatedTangle.IsGluing j₁ j₂ K K₁ K₂ ↔
      (K₁, K₂) ∈ (StatedTangle.finite_setOf_isGluing j₁ j₂ K).toFinset :=
    fun K₁ K₂ => by rw [Set.Finite.mem_toFinset]; rfl
  exact ⟨_, hs, stateSum_eq_sum f₁ f₂ _ hs⟩

/-- **The state sum in a larger tensor product.**  Two linear maps `g₁`, `g₂` send the state sum
of `f₁`, `f₂` to the state sum of `g₁ ∘ f₁`, `g₂ ∘ f₂`.  So a state sum of elements of two
subalgebras can be read in their tensor product or, through the two inclusions, in the tensor
product of the two algebras. -/
theorem map_stateSum {N₁ N₂ : Type*} [AddCommMonoid N₁] [Module R N₁]
    [AddCommMonoid N₂] [Module R N₂] (g₁ : M₁ →ₗ[R] N₁) (g₂ : M₂ →ₗ[R] N₂) :
    TensorProduct.map g₁ g₂ (stateSum (R := R) j₁ j₂ f₁ f₂ K) =
      stateSum (R := R) j₁ j₂ (fun L₁ => g₁ (f₁ L₁)) (fun L₂ => g₂ (f₂ L₂)) K := by
  obtain ⟨s, hs, e⟩ := exists_finset_stateSum_eq_sum (R := R) f₁ f₂ (j₁ := j₁) (j₂ := j₂) (K := K)
  rw [e, stateSum_eq_sum _ _ s hs, map_sum]
  exact Finset.sum_congr rfl fun q _ => TensorProduct.map_tmul g₁ g₂ _ _

/-- **Two compatible states.**  If exactly two different pairs `(K₁, K₂)` and `(K₁', K₂')` of
stated tangles glue to `K`, the state sum of `K` is `f₁ K₁ ⊗ f₂ K₂ + f₁ K₁' ⊗ f₂ K₂'`. -/
theorem stateSum_eq_add {K₁ K₁' : StatedSurfaceTangle I S₁}
    {K₂ K₂' : StatedSurfaceTangle I S₂} (hne : (K₁, K₂) ≠ (K₁', K₂'))
    (hs : ∀ T₁ T₂, StatedTangle.IsGluing j₁ j₂ K T₁ T₂ ↔
      (T₁, T₂) = (K₁, K₂) ∨ (T₁, T₂) = (K₁', K₂')) :
    stateSum (R := R) j₁ j₂ f₁ f₂ K = f₁ K₁ ⊗ₜ[R] f₂ K₂ + f₁ K₁' ⊗ₜ[R] f₂ K₂' := by
  classical
  rw [stateSum_eq_sum f₁ f₂ {(K₁, K₂), (K₁', K₂')} (fun T₁ T₂ => by simp [hs]),
    Finset.sum_pair hne]

/-- **One compatible state.**  If `(K₁, K₂)` is the only pair of stated tangles that glues to
`K`, as it is when `K` does not meet the image of the glued boundary components, the state sum
of `K` is `f₁ K₁ ⊗ f₂ K₂`. -/
theorem stateSum_eq_tmul {K₁ : StatedSurfaceTangle I S₁}
    {K₂ : StatedSurfaceTangle I S₂}
    (hs : ∀ T₁ T₂, StatedTangle.IsGluing j₁ j₂ K T₁ T₂ ↔ (T₁, T₂) = (K₁, K₂)) :
    stateSum (R := R) j₁ j₂ f₁ f₂ K = f₁ K₁ ⊗ₜ[R] f₂ K₂ := by
  classical
  rw [stateSum_eq_sum f₁ f₂ {(K₁, K₂)} (fun T₁ T₂ => by simp [hs]), Finset.sum_singleton]

omit [IsManifold I ∞ S] in
/-- A stated tangle without points is the empty tangle. -/
theorem eq_empty_of_bands_eq_empty {L : Type*} {X : Set S} (T : StatedTangle I X L)
    (hT : T.1.1 = ∅) : T = StatedTangle.empty I X L := by
  obtain ⟨n, m, c, a, σ, -, hB, he⟩ := T.2
  refine Subtype.ext (Prod.ext hT (funext fun l => ?_))
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  have hp' : p ∈ T.1.1 := by
    rw [he] at hp
    rw [hB]
    obtain ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hp
    · exact Or.inr (Set.mem_iUnion.2 ⟨j, (0, s), ⟨Set.left_mem_Icc.2 zero_le_one, hs⟩, rfl⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨j, (1, s), ⟨Set.right_mem_Icc.2 zero_le_one, hs⟩, rfl⟩)
  rw [hT] at hp'
  exact hp'

/-- **The state sum of the empty tangle.**  When the maps glue the two surfaces along a boundary
component of each, the only pair of stated tangles that glues to the empty tangle is the pair of
empty tangles, and the state sum of the empty tangle has this one term. -/
theorem stateSum_empty (hj : IsBoundaryGluing I j₁ j₂) :
    stateSum (R := R) j₁ j₂ f₁ f₂ (StatedTangle.empty I (I.boundary S) ℤˣ) =
      f₁ (StatedTangle.empty I (I.boundary S₁) ℤˣ) ⊗ₜ[R]
        f₂ (StatedTangle.empty I (I.boundary S₂) ℤˣ) := by
  refine stateSum_eq_tmul f₁ f₂ fun T₁ T₂ => ⟨?_, ?_⟩
  · rintro ⟨-, h1, h2, -⟩
    exact Prod.ext (eq_empty_of_bands_eq_empty T₁ h1) (eq_empty_of_bands_eq_empty T₂ h2)
  · intro hT
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hT
    exact ⟨hj, rfl, rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl⟩

end StateSum

/-! ### The state sum of the arc across a strip -/

section Strip

open Set TangleGluingSanity
open scoped TensorProduct

/-- The stated tangles of the thickened strip `[0, 1] × ℝ`. -/
abbrev StripTangle : Type :=
  StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)

variable {R : Type*} [CommRing R] {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂]
  {j₁ j₂ : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ} {T : StripTangle}
  {T₁ T₂ : ℤˣ → StripTangle} {h₀ h₁ r : ℝ} {ε₀ ε₁ : ℤˣ}

/-- The compatible states of the arc across the strip, cut along the middle line: the pairs of
stated tangles of the two halves that glue to the arc from height `h₀` with label `ε₀` to height
`h₁` with label `ε₁` are the pairs of half arcs with the same label `μ` at the middle point, one
pair for every label `μ`. -/
theorem isGluing_strip_iff_exists
    (hj₁ : ∀ z, ((j₁ z).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j₁ z).2 = z.2)
    (hj₂ : ∀ z, ((j₂ z).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j₂ z).2 = z.2) (hr : 0 < r)
    (hT : IsStripArc T.1.1 T.1.2 h₀ h₁ r ε₀ ε₁)
    (hT₁ : ∀ μ, IsStripArc (T₁ μ).1.1 (T₁ μ).1.2 h₀ ((h₀ + h₁) / 2) r ε₀ μ)
    (hT₂ : ∀ μ, IsStripArc (T₂ μ).1.1 (T₂ μ).1.2 ((h₀ + h₁) / 2) h₁ r μ ε₁)
    (K₁ K₂ : StripTangle) :
    StatedTangle.IsGluing j₁ j₂ T K₁ K₂ ↔ ∃ μ, K₁ = T₁ μ ∧ K₂ = T₂ μ := by
  have e₁ : ∀ μ, T₁ μ = stripTangle h₀ ((h₀ + h₁) / 2) r hr ε₀ μ :=
    fun μ => eq_stripTangle hr (hT₁ μ).1 (hT₁ μ).2
  have e₂ : ∀ μ, T₂ μ = stripTangle ((h₀ + h₁) / 2) h₁ r hr μ ε₁ :=
    fun μ => eq_stripTangle hr (hT₂ μ).1 (hT₂ μ).2
  rw [eq_stripLeft hj₁, eq_stripRight hj₂, eq_stripTangle hr hT.1 hT.2]
  constructor
  · intro h
    obtain ⟨μ₀, μ₁, rfl⟩ := exists_eq_stripTangle_of_bands_eq hr ε₀ ε₀ K₁
      (h.2.1.trans (stripTangle_bands_left hr ε₀ ε₁ ε₀ ε₀).symm)
    obtain ⟨ν₀, ν₁, rfl⟩ := exists_eq_stripTangle_of_bands_eq hr ε₁ ε₁ K₂
      (h.2.2.1.trans (stripTangle_bands_right hr ε₀ ε₁ ε₁ ε₁).symm)
    obtain ⟨rfl, rfl, rfl⟩ := (isGluing_stripTangle_iff hr ε₀ ε₁ μ₀ μ₁ ν₀ ν₁).1 h
    exact ⟨μ₁, (e₁ μ₁).symm, (e₂ μ₁).symm⟩
  · rintro ⟨μ, rfl, rfl⟩
    rw [e₁, e₂]
    exact isGluing_stripTangle hr ε₀ μ ε₁

/-- **The state sum of the arc across the strip.**  Let `j₁` and `j₂` be the maps of the strip
`[0, 1] × ℝ` onto its left and right halves, `(x, y) ↦ (x / 2, y)` and
`(x, y) ↦ ((x + 1) / 2, y)`, let `T` be the arc across the strip from height `h₀` with label
`ε₀` to height `h₁` with label `ε₁`, and for every label `μ` let `T₁ μ` be the arc from `h₀`
with label `ε₀` to the middle height with label `μ`, and `T₂ μ` the arc from the middle height
with label `μ` to `h₁` with label `ε₁`.  Then the state sum of `T` is the sum of the
`f₁ (T₁ μ) ⊗ f₂ (T₂ μ)` over all labels `μ`: the middle point, where the arc is cut, takes every
state, the same one on both sides. -/
theorem stateSum_strip
    (hj₁ : ∀ z, ((j₁ z).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j₁ z).2 = z.2)
    (hj₂ : ∀ z, ((j₂ z).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j₂ z).2 = z.2) (hr : 0 < r)
    (hT : IsStripArc T.1.1 T.1.2 h₀ h₁ r ε₀ ε₁)
    (hT₁ : ∀ μ, IsStripArc (T₁ μ).1.1 (T₁ μ).1.2 h₀ ((h₀ + h₁) / 2) r ε₀ μ)
    (hT₂ : ∀ μ, IsStripArc (T₂ μ).1.1 (T₂ μ).1.2 ((h₀ + h₁) / 2) h₁ r μ ε₁)
    (f₁ : StripTangle → M₁) (f₂ : StripTangle → M₂) :
    stateSum (R := R) j₁ j₂ f₁ f₂ T = ∑ μ, f₁ (T₁ μ) ⊗ₜ[R] f₂ (T₂ μ) := by
  classical
  have hinj : Function.Injective fun μ => (T₁ μ, T₂ μ) := by
    intro μ μ' h
    have h1 : T₁ μ = T₁ μ' := congrArg Prod.fst h
    rw [eq_stripTangle hr (hT₁ μ).1 (hT₁ μ).2, eq_stripTangle hr (hT₁ μ').1 (hT₁ μ').2,
      stripTangle_eq_stripTangle_iff] at h1
    exact h1.2
  rw [stateSum_eq_sum f₁ f₂ (Finset.univ.image fun μ => (T₁ μ, T₂ μ)) fun K₁ K₂ => by
      rw [isGluing_strip_iff_exists hj₁ hj₂ hr hT hT₁ hT₂, Finset.mem_image]
      exact ⟨fun ⟨μ, h₁, h₂⟩ => ⟨μ, Finset.mem_univ _, by rw [h₁, h₂]⟩,
        fun ⟨μ, _, h⟩ => ⟨μ, (Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩⟩,
    Finset.sum_image fun a _ b _ h => hinj h]

/-- **A real state sum with two terms.**  The maps onto the two halves of the strip and the
arcs across the strip and across its halves exist, for the labels `+1` and `-1`; the state sum
of the arc across the strip has the two terms of the states `+1` and `-1` of its middle point. -/
theorem exists_stateSum_strip (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    ∃ (j₁ j₂ : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) (T : StripTangle)
      (T₁ T₂ : ℤˣ → StripTangle),
      (∀ z, ((j₁ z).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j₁ z).2 = z.2) ∧
      (∀ z, ((j₂ z).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j₂ z).2 = z.2) ∧
      IsStripArc T.1.1 T.1.2 h₀ h₁ r ε₀ ε₁ ∧
      (∀ μ, IsStripArc (T₁ μ).1.1 (T₁ μ).1.2 h₀ ((h₀ + h₁) / 2) r ε₀ μ) ∧
      (∀ μ, IsStripArc (T₂ μ).1.1 (T₂ μ).1.2 ((h₀ + h₁) / 2) h₁ r μ ε₁) ∧
      ∀ (f₁ : StripTangle → M₁) (f₂ : StripTangle → M₂),
        stateSum (R := R) j₁ j₂ f₁ f₂ T =
          f₁ (T₁ 1) ⊗ₜ[R] f₂ (T₂ 1) + f₁ (T₁ (-1)) ⊗ₜ[R] f₂ (T₂ (-1)) := by
  refine ⟨stripLeft, stripRight, stripTangle h₀ h₁ r hr ε₀ ε₁,
    fun μ => stripTangle h₀ ((h₀ + h₁) / 2) r hr ε₀ μ,
    fun μ => stripTangle ((h₀ + h₁) / 2) h₁ r hr μ ε₁, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    isStripArc_stripTangle _ _ r hr ε₀ ε₁, fun μ => isStripArc_stripTangle _ _ r hr ε₀ μ,
    fun μ => isStripArc_stripTangle _ _ r hr μ ε₁, fun f₁ f₂ => ?_⟩
  have h := stateSum_strip (R := R) (j₁ := stripLeft) (j₂ := stripRight)
    (T₁ := fun μ => stripTangle h₀ ((h₀ + h₁) / 2) r hr ε₀ μ)
    (T₂ := fun μ => stripTangle ((h₀ + h₁) / 2) h₁ r hr μ ε₁) (fun _ => ⟨rfl, rfl⟩)
    (fun _ => ⟨rfl, rfl⟩) hr (isStripArc_stripTangle _ _ r hr ε₀ ε₁)
    (fun μ => isStripArc_stripTangle _ _ r hr ε₀ μ)
    (fun μ => isStripArc_stripTangle _ _ r hr μ ε₁) f₁ f₂
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [huniv, Finset.sum_pair (by decide)] at h
  exact h

end Strip

/-! ### The state sum of the arc across a strip glued from the disjoint union of two strips -/

section SelfStrip

open Set TangleGluingSanity

/-- The stated tangles of the thickened disjoint union of two strips `[0, 1] × ℝ`. -/
abbrev SumStripTangle : Type :=
  StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))

variable {M : Type*} [AddCommMonoid M]
  {j : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ) → Icc (0 : ℝ) 1 × ℝ} {T : StripTangle}
  {T₁₂ : ℤˣ → SumStripTangle} {h₀ h₁ r : ℝ} {ε₀ ε₁ : ℤˣ}

/-- A stated tangle of the two strips whose parts over the two strips are arcs across them is
the tangle of these two arcs. -/
theorem eq_sumStripTangle {K : SumStripTangle} {a₀ a₁ b₀ b₁ : ℝ} {δ₀ δ₁ δ₂ δ₃ : ℤˣ} (hr : 0 < r)
    (hl : IsStripArc (Prod.map Sum.inl id ⁻¹' K.1.1) (fun l => Prod.map Sum.inl id ⁻¹' K.1.2 l)
      a₀ a₁ r δ₀ δ₁)
    (hr' : IsStripArc (Prod.map Sum.inr id ⁻¹' K.1.1) (fun l => Prod.map Sum.inr id ⁻¹' K.1.2 l)
      b₀ b₁ r δ₂ δ₃) :
    K = sumStripTangle a₀ a₁ b₀ b₁ r hr δ₀ δ₁ δ₂ δ₃ := by
  refine Subtype.ext (Prod.ext (Set.ext ?_) (funext fun l => Set.ext ?_))
  · rintro ⟨z | z, x⟩
    · rw [mem_sumStripTangle_bands_inl, mem_stripTangle_bands]
      exact Set.ext_iff.1 hl.1 (z, x)
    · rw [mem_sumStripTangle_bands_inr, mem_stripTangle_bands]
      exact Set.ext_iff.1 hr'.1 (z, x)
  · rintro ⟨z | z, x⟩
    · rw [mem_sumStripTangle_ends_inl, mem_stripTangle_ends]
      exact Set.ext_iff.1 (hl.2 l) (z, x)
    · rw [mem_sumStripTangle_ends_inr, mem_stripTangle_ends]
      exact Set.ext_iff.1 (hr'.2 l) (z, x)

/-- The parts over the two strips of the tangle of two arcs are the two arcs. -/
theorem isStripArc_sumStripTangle (a₀ a₁ b₀ b₁ : ℝ) (hr : 0 < r) (δ₀ δ₁ δ₂ δ₃ : ℤˣ) :
    IsStripArc (Prod.map Sum.inl id ⁻¹' (sumStripTangle a₀ a₁ b₀ b₁ r hr δ₀ δ₁ δ₂ δ₃).1.1)
        (fun l => Prod.map Sum.inl id ⁻¹' (sumStripTangle a₀ a₁ b₀ b₁ r hr δ₀ δ₁ δ₂ δ₃).1.2 l)
        a₀ a₁ r δ₀ δ₁ ∧
      IsStripArc (Prod.map Sum.inr id ⁻¹' (sumStripTangle a₀ a₁ b₀ b₁ r hr δ₀ δ₁ δ₂ δ₃).1.1)
        (fun l => Prod.map Sum.inr id ⁻¹' (sumStripTangle a₀ a₁ b₀ b₁ r hr δ₀ δ₁ δ₂ δ₃).1.2 l)
        b₀ b₁ r δ₂ δ₃ :=
  ⟨⟨Set.ext fun q => (mem_sumStripTangle_bands_inl hr δ₀ δ₁ δ₂ δ₃ q.1 q.2).trans
      (mem_stripTangle_bands hr δ₀ δ₁ q),
    fun l => Set.ext fun q => (mem_sumStripTangle_ends_inl hr δ₀ δ₁ δ₂ δ₃ l q.1 q.2).trans
      (mem_stripTangle_ends hr δ₀ δ₁ l q)⟩,
   ⟨Set.ext fun q => (mem_sumStripTangle_bands_inr hr δ₀ δ₁ δ₂ δ₃ q.1 q.2).trans
      (mem_stripTangle_bands hr δ₂ δ₃ q),
    fun l => Set.ext fun q => (mem_sumStripTangle_ends_inr hr δ₀ δ₁ δ₂ δ₃ l q.1 q.2).trans
      (mem_stripTangle_ends hr δ₂ δ₃ l q)⟩⟩

/-- The compatible states of the arc across the strip, for the strip glued from the disjoint
union of two strips: the stated tangles of the two strips that glue to the arc from height `h₀`
with label `ε₀` to height `h₁` with label `ε₁` are the tangles of the two half arcs with the
same label `μ` at the two ends that are glued to each other, one for every label `μ`. -/
theorem isSelfGluing_strip_iff_exists
    (hjl : ∀ z, ((j (Sum.inl z)).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j (Sum.inl z)).2 = z.2)
    (hjr : ∀ z, ((j (Sum.inr z)).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j (Sum.inr z)).2 = z.2)
    (hr : 0 < r) (hT : IsStripArc T.1.1 T.1.2 h₀ h₁ r ε₀ ε₁)
    (hl : ∀ μ, IsStripArc (Prod.map Sum.inl id ⁻¹' (T₁₂ μ).1.1)
      (fun l => Prod.map Sum.inl id ⁻¹' (T₁₂ μ).1.2 l) h₀ ((h₀ + h₁) / 2) r ε₀ μ)
    (hr' : ∀ μ, IsStripArc (Prod.map Sum.inr id ⁻¹' (T₁₂ μ).1.1)
      (fun l => Prod.map Sum.inr id ⁻¹' (T₁₂ μ).1.2 l) ((h₀ + h₁) / 2) h₁ r μ ε₁)
    (K : SumStripTangle) :
    StatedTangle.IsSelfGluing j T K ↔ ∃ μ, K = T₁₂ μ := by
  constructor
  · intro h
    -- the bands of `K` are those of the tangle of the two half arcs
    have h₀' := (isSelfGluing_strip_iff hjl hjr hr hT (hl ε₀) (hr' ε₀)).2 ⟨rfl, rfl, rfl⟩
    have hB : K.1.1 = (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr
        ε₀ ε₀ ε₀ ε₁).1.1 := by
      rw [h.2.1, ← h₀'.2.1, eq_sumStripTangle hr (hl ε₀) (hr' ε₀)]
    obtain ⟨σ, hσ⟩ := K.exists_labels_of_bands_eq
      (isTangleParam_sumPath (a₀ := h₀) (a₁ := (h₀ + h₁) / 2) (b₀ := (h₀ + h₁) / 2) (b₁ := h₁) hr
        (fun i : Fin 0 => i.elim0)) hB
    have hK : K = sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr
        (σ 0 false) (σ 0 true) (σ 1 false) (σ 1 true) := by
      have e : (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr
          (σ 0 false) (σ 0 true) (σ 1 false) (σ 1 true)).1.2 =
          bandEnds (fun j : Fin 2 => verticalBand (sumPath j)
            (sumHeight h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ j) r)
            (fun j b => if j = 0 then (bif b then σ 0 true else σ 0 false)
              else (bif b then σ 1 true else σ 1 false)) := rfl
      refine Subtype.ext (Prod.ext hB (hσ.trans ?_))
      rw [e]
      congr 1
      funext i b
      fin_cases i <;> cases b <;> rfl
    have hs := isStripArc_sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ hr
      (σ 0 false) (σ 0 true) (σ 1 false) (σ 1 true)
    rw [hK] at h
    obtain ⟨e₀, e₁, e⟩ := (isSelfGluing_strip_iff hjl hjr hr hT hs.1 hs.2).1 h
    refine ⟨σ 0 true, ?_⟩
    rw [hK, eq_sumStripTangle hr (hl (σ 0 true)) (hr' (σ 0 true)), e₀, e₁, ← e]
  · rintro ⟨μ, rfl⟩
    exact (isSelfGluing_strip_iff hjl hjr hr hT (hl μ) (hr' μ)).2 ⟨rfl, rfl, rfl⟩

/-- **The state sum of the arc across a strip glued to itself.**  Let `j` map the disjoint union
of two strips `[0, 1] × ℝ` onto the strip, the first onto the left half by
`(x, y) ↦ (x / 2, y)` and the second onto the right half by `(x, y) ↦ ((x + 1) / 2, y)`, let `T`
be the arc across the strip from height `h₀` with label `ε₀` to height `h₁` with label `ε₁`,
and for every label `μ` let `T₁₂ μ` be the tangle of the two half arcs: over the first strip the
arc from `h₀` with label `ε₀` to the middle height with label `μ`, over the second strip the arc
from the middle height with label `μ` to `h₁` with label `ε₁`.  Then the state sum of `T` is the
sum of the `f (T₁₂ μ)` over all labels `μ`. -/
theorem selfStateSum_strip
    (hjl : ∀ z, ((j (Sum.inl z)).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j (Sum.inl z)).2 = z.2)
    (hjr : ∀ z, ((j (Sum.inr z)).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j (Sum.inr z)).2 = z.2)
    (hr : 0 < r) (hT : IsStripArc T.1.1 T.1.2 h₀ h₁ r ε₀ ε₁)
    (hl : ∀ μ, IsStripArc (Prod.map Sum.inl id ⁻¹' (T₁₂ μ).1.1)
      (fun l => Prod.map Sum.inl id ⁻¹' (T₁₂ μ).1.2 l) h₀ ((h₀ + h₁) / 2) r ε₀ μ)
    (hr' : ∀ μ, IsStripArc (Prod.map Sum.inr id ⁻¹' (T₁₂ μ).1.1)
      (fun l => Prod.map Sum.inr id ⁻¹' (T₁₂ μ).1.2 l) ((h₀ + h₁) / 2) h₁ r μ ε₁)
    (f : SumStripTangle → M) :
    selfStateSum j f T = ∑ μ, f (T₁₂ μ) := by
  classical
  have hinj : Function.Injective T₁₂ := by
    intro μ μ' h
    have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hm : (((⟨1, z1⟩, 0), (h₀ + h₁) / 2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
        Prod.map Sum.inl id ⁻¹' (T₁₂ μ).1.2 μ :=
      (Set.ext_iff.1 ((hl μ).2 μ) _).2 ⟨rfl, Or.inr ⟨rfl, rfl, by simp [hr.le]⟩⟩
    rw [h] at hm
    rcases ((Set.ext_iff.1 ((hl μ').2 μ) _).1 hm).2 with ⟨-, e, -⟩ | ⟨e, -, -⟩
    · simp at e
    · exact e.symm
  have hs : {K : SumStripTangle | StatedTangle.IsSelfGluing j T K} =
      ↑(Finset.univ.image T₁₂) := by
    ext K
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range]
    rw [isSelfGluing_strip_iff_exists hjl hjr hr hT hl hr']
    exact ⟨fun ⟨μ, h⟩ => ⟨μ, h.symm⟩, fun ⟨μ, h⟩ => ⟨μ, h.symm⟩⟩
  have h := finsum_mem_coe_finset (f := f) (s := Finset.univ.image T₁₂)
  rw [← hs] at h
  exact h.trans (Finset.sum_image fun a _ b _ h => hinj h)

/-- **A real state sum of a self-gluing with two terms.**  The map of two strips onto the halves
of one strip, the arc across the strip and the tangles of its two half arcs exist, for the
labels `+1` and `-1`; the state sum of the arc has the two terms of the states `+1` and `-1` of
the two ends that are glued to each other. -/
theorem exists_selfStateSum_strip (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    ∃ (j : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ) → Icc (0 : ℝ) 1 × ℝ) (T : StripTangle)
      (T₁₂ : ℤˣ → SumStripTangle),
      (∀ z, ((j (Sum.inl z)).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j (Sum.inl z)).2 = z.2) ∧
      (∀ z, ((j (Sum.inr z)).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j (Sum.inr z)).2 = z.2) ∧
      IsStripArc T.1.1 T.1.2 h₀ h₁ r ε₀ ε₁ ∧
      (∀ μ, IsStripArc (Prod.map Sum.inl id ⁻¹' (T₁₂ μ).1.1)
        (fun l => Prod.map Sum.inl id ⁻¹' (T₁₂ μ).1.2 l) h₀ ((h₀ + h₁) / 2) r ε₀ μ) ∧
      (∀ μ, IsStripArc (Prod.map Sum.inr id ⁻¹' (T₁₂ μ).1.1)
        (fun l => Prod.map Sum.inr id ⁻¹' (T₁₂ μ).1.2 l) ((h₀ + h₁) / 2) h₁ r μ ε₁) ∧
      ∀ f : SumStripTangle → M, selfStateSum j f T = f (T₁₂ 1) + f (T₁₂ (-1)) := by
  refine ⟨Sum.elim stripLeft stripRight, stripTangle h₀ h₁ r hr ε₀ ε₁,
    fun μ => sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr ε₀ μ μ ε₁,
    fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, isStripArc_stripTangle _ _ r hr ε₀ ε₁,
    fun μ => (isStripArc_sumStripTangle _ _ _ _ hr ε₀ μ μ ε₁).1,
    fun μ => (isStripArc_sumStripTangle _ _ _ _ hr ε₀ μ μ ε₁).2, fun f => ?_⟩
  have h := selfStateSum_strip (j := Sum.elim stripLeft stripRight)
    (T₁₂ := fun μ => sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr ε₀ μ μ ε₁)
    (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) hr (isStripArc_stripTangle _ _ r hr ε₀ ε₁)
    (fun μ => (isStripArc_sumStripTangle _ _ _ _ hr ε₀ μ μ ε₁).1)
    (fun μ => (isStripArc_sumStripTangle _ _ _ _ hr ε₀ μ μ ε₁).2) f
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [huniv, Finset.sum_pair (by decide)] at h
  exact h

end SelfStrip

/-! ### The state sum along a gluing of triangulated surfaces, and for a surface glued to itself -/

section Triangulated

open Surface Surface.IdealTriangulation
open scoped TensorProduct

universe u v t

variable {R : Type*} [CommRing R] {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] {S₁ S₂ S : Type u} [TopologicalSpace S₁]
  [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂]
  [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {F₁ F₂ F : Type v}
  {E₁ E₂ E : Type t}
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam₂ : IdealTriangulation S₂ F₂ E₂}
  {lam : IdealTriangulation S F E}

/-- **The state sum of the empty tangle along a gluing of triangulated surfaces.**  When the
triangulated surface `(S, lam)` is obtained by gluing `(S₁, lam₁)` and `(S₂, lam₂)` along an
edge, the state sum of the empty tangle is the tensor of the values on the empty tangles of the
two pieces.  So for a family of homomorphisms of algebras, which send the class `1` of the empty
tangle to `1`, this instance of the State Sum Property says that `G.chekhovFockHom w` sends `1` to
`1 ⊗ 1`, as every homomorphism of algebras does: the property does not contradict itself
there. -/
theorem stateSum_empty_of_gluing (G : Gluing lam₁ lam₂ lam)
    (f₁ : StatedSurfaceTangle (𝓡∂ 2) S₁ → M₁)
    (f₂ : StatedSurfaceTangle (𝓡∂ 2) S₂ → M₂) :
    stateSum (R := R) G.map₁ G.map₂ f₁ f₂ (StatedTangle.empty (𝓡∂ 2) _ ℤˣ) =
      f₁ (StatedTangle.empty (𝓡∂ 2) _ ℤˣ) ⊗ₜ[R] f₂ (StatedTangle.empty (𝓡∂ 2) _ ℤˣ) :=
  stateSum_empty f₁ f₂ G.boundaryGluing

variable {M : Type*} [AddCommMonoid M] {j : S₁ → S}
  (f : StatedSurfaceTangle (𝓡∂ 2) S₁ → M)
  {K : StatedSurfaceTangle (𝓡∂ 2) S}

omit [ChartedSpace (EuclideanHalfSpace 2) S₂] [TopologicalSpace S₂] in
/-- **The state sum of a surface glued to itself, over a finite set of states.**  If the stated
tangles that glue to the stated tangle `K` are exactly the members of the finite set `s`, the
state sum of `K` is the sum of the values on the members of `s`. -/
theorem selfStateSum_eq_sum (s : Finset (StatedSurfaceTangle (𝓡∂ 2) S₁))
    (hs : ∀ K₁, StatedTangle.IsSelfGluing j K K₁ ↔ K₁ ∈ s) :
    selfStateSum j f K = ∑ q ∈ s, f q := by
  rw [selfStateSum, ← finsum_mem_coe_finset]
  exact finsum_congr fun q => by simp only [hs q, Finset.mem_coe]

omit [ChartedSpace (EuclideanHalfSpace 2) S₂] [TopologicalSpace S₂] in
/-- **The state sums of a surface glued to itself are finite sums.**  With finitely many labels,
the stated tangles that glue to a stated tangle `K` are the members of a finite set `s`, and the
state sum of `K` is the sum over `s`. -/
theorem exists_finset_selfStateSum_eq_sum :
    ∃ s : Finset (StatedSurfaceTangle (𝓡∂ 2) S₁),
      (∀ K₁, StatedTangle.IsSelfGluing j K K₁ ↔ K₁ ∈ s) ∧ selfStateSum j f K = ∑ q ∈ s, f q := by
  have hs : ∀ K₁, StatedTangle.IsSelfGluing j K K₁ ↔
      K₁ ∈ (StatedTangle.finite_setOf_isSelfGluing j K).toFinset :=
    fun K₁ => by rw [Set.Finite.mem_toFinset]; rfl
  exact ⟨_, hs, selfStateSum_eq_sum f _ hs⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S₂] [TopologicalSpace S₂] in
/-- **A surface glued to itself, two compatible states.**  If exactly two different stated
tangles `K₁`, `K₁'` glue to `K`, the state sum of `K` is `f K₁ + f K₁'`. -/
theorem selfStateSum_eq_add {K₁ K₁' : StatedSurfaceTangle (𝓡∂ 2) S₁}
    (hne : K₁ ≠ K₁') (hs : ∀ T, StatedTangle.IsSelfGluing j K T ↔ T = K₁ ∨ T = K₁') :
    selfStateSum j f K = f K₁ + f K₁' := by
  classical
  rw [selfStateSum_eq_sum f {K₁, K₁'} (fun T => by simp [hs]), Finset.sum_pair hne]

omit [ChartedSpace (EuclideanHalfSpace 2) S₂] [TopologicalSpace S₂] in
/-- **The state sum of the empty tangle for a surface glued to itself.**  When the triangulated
surface `(S, lam)` is obtained from `(S₁, lam₁)` by gluing two of its boundary edges, the only
stated tangle that glues to the empty tangle is the empty tangle, and the state sum of the empty
tangle is the value on the empty tangle. -/
theorem selfStateSum_empty_of_selfGluing (G : SelfGluing lam₁ lam) :
    selfStateSum G.map f (StatedTangle.empty (𝓡∂ 2) _ ℤˣ) = f (StatedTangle.empty (𝓡∂ 2) _ ℤˣ) := by
  classical
  rw [selfStateSum_eq_sum f {StatedTangle.empty (𝓡∂ 2) _ ℤˣ} (fun T => ?_), Finset.sum_singleton]
  rw [Finset.mem_singleton]
  refine ⟨fun hT => eq_empty_of_bands_eq_empty T hT.2.1, ?_⟩
  rintro rfl
  exact ⟨G.boundarySelfGluing, rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl⟩

end Triangulated

/-! ### The State Sum Property in the tensor product of the balanced algebras -/

section Balanced

open Surface Surface.IdealTriangulation
open scoped TensorProduct

universe u

variable {R : Type*} [CommRing R] {w : Rˣ}

/-- **The State Sum Property read in the tensor product of the balanced algebras.**  The tensor
product of the balanced algebras of two triangulations is contained in the tensor product of
their Chekhov–Fock algebras, and for two families of balanced elements, such as the values of a
quantum trace on the stated tangles of two surfaces, an element `x` of the first tensor product
is their state sum exactly when its image is their state sum in the second.  So the State Sum
Property, which equates the image of `Tr [K]` under the embedding of a gluing with such a state
sum, is the same identity whether it is read in the one tensor product or in the other. -/
theorem map_val_eq_stateSum_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} {S₁ S₂ S : Type u}
    [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁] [TopologicalSpace S₂]
    [ChartedSpace H S₂] [IsManifold I ∞ S₂] [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] {j₁ : S₁ → S} {j₂ : S₂ → S} {F₁ F₂ E₁ E₂ : Type*} [Fintype F₁]
    [Fintype F₂] {side₁ : F₁ → Fin 3 → E₁} {side₂ : F₂ → Fin 3 → E₂}
    (f₁ : StatedSurfaceTangle I S₁ → ChekhovFock.balanced (R := R) w side₁)
    (f₂ : StatedSurfaceTangle I S₂ → ChekhovFock.balanced (R := R) w side₂)
    (K : StatedSurfaceTangle I S)
    (x : ChekhovFock.balanced (R := R) w side₁ ⊗[R] ChekhovFock.balanced (R := R) w side₂) :
    Algebra.TensorProduct.map (ChekhovFock.balanced (R := R) w side₁).val
          (ChekhovFock.balanced (R := R) w side₂).val x =
        stateSum j₁ j₂ (fun L₁ => (f₁ L₁ : ChekhovFock R w side₁))
          (fun L₂ => (f₂ L₂ : ChekhovFock R w side₂)) K ↔
      x = stateSum j₁ j₂ f₁ f₂ K := by
  have e : Algebra.TensorProduct.map (ChekhovFock.balanced (R := R) w side₁).val
        (ChekhovFock.balanced (R := R) w side₂).val (stateSum j₁ j₂ f₁ f₂ K) =
      stateSum j₁ j₂ (fun L₁ => (f₁ L₁ : ChekhovFock R w side₁))
        (fun L₂ => (f₂ L₂ : ChekhovFock R w side₂)) K :=
    map_stateSum f₁ f₂ (ChekhovFock.balanced (R := R) w side₁).val.toLinearMap
      (ChekhovFock.balanced (R := R) w side₂).val.toLinearMap
  rw [← e]
  exact (map_val_val_injective w side₁ side₂).eq_iff

end Balanced

/-! ### The arc across the diagonal of the square -/

section Square

open Surface Surface.IdealTriangulation Surface.IdealRealization MulOpposite
open scoped TensorProduct

/-- Every edge of the triangle is one side. -/
instance factSideLeTwoTriangleSide : Fact (SideLeTwo GluingSanity.triangleSide) :=
  ⟨by unfold SideLeTwo; decide⟩

/-- Every edge of the square cut by a diagonal is one or two sides. -/
instance factSideLeTwoSquareSide : Fact (SideLeTwo GluingSanity.squareSide) :=
  ⟨by unfold SideLeTwo; decide⟩

/-- The triangle, with its face indexed by `Fin 1`, is smoothly triangulated by itself. -/
theorem gluingTriangle_isSmooth :
    GluingSanity.triangle.IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
  IdealTriangulationSmoothSanity.ofSide_isSmooth (side := GluingSanity.triangleSide) (by decide)

/-- The square is smoothly triangulated by its diagonal. -/
theorem square_isSmooth : GluingSanity.square.IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
  IdealTriangulationSmoothSanity.ofSide_isSmooth (side := GluingSanity.squareSide) (by decide)

/-- In the square, the sides `0` of the two triangles are glued, and their sides `1` are glued
to nothing. -/
theorem isCrossing_square : IsCrossing GluingSanity.squareSide 0 0 1 0 :=
  ⟨by decide, by decide, by unfold IsBoundarySide; decide, by unfold IsBoundarySide; decide⟩

/-- No side of the triangle is glued to another side. -/
theorem isBoundarySide_triangle (k : Fin 3) : IsBoundarySide GluingSanity.triangleSide 0 k := by
  unfold IsBoundarySide
  revert k
  decide

/-- The arc of the thickened square across the diagonal: it starts over the middle of the side
`1` of the first triangle, at the height `0` with state `ε₁`, goes around a vertex to the middle
of the diagonal, crosses it, and goes around a vertex of the second triangle to the middle of
its side `1`, where it ends at the height `1` with state `ε₂`.  Its height increases at constant
speed, and its framing is vertical. -/
noncomputable def squareArc (ε₁ ε₂ : ℤˣ) :
    StatedSurfaceTangle (𝓡∂ 2) (IdealRealization GluingSanity.squareSide) :=
  arcTangle (isCrossing_square.isTangleParam (h₀ := 0) (h₁ := 1) (r := 1 / 5) (by norm_num)
    (by norm_num)) ε₁ ε₂

/-- The lower piece of the arc across the diagonal: the arc of the thickened triangle around
the corner between the sides `1` and `0`, from the middle of the side `1`, at the height `0`
with state `ε`, to the middle of the side `0`, at the height `1 / 2` with state `μ`. -/
noncomputable def lowerArc (ε μ : ℤˣ) :
    StatedSurfaceTangle (𝓡∂ 2) (IdealRealization GluingSanity.triangleSide) :=
  arcTangle ((isFaceArc_cornerPath (k := 0) (isBoundarySide_triangle _)
    (isBoundarySide_triangle _)).isTangleParam (h₀ := 0) (h₁ := (0 + 1) / 2) (r := 1 / 5)
    (by norm_num) (by norm_num)) ε μ

/-- The upper piece of the arc across the diagonal: the arc of the thickened triangle around
the corner between the sides `1` and `0`, from the middle of the side `1`, at the height `1`
with state `ε`, to the middle of the side `0`, at the height `1 / 2` with state `μ`. -/
noncomputable def upperArc (ε μ : ℤˣ) :
    StatedSurfaceTangle (𝓡∂ 2) (IdealRealization GluingSanity.triangleSide) :=
  arcTangle ((isFaceArc_cornerPath (k := 0) (isBoundarySide_triangle _)
    (isBoundarySide_triangle _)).isTangleParam (h₀ := 1) (h₁ := (0 + 1) / 2) (r := 1 / 5)
    (by norm_num) (by norm_num)) ε μ

/-- The arc across the diagonal is a vertical arc from the middle of the side `1` of the first
triangle of the square, at the height `0`, to the middle of the side `1` of the second
triangle, at the height `1`. -/
theorem squareArc_isVerticalArc (ε₁ ε₂ : ℤˣ) :
    (squareArc ε₁ ε₂).IsVerticalArc
      (IdealRealization.mk GluingSanity.squareSide 0
        ⟨sideAt 1 (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, 0)
      (IdealRealization.mk GluingSanity.squareSide 1
        ⟨sideAt 1 (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, 1) ε₁ ε₂ := by
  have h : (squareArc ε₁ ε₂).IsVerticalArc _ _ ε₁ ε₂ :=
    isVerticalArc_arcTangle_verticalBand (by norm_num) _
      (isCrossing_square.injOn_crossCurve Fact.out) ε₁ ε₂
  rw [crossCurve_zero, crossCurve_one] at h
  convert h using 2 <;> norm_num

/-- The lower piece is a vertical arc of the triangle from the middle of the side `1`, at the
height `0`, to the middle of the side `0`, at the height `1 / 2`. -/
theorem lowerArc_isVerticalArc (ε μ : ℤˣ) :
    (lowerArc ε μ).IsVerticalArc
      (IdealRealization.mk GluingSanity.triangleSide 0
        ⟨sideAt 1 (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, 0)
      (IdealRealization.mk GluingSanity.triangleSide 0
        ⟨sideAt 0 (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, 1 / 2) ε μ := by
  have h : (lowerArc ε μ).IsVerticalArc _ _ ε μ :=
    isVerticalArc_arcTangle_verticalBand (by norm_num) _
      ((isFaceArc_cornerPath (isBoundarySide_triangle _)
        (isBoundarySide_triangle _)).injOn_faceCurve Fact.out) ε μ
  rw [faceCurve_cornerPath_zero, faceCurve_cornerPath_one] at h
  convert h using 2 <;> norm_num

/-- The upper piece is a vertical arc of the triangle from the middle of the side `1`, at the
height `1`, to the middle of the side `0`, at the height `1 / 2`. -/
theorem upperArc_isVerticalArc (ε μ : ℤˣ) :
    (upperArc ε μ).IsVerticalArc
      (IdealRealization.mk GluingSanity.triangleSide 0
        ⟨sideAt 1 (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, 1)
      (IdealRealization.mk GluingSanity.triangleSide 0
        ⟨sideAt 0 (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, 1 / 2) ε μ := by
  have h : (upperArc ε μ).IsVerticalArc _ _ ε μ :=
    isVerticalArc_arcTangle_verticalBand (by norm_num) _
      ((isFaceArc_cornerPath (isBoundarySide_triangle _)
        (isBoundarySide_triangle _)).injOn_faceCurve Fact.out) ε μ
  rw [faceCurve_cornerPath_zero, faceCurve_cornerPath_one] at h
  convert h using 2 <;> norm_num

/-- The lower pieces with the two states at the diagonal are different stated tangles. -/
theorem lowerArc_ne (ε : ℤˣ) : lowerArc ε 1 ≠ lowerArc ε (-1) := fun e =>
  absurd (VerticalArcSanity.label_eq (lowerArc_isVerticalArc ε 1)
    (e ▸ lowerArc_isVerticalArc ε (-1))).2 (by decide)

/-- **The compatible states of the arc across the diagonal.**  The square is cut along its
diagonal into two triangles.  The pairs of stated tangles of the two triangles that glue to the
arc across the diagonal are the pairs made of its lower piece and its upper piece, with the
states of the arc at its ends and one common state `μ` at the diagonal: two pairs. -/
theorem isGluing_squareArc_iff (ε₁ ε₂ : ℤˣ)
    (L₁ L₂ : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization GluingSanity.triangleSide)) :
    StatedTangle.IsGluing GluingSanity.squareGluing.map₁ GluingSanity.squareGluing.map₂
        (squareArc ε₁ ε₂) L₁ L₂ ↔ ∃ μ, L₁ = lowerArc ε₁ μ ∧ L₂ = upperArc ε₂ μ :=
  isGluing_crossArc_iff (side₁ := GluingSanity.triangleSide) (side₂ := GluingSanity.triangleSide)
    (side := GluingSanity.squareSide) (φ₁ := fun _ => 0) (φ₂ := fun _ => 1) (ψ₁ := ![0, 1, 2])
    (ψ₂ := ![0, 3, 4]) (f₁ := 0) (f₂ := 0) (k := 0) (l := 0) (by decide) (by decide) (by decide)
    (by decide) GluingSanity.squareGluing.boundaryGluing (by decide) isCrossing_square
    (isBoundarySide_triangle 0) (isBoundarySide_triangle 0) (by norm_num) _ _ _ ε₁ ε₂ L₁ L₂

variable {R : Type*} [CommRing R] {w : Rˣ} {Tr : Family R w}

/-- A quantum trace sends a vertical arc of the triangle with its face indexed by `Fin 1`, from
the middle of the side `k + 1`, with state `ε₁`, to the middle of the side `k`, with state `ε₂`,
to `cornerValue w _ 0 k ε₁ ε₂`, whatever the heights of its ends. -/
theorem tr_gluingTriangle_corner (hTr : IsQuantumTrace w Tr)
    {K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization GluingSanity.triangleSide)}
    {h₀ h₁ : ℝ} {ε₁ ε₂ : ℤˣ} (k : Fin 3)
    (hK : K.IsVerticalArc
      (IdealRealization.mk GluingSanity.triangleSide 0
        ⟨sideAt (k + 1) (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, h₀)
      (IdealRealization.mk GluingSanity.triangleSide 0
        ⟨sideAt k (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, h₁) ε₁ ε₂) :
    (Tr _ IdealRealization.orientation (Fin 1) (Fin 3) GluingSanity.triangle
        gluingTriangle_isSmooth (op (CoarseStatedSkein.mk _ R _ K)) :
      ChekhovFock R w GluingSanity.triangle.side) =
      cornerValue w GluingSanity.triangle.side 0 k ε₁ ε₂ :=
  hTr.2.2 _ _ (Fin 1) (Fin 3) GluingSanity.triangle gluingTriangle_isSmooth 0 (by decide) K _
    ⟨_, _, ε₁, ε₂, k, hK, Or.inl
      ⟨(GluingSanity.triangle.isSidePoint_faceMap_sideAt 0 (k + 1) (t := 1 / 2) (by norm_num)
          (by norm_num)).mem_edgeSet,
        (GluingSanity.triangle.isSidePoint_faceMap_sideAt 0 k (t := 1 / 2) (by norm_num)
          (by norm_num)).mem_edgeSet, rfl⟩⟩

/-- **The State Sum Property on the arc across the diagonal.**  A quantum trace sends the arc
of the square across its diagonal, with states `ε₁` and `ε₂`, after the embedding in the tensor
product of the algebras of the two triangles, to the sum over the two states `μ` of the tensors
of the values of the Elementary Cases for its two pieces:
`∑ μ, cornerValue (ε₁, μ) ⊗ cornerValue (ε₂, μ)`. -/
theorem chekhovFockHom_tr_squareArc (hTr : IsQuantumTrace w Tr) (ε₁ ε₂ : ℤˣ) :
    GluingSanity.squareGluing.chekhovFockHom w
        (Tr _ IdealRealization.orientation (Fin 2) (Fin 5) GluingSanity.square square_isSmooth
          (op (CoarseStatedSkein.mk _ R _ (squareArc ε₁ ε₂))) :
          ChekhovFock R w GluingSanity.square.side) =
      ∑ μ : ℤˣ,
        cornerValue w GluingSanity.triangle.side 0 0 ε₁ μ ⊗ₜ[R]
          cornerValue w GluingSanity.triangle.side 0 0 ε₂ μ := by
  have key := hTr.1 _ _ _ _ _ _ (Fin 1) (Fin 1) (Fin 2) (Fin 3) (Fin 3) (Fin 5)
    GluingSanity.triangle GluingSanity.triangle GluingSanity.square gluingTriangle_isSmooth
    gluingTriangle_isSmooth square_isSmooth GluingSanity.squareGluing
    (contMDiff_map (fun _ => 0) (by decide) ![0, 1, 2] (by decide) ∞)
    (preserves_map (fun _ => 0) (by decide) ![0, 1, 2] (by decide))
    (contMDiff_map (fun _ => 1) (by decide) ![0, 3, 4] (by decide) ∞)
    (preserves_map (fun _ => 1) (by decide) ![0, 3, 4] (by decide))
    (squareArc ε₁ ε₂) (lowerArc ε₁ 1) (upperArc ε₂ 1)
    ((isGluing_squareArc_iff ε₁ ε₂ _ _).2 ⟨1, rfl, rfl⟩)
  rw [stateSum_eq_add _ _ (K₁ := lowerArc ε₁ 1) (K₂ := upperArc ε₂ 1)
    (K₁' := lowerArc ε₁ (-1)) (K₂' := upperArc ε₂ (-1))
    (fun e => lowerArc_ne ε₁ (Prod.mk.inj e).1) fun L₁ L₂ => by
      rw [isGluing_squareArc_iff]
      constructor
      · rintro ⟨μ, rfl, rfl⟩
        rcases Int.units_eq_one_or μ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (e | e)
        · exact ⟨1, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩
        · exact ⟨-1, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩] at key
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [key, hu, Finset.sum_pair (by decide)]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· ⊗ₜ[R] ·)
      (tr_gluingTriangle_corner hTr 0 (lowerArc_isVerticalArc ε₁ 1))
      (tr_gluingTriangle_corner hTr 0 (upperArc_isVerticalArc ε₂ 1)))
    (congrArg₂ (· ⊗ₜ[R] ·)
      (tr_gluingTriangle_corner hTr 0 (lowerArc_isVerticalArc ε₁ (-1)))
      (tr_gluingTriangle_corner hTr 0 (upperArc_isVerticalArc ε₂ (-1))))

/-- A term of the state sum of the arc across the diagonal whose two factors are not `0` is the
image of a Weyl ordered monomial of the square: `[Z₁ ^ ε₁ Z₀ ^ μ] ⊗ [Z₁ ^ ε₂ Z₀ ^ μ]` is the
image of `[Z₀ ^ μ Z₁ ^ ε₁ Z₃ ^ ε₂]`. -/
theorem cornerValue_tmul_cornerValue (w : Rˣ) (μ ε₁ ε₂ : ℤˣ) (h₁ : ¬ (ε₁ = -1 ∧ μ = 1))
    (h₂ : ¬ (ε₂ = -1 ∧ μ = 1)) :
    cornerValue w GluingSanity.triangle.side 0 0 ε₁ μ ⊗ₜ[R]
        cornerValue w GluingSanity.triangle.side 0 0 ε₂ μ =
      GluingSanity.squareGluing.chekhovFockHom w
        (ChekhovFock.monomial w GluingSanity.square.side ![(μ : ℤ), ε₁, 0, ε₂, 0]) := by
  rw [GluingSanity.squareGluing.chekhovFockHom_monomial w]
  refine congrArg₂ (· ⊗ₜ[R] ·) ?_ ?_
  · simp only [cornerValue, if_neg h₁]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [GluingSanity.triangle, GluingSanity.triangleSide, ofSide,
      GluingSanity.squareGluing]
  · simp only [cornerValue, if_neg h₂]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [GluingSanity.triangle, GluingSanity.triangleSide, ofSide,
      GluingSanity.squareGluing]

/-- **The value of a quantum trace on the arc across the diagonal of the square.**  Let `Z₀` be
the generator of the diagonal and `Z₁`, `Z₃` those of the sides through which the arc enters and
leaves.  Every quantum trace sends the arc with states `ε₁`, `ε₂` to the Weyl ordered monomial
`[Z₀⁻¹ Z₁ ^ ε₁ Z₃ ^ ε₂]`, plus `[Z₀ Z₁ Z₃]` when both states are `+`: the State Sum Property
reduces the value to the Elementary Cases, the state `+` at the diagonal being compatible only
with the states `+` at both ends. -/
theorem tr_squareArc (hTr : IsQuantumTrace w Tr) (ε₁ ε₂ : ℤˣ) :
    (Tr _ IdealRealization.orientation (Fin 2) (Fin 5) GluingSanity.square square_isSmooth
        (op (CoarseStatedSkein.mk _ R _ (squareArc ε₁ ε₂))) :
      ChekhovFock R w GluingSanity.square.side) =
      ChekhovFock.monomial w GluingSanity.square.side ![-1, (ε₁ : ℤ), 0, ε₂, 0] +
        if ε₁ = 1 ∧ ε₂ = 1 then ChekhovFock.monomial w GluingSanity.square.side ![1, 1, 0, 1, 0]
        else 0 := by
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  have key := chekhovFockHom_tr_squareArc hTr ε₁ ε₂
  rw [hu, Finset.sum_pair (by decide),
    cornerValue_tmul_cornerValue w (-1) ε₁ ε₂ (by simp) (by simp)] at key
  by_cases h : ε₁ = 1 ∧ ε₂ = 1
  · obtain ⟨rfl, rfl⟩ := h
    rw [cornerValue_tmul_cornerValue w 1 1 1 (by decide) (by decide), ← map_add] at key
    rw [GluingSanity.squareGluing.chekhovFockHom_injective w key, if_pos ⟨rfl, rfl⟩, add_comm]
    rfl
  · have hz : cornerValue (R := R) w GluingSanity.triangle.side 0 0 (-1) 1 = 0 :=
      cornerValue_neg_pos w _ 0 0
    have h0 : cornerValue (R := R) w GluingSanity.triangle.side 0 0 ε₁ 1 ⊗ₜ[R]
        cornerValue (R := R) w GluingSanity.triangle.side 0 0 ε₂ 1 = 0 := by
      rcases Int.units_eq_one_or ε₁ with rfl | rfl
      · rcases Int.units_eq_one_or ε₂ with rfl | rfl
        · exact absurd ⟨rfl, rfl⟩ h
        · rw [hz, TensorProduct.tmul_zero]
      · rw [hz, TensorProduct.zero_tmul]
    rw [h0, zero_add] at key
    rw [GluingSanity.squareGluing.chekhovFockHom_injective w key, if_neg h, add_zero]
    rfl

/-! #### An arc of the square that does not meet the diagonal -/

/-- The sides `1` and `2` of the first triangle of the square are glued to nothing. -/
theorem isBoundarySide_square (k : Fin 3) (hk : k ≠ 0) :
    IsBoundarySide GluingSanity.squareSide 0 k := by
  unfold IsBoundarySide
  revert k
  decide

/-- The arc of the thickened square around the corner of its first triangle between the sides
`2` and `1`, which are two sides of the square: from the middle of the side `2`, at the height
`0` with state `ε₁`, to the middle of the side `1`, at the height `1` with state `ε₂`.  It does
not meet the diagonal. -/
noncomputable def squareCornerArc (ε₁ ε₂ : ℤˣ) :
    StatedSurfaceTangle (𝓡∂ 2) (IdealRealization GluingSanity.squareSide) :=
  arcTangle ((isFaceArc_cornerPath (side := GluingSanity.squareSide) (f := 0) (k := 1)
    (isBoundarySide_square _ (by decide)) (isBoundarySide_square _ (by decide))).isTangleParam
    (h₀ := 0) (h₁ := 1) (r := 1 / 5) (by norm_num) (by norm_num)) ε₁ ε₂

/-- The arc of the thickened triangle around the corner between the sides `2` and `1`, from the
middle of the side `2`, at the height `0` with state `ε₁`, to the middle of the side `1`, at the
height `1` with state `ε₂`. -/
noncomputable def triangleCornerArc (ε₁ ε₂ : ℤˣ) :
    StatedSurfaceTangle (𝓡∂ 2) (IdealRealization GluingSanity.triangleSide) :=
  arcTangle ((isFaceArc_cornerPath (k := 1) (isBoundarySide_triangle _)
    (isBoundarySide_triangle _)).isTangleParam (h₀ := 0) (h₁ := 1) (r := 1 / 5)
    (by norm_num) (by norm_num)) ε₁ ε₂

/-- The corner arc of the square is a vertical arc from the middle of the side `2` of the first
triangle, at the height `0`, to the middle of its side `1`, at the height `1`. -/
theorem squareCornerArc_isVerticalArc (ε₁ ε₂ : ℤˣ) :
    (squareCornerArc ε₁ ε₂).IsVerticalArc
      (IdealRealization.mk GluingSanity.squareSide 0
        ⟨sideAt 2 (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, 0)
      (IdealRealization.mk GluingSanity.squareSide 0
        ⟨sideAt 1 (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, 1) ε₁ ε₂ := by
  have h : (squareCornerArc ε₁ ε₂).IsVerticalArc _ _ ε₁ ε₂ :=
    isVerticalArc_arcTangle_verticalBand (by norm_num) _
      ((isFaceArc_cornerPath (isBoundarySide_square _ (by decide))
        (isBoundarySide_square _ (by decide))).injOn_faceCurve Fact.out) ε₁ ε₂
  rw [faceCurve_cornerPath_zero, faceCurve_cornerPath_one] at h
  convert h using 2 <;> first | rfl | norm_num

/-- The corner arc of the triangle is a vertical arc from the middle of the side `2`, at the
height `0`, to the middle of the side `1`, at the height `1`. -/
theorem triangleCornerArc_isVerticalArc (ε₁ ε₂ : ℤˣ) :
    (triangleCornerArc ε₁ ε₂).IsVerticalArc
      (IdealRealization.mk GluingSanity.triangleSide 0
        ⟨sideAt 2 (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, 0)
      (IdealRealization.mk GluingSanity.triangleSide 0
        ⟨sideAt 1 (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, 1) ε₁ ε₂ := by
  have h : (triangleCornerArc ε₁ ε₂).IsVerticalArc _ _ ε₁ ε₂ :=
    isVerticalArc_arcTangle_verticalBand (by norm_num) _
      ((isFaceArc_cornerPath (isBoundarySide_triangle _)
        (isBoundarySide_triangle _)).injOn_faceCurve Fact.out) ε₁ ε₂
  rw [faceCurve_cornerPath_zero, faceCurve_cornerPath_one] at h
  convert h using 2 <;> first | rfl | norm_num

/-- **The compatible states of an arc that does not meet the diagonal.**  When the square is cut
along its diagonal, exactly one pair of stated tangles of the two triangles glues to the corner
arc of the square: the same arc in the first triangle, with the same states, and the empty
tangle in the second triangle. -/
theorem isGluing_squareCornerArc_iff (ε₁ ε₂ : ℤˣ)
    (L₁ L₂ : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization GluingSanity.triangleSide)) :
    StatedTangle.IsGluing GluingSanity.squareGluing.map₁ GluingSanity.squareGluing.map₂
        (squareCornerArc ε₁ ε₂) L₁ L₂ ↔
      L₁ = triangleCornerArc ε₁ ε₂ ∧ L₂ = StatedTangle.empty (𝓡∂ 2) _ ℤˣ :=
  isGluing_faceArc_iff (side₁ := GluingSanity.triangleSide) (side₂ := GluingSanity.triangleSide)
    (side := GluingSanity.squareSide) (φ₁ := fun _ => 0) (φ₂ := fun _ => 1) (ψ₁ := ![0, 1, 2])
    (ψ₂ := ![0, 3, 4]) (f₁ := 0) (by decide) (by decide) (by decide)
    (by decide) GluingSanity.squareGluing.boundaryGluing (by decide)
    (isFaceArc_cornerPath (isBoundarySide_square _ (by decide))
      (isBoundarySide_square _ (by decide))) (by norm_num) _ _ ε₁ ε₂ L₁ L₂

/-- **The State Sum Property on an arc that does not meet the diagonal.**  The state sum has one
term: a quantum trace sends the corner arc of the square, after the embedding in the tensor
product of the algebras of the two triangles, to the tensor of the value of the Elementary Cases
for this arc in the first triangle and of `1`, the value of the empty tangle. -/
theorem chekhovFockHom_tr_squareCornerArc (hTr : IsQuantumTrace w Tr) (ε₁ ε₂ : ℤˣ) :
    GluingSanity.squareGluing.chekhovFockHom w
        (Tr _ IdealRealization.orientation (Fin 2) (Fin 5) GluingSanity.square square_isSmooth
          (op (CoarseStatedSkein.mk _ R _ (squareCornerArc ε₁ ε₂))) :
          ChekhovFock R w GluingSanity.square.side) =
      cornerValue w GluingSanity.triangle.side 0 1 ε₁ ε₂ ⊗ₜ[R] 1 := by
  rw [hTr.1 _ _ _ _ _ _ (Fin 1) (Fin 1) (Fin 2) (Fin 3) (Fin 3) (Fin 5)
    GluingSanity.triangle GluingSanity.triangle GluingSanity.square gluingTriangle_isSmooth
    gluingTriangle_isSmooth square_isSmooth GluingSanity.squareGluing
    (contMDiff_map (fun _ => 0) (by decide) ![0, 1, 2] (by decide) ∞)
    (preserves_map (fun _ => 0) (by decide) ![0, 1, 2] (by decide))
    (contMDiff_map (fun _ => 1) (by decide) ![0, 3, 4] (by decide) ∞)
    (preserves_map (fun _ => 1) (by decide) ![0, 3, 4] (by decide))
    (squareCornerArc ε₁ ε₂) (triangleCornerArc ε₁ ε₂) (StatedTangle.empty (𝓡∂ 2) _ ℤˣ)
    ((isGluing_squareCornerArc_iff ε₁ ε₂ _ _).2 ⟨rfl, rfl⟩),
    stateSum_eq_tmul _ _ (K₁ := triangleCornerArc ε₁ ε₂)
      (K₂ := StatedTangle.empty (𝓡∂ 2) _ ℤˣ) fun L₁ L₂ => by
        rw [isGluing_squareCornerArc_iff, Prod.mk.injEq]]
  refine congrArg₂ (· ⊗ₜ[R] ·)
    (tr_gluingTriangle_corner hTr 1 (triangleCornerArc_isVerticalArc ε₁ ε₂)) ?_
  unfold CoarseStatedSkein.mk
  rw [← TangleSkein.one_def, op_one, map_one, OneMemClass.coe_one]

/-- **A quantum trace is local.**  Every quantum trace sends the arc of the square around a
corner of its first triangle, between two sides of the square, to the value that the Elementary
Cases prescribe for this arc in the triangle: the Weyl ordered monomial `[Z₂ ^ ε₁ Z₁ ^ ε₂]` of
the two sides, or `0` for the states `-`, `+`.  The square is not a triangle, so the Elementary
Cases say nothing about it: the value comes through the State Sum Property. -/
theorem tr_squareCornerArc (hTr : IsQuantumTrace w Tr) (ε₁ ε₂ : ℤˣ) :
    (Tr _ IdealRealization.orientation (Fin 2) (Fin 5) GluingSanity.square square_isSmooth
        (op (CoarseStatedSkein.mk _ R _ (squareCornerArc ε₁ ε₂))) :
      ChekhovFock R w GluingSanity.square.side) =
      cornerValue w GluingSanity.square.side 0 1 ε₁ ε₂ := by
  have key := chekhovFockHom_tr_squareCornerArc hTr ε₁ ε₂
  by_cases h : ε₁ = -1 ∧ ε₂ = 1
  · have hz : cornerValue (R := R) w GluingSanity.triangle.side 0 1 ε₁ ε₂ = 0 := if_pos h
    rw [hz, TensorProduct.zero_tmul,
      ← map_zero (GluingSanity.squareGluing.chekhovFockHom w)] at key
    rw [GluingSanity.squareGluing.chekhovFockHom_injective w key]
    exact (if_pos h).symm
  · have e : cornerValue (R := R) w GluingSanity.triangle.side 0 1 ε₁ ε₂ ⊗ₜ[R] 1 =
        GluingSanity.squareGluing.chekhovFockHom w
          (ChekhovFock.monomial w GluingSanity.square.side ![0, (ε₂ : ℤ), ε₁, 0, 0]) := by
      rw [GluingSanity.squareGluing.chekhovFockHom_monomial w]
      refine congrArg₂ (· ⊗ₜ[R] ·) ?_ ?_
      · simp only [cornerValue, if_neg h]
        refine congrArg _ (funext fun i => ?_)
        fin_cases i <;> simp [GluingSanity.triangle, GluingSanity.triangleSide, ofSide,
          GluingSanity.squareGluing]
      · have h0 : (![0, (ε₂ : ℤ), ε₁, 0, 0] : Fin 5 → ℤ) ∘
            GluingSanity.squareGluing.edgeMap₂ = 0 := by
          funext i
          fin_cases i <;> simp [GluingSanity.squareGluing]
        rw [h0, ChekhovFock.monomial_zero]
    rw [e] at key
    rw [GluingSanity.squareGluing.chekhovFockHom_injective w key]
    simp only [cornerValue, if_neg h]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [GluingSanity.square, GluingSanity.squareSide, ofSide]

end Square

/-! ### Surfaces that are not connected -/

section TwoTriangles

open Surface Surface.IdealTriangulation Surface.IdealRealization MulOpposite
open scoped TensorProduct

/-- Every edge of two disjoint triangles is one side. -/
instance factSideLeTwoTwoTrianglesSide : Fact (SideLeTwo GluingSanity.twoTrianglesSide) :=
  ⟨by unfold SideLeTwo; decide⟩

/-- Two disjoint triangles are smoothly triangulated by themselves. -/
theorem twoTriangles_isSmooth :
    GluingSanity.twoTriangles.IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
  IdealTriangulationSmoothSanity.ofSide_isSmooth (side := GluingSanity.twoTrianglesSide)
    (by decide)

/-- No side of the two disjoint triangles is glued to another side. -/
theorem isBoundarySide_twoTriangles (k : Fin 3) :
    IsBoundarySide GluingSanity.twoTrianglesSide 0 k := by
  unfold IsBoundarySide
  revert k
  decide

/-- The index of the triangle that contains a point of two disjoint triangles. -/
def twoTrianglesIndex : IdealRealization GluingSanity.twoTrianglesSide → Fin 2 :=
  IdealRealization.lift (fun f _ => f) (by
    have key : ∀ (f g : Fin 2) (k l : Fin 3),
        GluingSanity.twoTrianglesSide f k = GluingSanity.twoTrianglesSide g l → f = g := by
      decide
    rintro p q ⟨k, l, -, hs, -⟩
    exact key p.1 q.1 k l hs)

/-- The surface of two disjoint triangles is not connected: the index of the triangle is a
continuous function on it which is not constant. -/
theorem not_connectedSpace_twoTriangles :
    ¬ ConnectedSpace (IdealRealization GluingSanity.twoTrianglesSide) := by
  intro h
  have hc : Continuous twoTrianglesIndex :=
    IdealRealization.continuous_lift _ fun _ => continuous_const
  have e := PreconnectedSpace.constant (h.toPreconnectedSpace) hc
    (x := IdealRealization.mk GluingSanity.twoTrianglesSide 0 IdealRealization.centre)
    (y := IdealRealization.mk GluingSanity.twoTrianglesSide 1 IdealRealization.centre)
  exact absurd e (by decide)

/-- The arc of the first of two disjoint thickened triangles around the corner between the
sides `2` and `1`: from the middle of the side `2`, at the height `0` with state `ε₁`, to the
middle of the side `1`, at the height `1` with state `ε₂`. -/
noncomputable def twoTrianglesCornerArc (ε₁ ε₂ : ℤˣ) :
    StatedSurfaceTangle (𝓡∂ 2) (IdealRealization GluingSanity.twoTrianglesSide) :=
  arcTangle ((isFaceArc_cornerPath (side := GluingSanity.twoTrianglesSide) (f := 0) (k := 1)
    (isBoundarySide_twoTriangles _) (isBoundarySide_twoTriangles _)).isTangleParam
    (h₀ := 0) (h₁ := 1) (r := 1 / 5) (by norm_num) (by norm_num)) ε₁ ε₂

/-- **The compatible states when two disjoint triangles are glued to the square.**  The square
is obtained from the disjoint union of two triangles by gluing a side of the first to a side of
the second.  Exactly one stated tangle of the two disjoint triangles glues to the corner arc of
the square, which does not meet the diagonal: the same arc in the first triangle, with the same
states. -/
theorem isSelfGluing_squareCornerArc_iff (ε₁ ε₂ : ℤˣ)
    (L₁ : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization GluingSanity.twoTrianglesSide)) :
    StatedTangle.IsSelfGluing GluingSanity.twoTrianglesSelfGluing.map (squareCornerArc ε₁ ε₂)
        L₁ ↔ L₁ = twoTrianglesCornerArc ε₁ ε₂ :=
  isSelfGluing_faceArc_iff (side₁ := GluingSanity.twoTrianglesSide)
    (side := GluingSanity.squareSide) (φ₁ := id) (ψ₁ := ![0, 1, 2, 0, 3, 4]) (f₁ := 0)
    (by decide) (by decide) GluingSanity.twoTrianglesSelfGluing.boundarySelfGluing
    (isFaceArc_cornerPath (isBoundarySide_square _ (by decide))
      (isBoundarySide_square _ (by decide))) (by norm_num) _ _ ε₁ ε₂ L₁

variable {R : Type*} [CommRing R] {w : Rˣ} {Tr : Family R w}

/-- **A quantum trace on a surface that is not connected.**  The family of a quantum trace has
a member for the disjoint union of two triangles, and the State Sum Property for the gluing of
this surface to itself into the square gives its value on the arc around a corner of the first
triangle: the value that the Elementary Cases prescribe for this arc in a single triangle, the
Weyl ordered monomial `[Z₂ ^ ε₁ Z₁ ^ ε₂]` of the two sides of the first triangle, or `0` for the
states `-`, `+`. -/
theorem tr_twoTrianglesCornerArc (hTr : IsQuantumTrace w Tr) (ε₁ ε₂ : ℤˣ) :
    (Tr _ IdealRealization.orientation (Fin 2) (Fin 6) GluingSanity.twoTriangles
        twoTriangles_isSmooth (op (CoarseStatedSkein.mk _ R _ (twoTrianglesCornerArc ε₁ ε₂))) :
      ChekhovFock R w GluingSanity.twoTriangles.side) =
      cornerValue w GluingSanity.twoTriangles.side 0 1 ε₁ ε₂ := by
  classical
  have key := hTr.2.1 _ _ _ _ (Fin 2) (Fin 2) (Fin 6) (Fin 5) GluingSanity.twoTriangles
    GluingSanity.square twoTriangles_isSmooth square_isSmooth GluingSanity.twoTrianglesSelfGluing
    (contMDiff_map id (by decide) ![0, 1, 2, 0, 3, 4] (by decide) ∞)
    (preserves_map id (by decide) ![0, 1, 2, 0, 3, 4] (by decide))
    (squareCornerArc ε₁ ε₂) (twoTrianglesCornerArc ε₁ ε₂)
    ((isSelfGluing_squareCornerArc_iff ε₁ ε₂ _).2 rfl)
  rw [selfStateSum_eq_sum _ {twoTrianglesCornerArc ε₁ ε₂}
    (fun K₁ => by rw [isSelfGluing_squareCornerArc_iff, Finset.mem_singleton]),
    Finset.sum_singleton] at key
  rw [← key, GluingSanity.twoTrianglesSelfGluing.coe_balancedHom, tr_squareCornerArc hTr]
  by_cases h : ε₁ = -1 ∧ ε₂ = 1
  · simp only [cornerValue, if_pos h, map_zero]
  · simp only [cornerValue, if_neg h]
    rw [GluingSanity.twoTrianglesSelfGluing.chekhovFockHom_monomial w]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [GluingSanity.twoTriangles, GluingSanity.twoTrianglesSide,
      GluingSanity.square, GluingSanity.squareSide, ofSide, GluingSanity.twoTrianglesSelfGluing]

end TwoTriangles

section Connected

open Surface Surface.IdealTriangulation MulOpposite

variable {R : Type*} [CommRing R] {w : Rˣ}

/-- The type of the families of the sources, which take their surfaces connected: one
homomorphism of algebras, as in `Family`, for every connected smooth oriented surface with a
smooth ideal triangulation. -/
abbrev ConnectedFamily (R : Type*) [CommRing R] (w : Rˣ) : Type _ :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [ConnectedSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type) (E : Type) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R]
        ↥(ChekhovFock.balanced w lam.side))

/-- The members of a family for the connected surfaces. -/
def connectedMembers (Tr : Family R w) : ConnectedFamily R w :=
  fun S _ _ _ _ o F E _ lam h => Tr S o F E lam h

/-- The State Sum Property of a family of the sources when a connected surface is glued from
two connected surfaces along a boundary edge of each. -/
def HasGluingStateSum (Tr : ConnectedFamily R w) : Prop :=
  ∀ (S₁ S₂ S : Type) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
    [IsManifold (𝓡∂ 2) ∞ S₁] [ConnectedSpace S₁]
    [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
    [IsManifold (𝓡∂ 2) ∞ S₂] [ConnectedSpace S₂]
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [ConnectedSpace S]
    (o₁ : Manifold.Orientation (𝓡∂ 2) S₁) (o₂ : Manifold.Orientation (𝓡∂ 2) S₂)
    (o : Manifold.Orientation (𝓡∂ 2) S) (F₁ F₂ F : Type) (E₁ E₂ E : Type)
    [Fintype F₁] [Fintype F₂] [Fintype F]
    (lam₁ : IdealTriangulation S₁ F₁ E₁) (lam₂ : IdealTriangulation S₂ F₂ E₂)
    (lam : IdealTriangulation S F E) (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁)
    (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (h : lam.IsSmooth (𝓡∂ 2) o)
    (G : Gluing lam₁ lam₂ lam),
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁ → o₁.Preserves o G.map₁ →
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂ → o₂.Preserves o G.map₂ →
    ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁)
      (K₂ : StatedSurfaceTangle (𝓡∂ 2) S₂),
      StatedTangle.IsGluing G.map₁ G.map₂ K K₁ K₂ →
      G.chekhovFockHom w
          (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
        stateSum G.map₁ G.map₂
          (fun L₁ => (Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ L₁)) :
            ChekhovFock R w lam₁.side))
          (fun L₂ => (Tr S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ R _ L₂)) :
            ChekhovFock R w lam₂.side)) K

/-- The State Sum Property of a family of the sources when a connected surface is glued from
one connected surface, two of whose boundary edges are glued to each other. -/
def HasSelfGluingStateSum (Tr : ConnectedFamily R w) : Prop :=
  ∀ (S₁ S : Type) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
    [IsManifold (𝓡∂ 2) ∞ S₁] [ConnectedSpace S₁]
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [ConnectedSpace S]
    (o₁ : Manifold.Orientation (𝓡∂ 2) S₁) (o : Manifold.Orientation (𝓡∂ 2) S)
    (F₁ F : Type) (E₁ E : Type) [Fintype F₁] [Fintype F]
    (lam₁ : IdealTriangulation S₁ F₁ E₁) (lam : IdealTriangulation S F E)
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h : lam.IsSmooth (𝓡∂ 2) o)
    (G : SelfGluing lam₁ lam),
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map → o₁.Preserves o G.map →
    ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁),
      StatedTangle.IsSelfGluing G.map K K₁ →
      G.balancedHom w (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K))) =
        selfStateSum G.map
          (fun L₁ => Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ L₁))) K

/-- The Elementary Cases of a family of the sources: the prescribed values on the arcs of a
single triangle, which is a connected surface. -/
def HasElementaryCases (Tr : ConnectedFamily R w) : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [ConnectedSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type) (E : Type) [Fintype F] [Subsingleton F]
    (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) (f : F),
    Function.Injective (lam.side f) →
    ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (x : ChekhovFock R w lam.side),
      IsElementaryValue w lam f K x →
      (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) = x

variable {Tr : Family R w}

/-- **The families of the sources.**  The sources take their surfaces connected.  The members
of a quantum trace for the connected surfaces have the two properties as the sources state
them: the State Sum Property when a connected surface is glued from two connected surfaces, or
from one connected surface by gluing two of its boundary edges, and the Elementary Cases, which
concern a single triangle. -/
theorem isQuantumTrace_connected (hTr : IsQuantumTrace w Tr) :
    HasGluingStateSum (connectedMembers Tr) ∧ HasSelfGluingStateSum (connectedMembers Tr) ∧
      HasElementaryCases (connectedMembers Tr) :=
  ⟨fun S₁ S₂ S _ _ _ _ _ _ _ _ _ _ _ _ => hTr.1 S₁ S₂ S,
    fun S₁ S _ _ _ _ _ _ _ _ => hTr.2.1 S₁ S, fun S _ _ _ _ => hTr.2.2 S⟩

end Connected

end Skein.QuantumTraceSanity
