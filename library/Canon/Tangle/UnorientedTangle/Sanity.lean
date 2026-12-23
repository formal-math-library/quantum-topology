import Canon.Tangle.UnorientedTangle
import Canon.Tangle.EvenTangle.Sanity
import Canon.Lemmas.Tangle.CircleExamples

/-!
# Tests for unoriented tangles with standard end points

* The notion is `TangleB.IsEvenTangle` for tangles whose number of arcs is `n + m`, and no tangle
  with another number of arcs has these end points.
* Examples: the `2 n` vertical strands, an arch on the bottom plane, an arch on the top plane, and
  the two crossings; a link in the box of height `1` is a `(0, 0)`-tangle.
* Non-examples: the Hopf link in a box of height `2`; the half circle over the points `1` and `2`,
  which is perpendicular to the bottom plane only at its two end points.
* The end points are matched with the standard points, the tangle meets the two planes in these
  points only, its words of signs have even lengths, the pair `(m, n)` is determined, and the
  condition does not depend on the parametrisation.
-/

namespace TangleB

open Set

variable {c m n : ℕ}

/-! ### The general notion -/

/-- For a tangle with `n + m` arcs this is the condition `TangleB.IsEvenTangle`, which is stated
for tangles with any number of arcs. -/
theorem isTangleOfType_iff_isEvenTangle (T : TangleB (n + m) c) :
    T.IsTangleOfType m n ↔ T.IsEvenTangle m n :=
  Iff.rfl

/-- Counting the arcs in the type loses nothing: a tangle with `a` arcs has the end points and the
vertical ends of an `(m, n)`-tangle exactly when `a = n + m` and it is an `(m, n)`-tangle. -/
theorem isEvenTangle_iff_exists_isTangleOfType {a : ℕ} (T : TangleB a c) :
    T.IsEvenTangle m n ↔ ∃ h : a = n + m, (h ▸ T).IsTangleOfType m n := by
  constructor
  · intro hT
    have h := hT.arcs_eq
    subst h
    exact ⟨rfl, hT⟩
  · rintro ⟨h, hT⟩
    subst h
    exact hT

/-! ### Examples -/

/-- Example. For every `n` the `2 n` vertical segments over the points `1, …, 2 n`, the braid on
`2 n` strings without crossings, are an `(n, n)`-tangle. -/
theorem exists_isTangleOfType_strands (n : ℕ) :
    ∃ T : TangleB (n + n) 0, T.IsTangleOfType n n ∧
      ∀ i t, T.arc i t = (((i : ℕ) : ℝ) + 1, 0, 1 - t) := by
  have key : ∀ (a : ℕ) (_ : a = n + n) (T : TangleB a 0), T.IsEvenTangle n n →
      (∀ i t, T.arc i t = (((i : ℕ) : ℝ) + 1, 0, 1 - t)) →
      ∃ T : TangleB (n + n) 0, T.IsTangleOfType n n ∧
        ∀ i t, T.arc i t = (((i : ℕ) : ℝ) + 1, 0, 1 - t) := by
    intro a h
    subst h
    exact fun T hT harc => ⟨T, hT, harc⟩
  obtain ⟨T, hT, harc⟩ := exists_isEvenTangle_strands n
  exact key _ (two_mul n) T hT harc

/-- Example. An arch on the bottom plane is a `(0, 1)`-tangle: one arc with the end points
`(1, 0, 0)` and `(2, 0, 0)`.  The second index counts the pairs of end points on the bottom
plane. -/
theorem exists_isTangleOfType_cap :
    ∃ T : TangleB (1 + 0) 0, T.IsTangleOfType 0 1 ∧
      range T.endPoint = {((1 : ℝ), (0 : ℝ), (0 : ℝ)), ((2 : ℝ), (0 : ℝ), (0 : ℝ))} := by
  obtain ⟨T, hT, h0, h1⟩ := exists_isEvenTangle_cap
  refine ⟨T, hT, ?_⟩
  rw [range_endPoint_one T, h0, h1]

/-- Example. An arch on the top plane is a `(1, 0)`-tangle: one arc with the end points
`(1, 0, 1)` and `(2, 0, 1)`.  The first index counts the pairs of end points on the top plane. -/
theorem exists_isTangleOfType_cup :
    ∃ T : TangleB (0 + 1) 0, T.IsTangleOfType 1 0 ∧
      range T.endPoint = {((1 : ℝ), (0 : ℝ), (1 : ℝ)), ((2 : ℝ), (0 : ℝ), (1 : ℝ))} := by
  obtain ⟨T, hT, h0, h1⟩ := exists_isEvenTangle_cup
  refine ⟨T, hT, ?_⟩
  rw [range_endPoint_one T, h0, h1]

/-- Example. Both crossings are `(1, 1)`-tangles: one arc runs from `(1, 0, 0)` to `(2, 0, 1)` and
the other one from `(2, 0, 0)` to `(1, 0, 1)`; half way they pass over the same point of the plane
`y = 0`, the first arc on the side of negative `y` for `front = true` and on the other side for
`front = false`. -/
theorem exists_isTangleOfType_crossing (front : Bool) :
    ∃ T : TangleB (1 + 1) 0, T.IsTangleOfType 1 1 ∧
      T.arc 0 0 = (1, 0, 0) ∧ T.arc 0 1 = (2, 0, 1) ∧
      T.arc 1 0 = (2, 0, 0) ∧ T.arc 1 1 = (1, 0, 1) ∧
      (T.arc 0 (1 / 2)).1 = (T.arc 1 (1 / 2)).1 ∧
      (T.arc 0 (1 / 2)).2.2 = (T.arc 1 (1 / 2)).2.2 ∧
      ((T.arc 0 (1 / 2)).2.1 < (T.arc 1 (1 / 2)).2.1 ↔ front = true) :=
  exists_isEvenTangle_crossing front

/-- Example. A link is a tangle without end points: a tangle without arcs is a `(0, 0)`-tangle
exactly when its box has height `1`, whatever its closed components are. -/
theorem isTangleOfType_iff_of_no_arcs (T : TangleB (0 + 0) c) :
    T.IsTangleOfType 0 0 ↔ T.height = 1 := by
  rw [isTangleOfType_iff_isEvenTangle, isEvenTangle_iff_of_no_arcs]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl, rfl⟩⟩

/-! ### Counterexamples -/

/-- Counterexample. The Hopf link in the box of height `2` is not a `(0, 0)`-tangle: it does not
lie between the planes `z = 0` and `z = 1`. -/
theorem not_isTangleOfType_hopfCircles :
    ¬ (hopfCircles : TangleB (0 + 0) 2).IsTangleOfType 0 0 := by
  rw [isTangleOfType_iff_of_no_arcs, hopfCircles_height]
  norm_num

/-- Counterexample. The half circle of radius `1/2` over the points `1` and `2` of the bottom
plane has the end points of a `(0, 1)`-tangle and is perpendicular to the plane at both of them,
but on no neighbourhood of them: no `(0, 1)`-tangle has this arc. -/
theorem not_exists_isTangleOfType_halfCircle :
    ¬ ∃ T : TangleB (1 + 0) 0, T.IsTangleOfType 0 1 ∧
      ∀ i t, T.arc i t = (3 / 2 - Real.cos (Real.pi * t) / 2, 0, Real.sin (Real.pi * t) / 2) := by
  rintro ⟨T, ⟨-, -, hv⟩, harc⟩
  have hT : ∀ i, T.arc i = Curve.arch (3 / 2) 0 (1 / 2) (1 / 2) :=
    arc_eq_arch_of_halfCircle (T := T) (fun t => harc 0 t)
  obtain ⟨ε, hε, h⟩ := hv 0
  obtain ⟨t, ht, hne⟩ := arch_not_vertical hT 0 hε
  exact hne (h t (Or.inl ht)).1

/-! ### The end points -/

variable {T : TangleB (n + m) c}

/-- The pair `(m, n)` is determined by the tangle: an `(m, n)`-tangle has the end points of an
`(m', n')`-tangle for no other pair. -/
theorem IsTangleOfType.eq_of_isEvenTangle {m' n' : ℕ} (hT : T.IsTangleOfType m n)
    (hT' : T.IsEvenTangle m' n') : m' = m ∧ n' = n :=
  (IsEvenTangle.unique hT' hT)

/-- Each of the points `(1, 0, 0), …, (2 n, 0, 0)` of the bottom plane is the end point of exactly
one end of one arc of an `(m, n)`-tangle, and so is each of the points
`(1, 0, 1), …, (2 m, 0, 1)` of the top plane: the end points of the arcs are in bijection with
these `2 n + 2 m` points. -/
theorem IsTangleOfType.existsUnique_endPoint (hT : T.IsTangleOfType m n) :
    (∀ k ∈ Icc 1 (2 * n), ∃! e, T.endPoint e = ((k : ℝ), 0, 0)) ∧
      ∀ k ∈ Icc 1 (2 * m), ∃! e, T.endPoint e = ((k : ℝ), 0, 1) :=
  ⟨fun _ hk => IsEvenTangle.existsUnique_endPoint_bot hT hk,
    fun _ hk => IsEvenTangle.existsUnique_endPoint_top hT hk⟩

/-- An `(m, n)`-tangle lies between the planes `z = 0` and `z = 1`; it meets the bottom plane
exactly in the points `(1, 0, 0), …, (2 n, 0, 0)` and the top plane exactly in the points
`(1, 0, 1), …, (2 m, 0, 1)`, so that its closed components and the interiors of its arcs lie
strictly between the two planes. -/
theorem IsTangleOfType.carrier_inter (hT : T.IsTangleOfType m n) :
    T.carrier ⊆ {p | 0 ≤ p.2.2 ∧ p.2.2 ≤ 1} ∧
      T.carrier ∩ {p | p.2.2 = 0} =
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 (2 * n) ∧
      T.carrier ∩ {p | p.2.2 = 1} =
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 (2 * m) :=
  ⟨IsEvenTangle.carrier_subset hT, IsEvenTangle.carrier_inter hT⟩

/-- An `(m, n)`-tangle has an even number of end points in each of the two planes: its word of
signs on the bottom line has `2 n` letters and its word on the top line has `2 m` letters. -/
theorem IsTangleOfType.length_words (hT : T.IsTangleOfType m n) :
    T.botWord.length = 2 * n ∧ T.topWord.length = 2 * m :=
  IsEvenTangle.length_words hT

/-- At both of its end points an arc of an `(m, n)`-tangle has a non-zero vertical velocity: it
meets the two planes at a right angle. -/
theorem IsTangleOfType.deriv_arc_ends (hT : T.IsTangleOfType m n) (i : Fin (n + m)) :
    (∃ v : ℝ, v ≠ 0 ∧ deriv (T.arc i) 0 = (0, 0, v)) ∧
      ∃ v : ℝ, v ≠ 0 ∧ deriv (T.arc i) 1 = (0, 0, v) :=
  IsEvenTangle.deriv_arc_ends hT i

/-- Being an `(m, n)`-tangle is a property of the unoriented tangle: a tangle in the same box with
the same image as an `(m, n)`-tangle is an `(m, n)`-tangle, however its components are numbered,
directed and parametrised. -/
theorem IsTangleOfType.of_carrier_eq {T' : TangleB (n + m) c} (hT : T.IsTangleOfType m n)
    (hw : T.width = T'.width) (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) :
    T'.IsTangleOfType m n :=
  IsEvenTangle.of_carrier_eq hT hw hh hc

end TangleB
