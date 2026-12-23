import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The Hogancamp–Mellit recursion for torus link homology

Hogancamp and Mellit compute the triply graded homology of all positive torus links through a
family `p(v, w)` indexed by pairs of binary sequences with the same number of ones. The family is
fixed by five rules, each of which rewrites `p(v, w)` according to the last entries of `v` and
`w`.

## Main definitions

* `TriplyGraded.HogancampMellitRing`: the ring of power series in `q` over `ℤ[a][t, t⁻¹]`, in
  which the family takes its values; it contains `(1 - q)⁻¹` as the geometric series.
* `TriplyGraded.hogancampMellitRec`: the recursion run in an arbitrary commutative ring, with
  given elements in the roles of `q`, `t`, `t⁻¹`, `a` and `(1 - q)⁻¹`.
* `TriplyGraded.hogancampMellitFamily v w`: the series `p(v, w)`.

A binary sequence is a list of booleans read from left to right, `true` standing for the digit
`1`.
-/

namespace TriplyGraded

/-- The number of inversions of a binary sequence: the pairs of a one and a zero that comes
later. Moving a zero from the end of a sequence to its front removes one inversion for each one
of the sequence, which is why the recursion `hogancampMellitRec` stops. -/
def binaryInversions : List Bool → ℕ
  | [] => 0
  | true :: u => binaryInversions u + u.count false
  | false :: u => binaryInversions u

/-- A one at the end of a sequence adds no inversion. -/
theorem binaryInversions_concat_true (u : List Bool) :
    binaryInversions (u ++ [true]) = binaryInversions u := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [binaryInversions, ih]

/-- A zero at the end of a sequence adds one inversion for each one before it. -/
theorem binaryInversions_concat_false (u : List Bool) :
    binaryInversions (u ++ [false]) = binaryInversions u + u.count true := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b
    · simp [binaryInversions, ih]
    · simp [binaryInversions, ih]
      omega

/-- The recursion of Hogancamp and Mellit in a commutative ring `K`, for elements `q`, `t`, `a`
of `K` and elements `tInv` and `c` that stand for `t⁻¹` and `(1 - q)⁻¹`. Writing `u·b` for the
sequence `u` with the digit `b` added at its end, `b·u` for `u` with `b` added at its front, and
`|u|` for the number of ones of `u`, the value `p(v, w)` is given by

* `p(∅, w) = ((1 + a) * c) ^ n` and `p(v, ∅) = ((1 + a) * c) ^ m` for `w` of length `n` and `v`
  of length `m`;
* `p(v·1, w·1) = (t ^ |v| + a) * p(v, w)`;
* `p(v·0, w·1) = p(v, 1·w)` and `p(v·1, w·0) = p(1·v, w)`;
* `p(v·0, w·0) = tInv ^ |v| * p(1·v, 1·w) + q * tInv ^ |v| * p(0·v, 0·w)` when `v` has a one, and
  `p(v·0, w·0) = c * p(1·v, 1·w)` when `v` has no one.

When `v` and `w` consist of zeroes, the fifth rule of the source reads
`p(v·0, w·0) = p(1·v, 1·w) + q * p(v·0, w·0)`; the last line solves it for `p(v·0, w·0)`. -/
def hogancampMellitRec {K : Type*} [CommRing K] (q t tInv a c : K) (v w : List Bool) : K :=
  match hv : v.getLast?, hw : w.getLast? with
  | none, _ => ((1 + a) * c) ^ w.length
  | _, none => ((1 + a) * c) ^ v.length
  | some true, some true =>
    (t ^ v.dropLast.count true + a) * hogancampMellitRec q t tInv a c v.dropLast w.dropLast
  | some false, some true => hogancampMellitRec q t tInv a c v.dropLast (true :: w.dropLast)
  | some true, some false => hogancampMellitRec q t tInv a c (true :: v.dropLast) w.dropLast
  | some false, some false =>
    if true ∈ v.dropLast then
      tInv ^ v.dropLast.count true *
          hogancampMellitRec q t tInv a c (true :: v.dropLast) (true :: w.dropLast) +
        q * tInv ^ v.dropLast.count true *
          hogancampMellitRec q t tInv a c (false :: v.dropLast) (false :: w.dropLast)
    else c * hogancampMellitRec q t tInv a c (true :: v.dropLast) (true :: w.dropLast)
termination_by (v.length + w.length, v.count false + w.count false,
  binaryInversions v + binaryInversions w)
decreasing_by
  all_goals
    obtain ⟨v', rfl⟩ := List.getLast?_eq_some_iff.mp hv
    obtain ⟨w', rfl⟩ := List.getLast?_eq_some_iff.mp hw
    simp only [List.dropLast_concat, Prod.lex_def, List.length_append, List.length_cons,
      List.length_nil, List.count_append, List.count_cons, List.count_nil,
      binaryInversions, binaryInversions_concat_true, binaryInversions_concat_false]
    simp
    try omega
  rename_i h
  have hpos : 0 < List.count true v' := List.count_pos_iff.mpr (by simpa using h)
  omega

/-- The ring in which the Hogancamp–Mellit family takes its values: formal power series in the
variable `q` whose coefficients are Laurent polynomials in `t` over the polynomial ring `ℤ[a]`.
In it `t` is invertible and `1 - q` is inverted by the geometric series.

See more: hogancamp-mellit-torus-link-homology p.2
Convention: the coefficient ring is the ring of power series in q over the Laurent polynomials in t over the integer polynomials in a; it contains the semiring of the source, generated over ℕ by q, t, t⁻¹, a, (1 - q)⁻¹, with (1 - q)⁻¹ the geometric series. -/
abbrev HogancampMellitRing : Type :=
  PowerSeries (LaurentPolynomial (Polynomial ℤ))

namespace HogancampMellitRing

/-- The variable `q`, the variable of the power series. -/
noncomputable def q : HogancampMellitRing :=
  PowerSeries.X

/-- The variable `t`, the variable of the Laurent polynomials. -/
noncomputable def t : HogancampMellitRing :=
  PowerSeries.C (LaurentPolynomial.T 1)

/-- The inverse of the variable `t`. -/
noncomputable def tInv : HogancampMellitRing :=
  PowerSeries.C (LaurentPolynomial.T (-1))

/-- The variable `a`, the variable of the polynomial ring `ℤ[a]`. -/
noncomputable def a : HogancampMellitRing :=
  PowerSeries.C (LaurentPolynomial.C Polynomial.X)

/-- The geometric series `1 + q + q ^ 2 + ⋯`, the inverse of `1 - q`. -/
noncomputable def invOneSubQ : HogancampMellitRing :=
  PowerSeries.mk fun _ => 1

end HogancampMellitRing

/-- The Hogancamp–Mellit family: `hogancampMellitFamily v w` is the series `p(v, w)` attached to
two binary sequences `v` and `w` with the same number of ones. With `u·b` the sequence `u` with
the digit `b` added at its end, `b·u` the same at its front, and `|u|` the number of ones of `u`,
it is computed by the rules

* `p(∅, 0ⁿ) = ((1 + a) / (1 - q)) ^ n` and `p(0ᵐ, ∅) = ((1 + a) / (1 - q)) ^ m`;
* `p(v·1, w·1) = (t ^ |v| + a) * p(v, w)`;
* `p(v·0, w·1) = p(v, 1·w)` and `p(v·1, w·0) = p(1·v, w)`;
* `p(v·0, w·0) = t ^ (-|v|) * p(1·v, 1·w) + q * t ^ (-|v|) * p(0·v, 0·w)`,

the last one being solved for `p(v·0, w·0)` when `v` and `w` consist of zeroes, where it reads
`p(v·0, w·0) = (1 - q)⁻¹ * p(1·v, 1·w)`.

See more: hogancamp-mellit-torus-link-homology p.2
Convention: a binary sequence is a list of booleans read from left to right, `true` being the digit 1; the recursion is run on all pairs of sequences, and only the values on pairs with equally many ones belong to the family of the source. -/
noncomputable def hogancampMellitFamily (v w : List Bool) : HogancampMellitRing :=
  hogancampMellitRec HogancampMellitRing.q HogancampMellitRing.t HogancampMellitRing.tInv
    HogancampMellitRing.a HogancampMellitRing.invOneSubQ v w

end TriplyGraded
