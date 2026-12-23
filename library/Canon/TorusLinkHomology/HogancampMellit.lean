/-
The recursion of Hogancamp and Mellit for the triply graded homology of torus links:
admissible assignments on pairs of binary sequences, and the family `p(v, w)` itself.
-/
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Data.List.Count

/-!
# The Hogancamp–Mellit family `p(v, w)`

Binary sequences are lists of Booleans, `true` standing for the digit `1`.  For a sequence `v`,
`v ++ [b]` has the digit `b` attached at the end and `b :: v` has it attached at the front,
`v.count true` is the number of ones, and `List.replicate n false` is the sequence of `n` zeros.

The coefficients live in the field `ℚ(q, t, a)` of rational functions in three variables,
realised as the fraction field of `MvPolynomial (Fin 3) ℚ`.

## Main definitions

* `HogancampMellit.IsAdmissible`: an assignment of a rational function to every pair of binary
  sequences with equally many ones is admissible when its values lie in the semiring
  `ℕ[q, t^{±1}, a, (1 - q)⁻¹]` and it satisfies the five relations of the recursion.
* `HogancampMellit.poly`: the family `p(v, w)`, by recursion on the last digits.
-/

noncomputable section

namespace HogancampMellit

open MvPolynomial

/-- The variable `q` of `ℚ(q, t, a)`: the image of the polynomial variable `X 0`. -/
def q : FractionRing (MvPolynomial (Fin 3) ℚ) :=
  algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ)) (X 0)

/-- The variable `t` of `ℚ(q, t, a)`: the image of the polynomial variable `X 1`. -/
def t : FractionRing (MvPolynomial (Fin 3) ℚ) :=
  algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ)) (X 1)

/-- The variable `a` of `ℚ(q, t, a)`: the image of the polynomial variable `X 2`. -/
def a : FractionRing (MvPolynomial (Fin 3) ℚ) :=
  algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ)) (X 2)

/-- The semiring `ℕ[q, t^{±1}, a, (1 - q)⁻¹]`: the smallest subsemiring of `ℚ(q, t, a)` that
contains `q`, `t`, `t⁻¹`, `a` and `(1 - q)⁻¹`. -/
def coeffSemiring : Subsemiring (FractionRing (MvPolynomial (Fin 3) ℚ)) :=
  Subsemiring.closure {q, t, t⁻¹, a, (1 - q)⁻¹}

/-- An assignment `p` gives a rational function `p v w h` to every pair of binary sequences
`v`, `w` with equally many ones (`h` is the proof of that).  It is admissible when every value
lies in `ℕ[q, t^{±1}, a, (1 - q)⁻¹]` and the relations (1)–(5) of Hogancamp and Mellit hold,
each one for all sequences for which every pair that occurs in it has equally many ones:

1. `p(∅, 0ⁿ) = ((1 + a) / (1 - q))ⁿ` and `p(0ᵐ, ∅) = ((1 + a) / (1 - q))ᵐ`;
2. `p(v1, w1) = (tˡ + a) p(v, w)`;
3. `p(v0, w1) = p(v, 1w)`;
4. `p(v1, w0) = p(1v, w)`;
5. `p(v0, w0) = t⁻ˡ p(1v, 1w) + q t⁻ˡ p(0v, 0w)`;

where `l` is the number of ones of `v`.

See more: hogancamp-mellit-torus-link-homology p.13
Convention: a sequence is a list of Booleans read from left to right, `true` is the digit 1, and `q`, `t`, `a` are the variables `X 0`, `X 1`, `X 2` of the fraction field of `MvPolynomial (Fin 3) ℚ`. -/
def IsAdmissible
    (p : (v w : List Bool) → v.count true = w.count true →
      FractionRing (MvPolynomial (Fin 3) ℚ)) : Prop :=
  (∀ (v w : List Bool) (h : v.count true = w.count true), p v w h ∈ coeffSemiring) ∧
  (∀ (n : ℕ) (h : ([] : List Bool).count true = (List.replicate n false).count true),
    p [] (List.replicate n false) h = ((1 + a) / (1 - q)) ^ n) ∧
  (∀ (m : ℕ) (h : (List.replicate m false).count true = ([] : List Bool).count true),
    p (List.replicate m false) [] h = ((1 + a) / (1 - q)) ^ m) ∧
  (∀ (v w : List Bool) (h : (v ++ [true]).count true = (w ++ [true]).count true)
    (h' : v.count true = w.count true),
    p (v ++ [true]) (w ++ [true]) h = (t ^ v.count true + a) * p v w h') ∧
  (∀ (v w : List Bool) (h : (v ++ [false]).count true = (w ++ [true]).count true)
    (h' : v.count true = (true :: w).count true),
    p (v ++ [false]) (w ++ [true]) h = p v (true :: w) h') ∧
  (∀ (v w : List Bool) (h : (v ++ [true]).count true = (w ++ [false]).count true)
    (h' : (true :: v).count true = w.count true),
    p (v ++ [true]) (w ++ [false]) h = p (true :: v) w h') ∧
  (∀ (v w : List Bool) (h : (v ++ [false]).count true = (w ++ [false]).count true)
    (h' : (true :: v).count true = (true :: w).count true)
    (h'' : (false :: v).count true = (false :: w).count true),
    p (v ++ [false]) (w ++ [false]) h =
      t⁻¹ ^ v.count true * p (true :: v) (true :: w) h' +
        q * t⁻¹ ^ v.count true * p (false :: v) (false :: w) h'')

/-- The number of inversions of a binary sequence: the pairs of positions `i < j` that hold a
one at `i` and a zero at `j`.  It only serves to show that the recursion for `poly` ends. -/
def inversions : List Bool → ℕ
  | [] => 0
  | true :: x => inversions x + x.count false
  | false :: x => inversions x

/-- Attaching a one at the end creates no inversion. -/
theorem inversions_append_true (x : List Bool) : inversions (x ++ [true]) = inversions x := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [inversions, ih]

/-- Attaching a zero at the end creates one inversion for each one of the sequence. -/
theorem inversions_append_false (x : List Bool) :
    inversions (x ++ [false]) = inversions x + x.count true := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b
    · simp [inversions, ih]
    · simp [inversions, ih]
      omega

/-- The family `p(v, w)` of Hogancamp and Mellit, computed from the last digits of `v` and `w`:

* `p(∅, w) = ((1 + a) / (1 - q))^|w|` and `p(v, ∅) = ((1 + a) / (1 - q))^|v|` (lengths);
* `p(v1, w1) = (tˡ + a) p(v, w)`, `p(v0, w1) = p(v, 1w)`, `p(v1, w0) = p(1v, w)`;
* `p(v0, w0) = t⁻ˡ p(1v, 1w) + q t⁻ˡ p(0v, 0w)` when `l ≠ 0`, and
  `p(v0, w0) = (1 - q)⁻¹ p(1v, 1w)` when `l = 0`;

where `l` is the number of ones of `v`.  When `l = 0` and `v`, `w` consist of zeros, the fifth
relation of the recursion has `p(v0, w0)` on both sides, and the last rule is its solution.

See more: hogancamp-mellit-torus-link-homology p.13
Convention: the recursion is applied to all pairs of sequences; only the values on pairs with equally many ones belong to the family of the source. -/
def poly (v w : List Bool) : FractionRing (MvPolynomial (Fin 3) ℚ) :=
  match hv : v.getLast?, hw : w.getLast? with
  | none, _ => ((1 + a) / (1 - q)) ^ w.length
  | _, none => ((1 + a) / (1 - q)) ^ v.length
  | some true, some true => (t ^ v.dropLast.count true + a) * poly v.dropLast w.dropLast
  | some false, some true => poly v.dropLast (true :: w.dropLast)
  | some true, some false => poly (true :: v.dropLast) w.dropLast
  | some false, some false =>
    if v.dropLast.count true = 0 then
      (1 - q)⁻¹ * poly (true :: v.dropLast) (true :: w.dropLast)
    else
      t⁻¹ ^ v.dropLast.count true * poly (true :: v.dropLast) (true :: w.dropLast) +
        q * t⁻¹ ^ v.dropLast.count true * poly (false :: v.dropLast) (false :: w.dropLast)
termination_by (v.length + w.length, v.count false + w.count false, inversions v + inversions w)
decreasing_by
  all_goals
    have hv' := (List.dropLast_append_getLast? _ hv).symm
    have hw' := (List.dropLast_append_getLast? _ hw).symm
    generalize v.dropLast = v' at *
    generalize w.dropLast = w' at *
    subst hv' hw'
    simp_wf
    simp only [Prod.lex_def, inversions, inversions_append_true, inversions_append_false,
      true_and]
    omega

end HogancampMellit
