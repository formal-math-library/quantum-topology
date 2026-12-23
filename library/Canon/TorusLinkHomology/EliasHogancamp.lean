/-
The Elias–Hogancamp family of rational functions indexed by binary sequences.
-/
import Canon.TorusLinkHomology.HogancampMellit
import Canon.Lemmas.TorusLinkHomology.HogancampMellit
import Canon.Lemmas.TorusLinkHomology.ShuffleRules

/-!
# The Elias–Hogancamp family `f_v`

Elias and Hogancamp attach a rational function `f_v(q, a, t)` to every binary sequence `v`. For
the zero sequence of length `n`, its expansion in powers of `q` equals the Poincaré series of
triply graded homology for the `(n, n)` torus link. Three rules single the family out:
`f_∅ = 1`, `f_{v·1} = (t ^ |v| + a) f_v` and `f_{v·0} = q f_{0·v} + f_{1·v}`, where `|v|` is the
number of ones of `v`.

## Main definitions

* `EliasHogancamp.IsFamily`: the three rules, as a condition on an assignment of rational
  functions to binary sequences.
* `EliasHogancamp.family`: the one assignment that satisfies them.

A sequence is a list of booleans, `true` standing for the entry `1`. The rational functions are
the elements of the fraction field of `MvPolynomial (Fin 3) ℚ`, and `q`, `t`, `a` are the images
`HogancampMellit.q`, `HogancampMellit.t`, `HogancampMellit.a` of the variables `X 0`, `X 1`,
`X 2`. This is the field in which the family `p(v, w)` of Hogancamp and Mellit lives, with the
same names for the variables, so `HogancampMellit.expansionCoeff` reads either family in the
gradings `Q`, `A`, `T`.
-/

namespace EliasHogancamp

open HogancampMellit (q t a)

/-- The three rules of Elias and Hogancamp for an assignment `f` of a rational function in `q`,
`t`, `a` to every binary sequence: the empty sequence gets `1`; a one added at the end of `v`
multiplies the value by `t ^ |v| + a`, with `|v|` the number of ones of `v`; and the value of
`v` with a zero added at the end is `q` times the value of `v` with a zero added in front, plus
the value of `v` with a one added in front. -/
def IsFamily (f : List Bool → FractionRing (MvPolynomial (Fin 3) ℚ)) : Prop :=
  f [] = 1 ∧
    (∀ v : List Bool, f (v ++ [true]) = (t ^ v.count true + a) * f v) ∧
    ∀ v : List Bool, f (v ++ [false]) = q * f (false :: v) + f (true :: v)

/-- Exactly one assignment of rational functions to binary sequences satisfies the three rules
of Elias and Hogancamp. The rules are solved by recursion along the order of binary sequences by
length, number of zeroes and number of inversions; on a zero sequence the third rule has the same
value on both sides, and `1 - q` is inverted. -/
theorem existsUnique_isFamily : ∃! f, IsFamily f :=
  existsUnique_rules _ _ _ (inv_mul_cancel₀ HogancampMellit.one_sub_q_ne_zero)

/-- The Elias–Hogancamp rational function `f_v(q, a, t)` of a binary sequence `v`: the value at
`v` of the one assignment of rational functions to binary sequences that satisfies the three rules
`f_∅ = 1`, `f_{v·1} = (t ^ |v| + a) f_v` and `f_{v·0} = q f_{0·v} + f_{1·v}`.

See more: elias-hogancamp-torus-link-homology p.32
See more: elias-hogancamp-torus-link-homology p.8
Convention: a binary sequence is a list of booleans read from left to right, true being the entry 1; q, t, a are the images of X 0, X 1, X 2 in the fraction field of MvPolynomial (Fin 3) ℚ. -/
noncomputable def family : List Bool → FractionRing (MvPolynomial (Fin 3) ℚ) :=
  Classical.choose existsUnique_isFamily

end EliasHogancamp
