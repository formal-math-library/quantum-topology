/-
The types of standard subsets with invariant -2 and -1 in Lisca's classification.
-/
import Canon.Published3.Lisca.Subset

/-!
# The standard subsets with invariant `-2` and `-1`

Lisca lists the strings `(a₁, …, aₙ)`, `aᵢ = -vᵢ · vᵢ`, of the standard subsets of `𝐃ⁿ` with
`I(S) = -2` and with `I(S) = -1`, up to reversal.  He has two types of the former and three of the
latter, each with two parameters.  The list of the former is not complete: the strings
`(b₁, …, bₖ + 1, 2, 2, cₗ + 1, …, c₁)` with dual strings `b` and `c` are missing, and with them some
lens spaces `L(m², q)` with even `m`.  The proof follows the basis vectors that occur in exactly two
of the vectors.

## Main definitions

* `Published3.Lisca.string v`: the string of a subset.
* `Published3.Lisca.support v l`: the places of the vectors in which the basis vector `e_l` occurs.
* `Published3.Lisca.IsMinusTwoType k s t v`: the two types with `I(S) = -2`.
* `Published3.Lisca.IsMinusOneType k s t v`: the three types with `I(S) = -1`.
-/

namespace Published3.Lisca

variable {n : ℕ}

/-- The **string** `(a₁, …, aₙ)` of the vectors `v₁`, …, `vₙ` of the lattice `𝐃ⁿ`, where
`aᵢ = -vᵢ · vᵢ`.

See more: lisca-lens-spaces-rational p.21
Convention: the product of `𝐃ⁿ` is minus the dot product of integer vectors. -/
def string (v : Fin n → Fin n → ℤ) : List ℤ := List.ofFn fun i => v i ⬝ᵥ v i

/-- The set `E_l` of the numbers `i` for which the basis vector `e_l` of `𝐃ⁿ` occurs in `vᵢ`, that
is, `vᵢ · e_l ≠ 0`.

See more: lisca-lens-spaces-rational p.4
Convention: the vectors are numbered from 1. -/
def support (v : Fin n → Fin n → ℤ) (l : Fin n) : Finset ℕ :=
  (Finset.univ.filter fun i => v i l ≠ 0).image fun i : Fin n => (i : ℕ) + 1

/-- The standard subsets of `𝐃ⁿ` of the **two types with `I(S) = -2`**, with the parameters `s` and
`t`. The string of the first type, `k = 0`, is `(2, …, 2, 3, s + 2, t + 2, 3, 2, …, 2)`, and that of
the second type, `k = 1`, is `(2, …, 2, s + 3, 2, t + 2, 3, 2, …, 2)`, with `t` entries `2` at the
beginning and `s` at the end.  Not every standard subset with `I(S) = -2` is of one of these types.

See more: lisca-lens-spaces-rational p.21
Convention: the vectors are taken in the order in which the string has this form; the source says that there are no other standard subsets with `I(S) = -2`, up to reversal, but it leaves out those with the strings `(b₁, …, bₖ + 1, 2, 2, cₗ + 1, …, c₁)` for dual strings `b` and `c`, such as `(2, 4, 2, 2, 3, 3)`. -/
def IsMinusTwoType (k : Fin 2) (s t : ℕ) (v : Fin n → Fin n → ℤ) : Prop :=
  IsStandardSubset v ∧
    string v = List.replicate t 2 ++ ![[3, (s + 2 : ℤ), t + 2, 3], [s + 3, 2, t + 2, 3]] k ++
      List.replicate s 2

/-- The standard subsets of `𝐃ⁿ` of the **three types with `I(S) = -1`**, with the parameters `s`
and `t`.  The string is `(t + 2, s + 2, 3, 2, …, 2, 4, 2, …, 2)` for the first type, `k = 0`,
`(t + 2, 2, s + 3, 2, …, 2, 4, 2, …, 2)` for the second, `k = 1`, and
`(t + 3, 2, s + 3, 3, 2, …, 2, 3, 2, …, 2)` for the third, `k = 2`, with `t` entries `2` in the
middle and `s` at the end.

See more: lisca-lens-spaces-rational p.22
Convention: the vectors are taken in the order in which the string has this form. -/
def IsMinusOneType (k : Fin 3) (s t : ℕ) (v : Fin n → Fin n → ℤ) : Prop :=
  IsStandardSubset v ∧
    string v = ![[(t + 2 : ℤ), s + 2, 3], [t + 2, 2, s + 3], [t + 3, 2, s + 3, 3]] k ++
      List.replicate t 2 ++ ![4, 4, 3] k :: List.replicate s 2

end Published3.Lisca
