import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The Elias–Hogancamp recursion for torus link homology

Elias and Hogancamp compute the triply graded homology of the torus links `T(n, n)` through a
family of rational functions `f_v(q, a, t)`, one for each finite sequence `v` of zeroes and ones.

## Main definitions

* `TriplyGraded.EliasHogancampRing`: the ring `ℤ[q, a, t]` with `1 - q` inverted, with its
  elements `q`, `a`, `t` and `invOneSubQ`.
* `TriplyGraded.eliasHogancampFamily v`: the function `f_v`, an element of that ring, defined by
  recursion on `v`.
* `TriplyGraded.insertZeroes v w hw`: the sequence `v ∘ w`, in which the entries of `w` are written
  into the zeroes of `v`.
* `TriplyGraded.shuffleCoeff a t v w hw`: the coefficient `P_{v,w}(a, t)` of the second, unravelled
  form of the recursion.

A binary sequence is a list of booleans, `true` standing for the digit `1`, and the variables
`q`, `a`, `t` are `X 0`, `X 1`, `X 2` in `MvPolynomial (Fin 3) ℤ`.
-/

open MvPolynomial

namespace TriplyGraded

variable {K : Type*} [CommRing K]

/-- `insertZeroes v w hw` is the sequence `v ∘ w`: it has the length of `v`, keeps every one of
`v`, and its entry at the `j`-th zero of `v` is the `j`-th entry of `w`. The hypothesis `hw` says
that `w` has as many entries as `v` has zeroes. -/
def insertZeroes (v w : List Bool) (hw : w.length = v.count false) : List Bool :=
  match v, w, hw with
  | [], _, _ => []
  | true :: v, w, hw => true :: insertZeroes v w (by simpa using hw)
  | false :: v, b :: w, hw => b :: insertZeroes v w (by simpa using hw)
  | false :: _, [], hw => absurd hw (by simp)

/-- The product that `shuffleCoeff` takes, read from the left end of `v`: `l` is the number of
ones of the part of `v` already read, and `w` lists the entries still to be written into the
zeroes of the part that is left. Each one of `v` gives the factor `t ^ (l + m) + a`, where `m` is
the number of ones left in `w`; each zero of `v` uses up the first entry of `w`. -/
def shuffleCoeffAux (a t : K) : ℕ → List Bool → List Bool → K
  | _, [], _ => 1
  | l, true :: v, w => (t ^ (l + w.count true) + a) * shuffleCoeffAux a t (l + 1) v w
  | l, false :: v, w => shuffleCoeffAux a t l v w.tail

/-- The coefficient `P_{v,w}(a, t)`, for a binary sequence `v` and a sequence `w` with one entry
for each zero of `v`: the product over the positions `i` where `v` has a one of
`t ^ (ℓ i + m i) + a`. Here `ℓ i` is the number of ones of `v` to the left of `i`, and `m i` is the
number of ones of `w` that `insertZeroes v w hw` writes to the right of `i`. -/
def shuffleCoeff (a t : K) (v w : List Bool) (_hw : w.length = v.count false) : K :=
  shuffleCoeffAux a t 0 v w

/-- The ring `ℤ[q, a, t]` with `1 - q` inverted, in which the Elias–Hogancamp family takes its
values: the localisation of the polynomial ring in three variables over `ℤ` away from `1 - X 0`. -/
abbrev EliasHogancampRing : Type :=
  Localization.Away (1 - X 0 : MvPolynomial (Fin 3) ℤ)

namespace EliasHogancampRing

/-- The variable `q`, the image of `X 0`. -/
noncomputable def q : EliasHogancampRing :=
  algebraMap (MvPolynomial (Fin 3) ℤ) EliasHogancampRing (X 0)

/-- The variable `a`, the image of `X 1`. -/
noncomputable def a : EliasHogancampRing :=
  algebraMap (MvPolynomial (Fin 3) ℤ) EliasHogancampRing (X 1)

/-- The variable `t`, the image of `X 2`. -/
noncomputable def t : EliasHogancampRing :=
  algebraMap (MvPolynomial (Fin 3) ℤ) EliasHogancampRing (X 2)

/-- The inverse of `1 - q`. -/
noncomputable def invOneSubQ : EliasHogancampRing :=
  IsLocalization.Away.invSelf (1 - X 0 : MvPolynomial (Fin 3) ℤ)

end EliasHogancampRing

/-- The Elias–Hogancamp family: `eliasHogancampFamily v` is the element `f_v(q, a, t)` of the ring
`ℤ[q, a, t]` with `1 - q` inverted that belongs to the binary sequence `v`. It is given by
recursion, with `|u|` the number of ones of `u`:

* the empty sequence has `f = 1`;
* if `v` ends in a one, `v = u·1`, then `f_v = (t ^ |u| + a) * f_u`;
* if `v = u·0` ends in a zero and has a one somewhere, then `f_v = q * f_{0·u} + f_{1·u}`;
* if `v = u·0` consists of zeroes, then `f_v = (1 - q)⁻¹ * f_{1·u}`.

Here `u·b` is `u` with `b` added at its right end and `b·u` is `u` with `b` added at its left end.

See more: elias-hogancamp-torus-link-homology p.8
See more: elias-hogancamp-torus-link-homology p.9
Convention: a binary sequence is a list of booleans read from left to right, `true` being the digit 1; the variables `q`, `a`, `t` are `X 0`, `X 1`, `X 2` of `MvPolynomial (Fin 3) ℤ`. -/
noncomputable def eliasHogancampFamily (v : List Bool) : EliasHogancampRing :=
  match _ : v.getLast? with
  | none => 1
  | some true =>
    (EliasHogancampRing.t ^ v.dropLast.count true + EliasHogancampRing.a) *
      eliasHogancampFamily v.dropLast
  | some false =>
    if true ∈ v then
      EliasHogancampRing.q * eliasHogancampFamily (false :: v.dropLast) +
        eliasHogancampFamily (true :: v.dropLast)
    else
      EliasHogancampRing.invOneSubQ * eliasHogancampFamily (true :: v.dropLast)
termination_by (v.length, v.count false, v.reverse.idxOf true)
decreasing_by
  all_goals
    obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp (by assumption)
    rw [List.dropLast_concat]
  · exact Prod.Lex.left _ _ (by simp)
  · rename_i h
    have hu : true ∈ u := by simpa using h
    have h1 : (false :: u).length = (u ++ [false]).length := by simp
    have h2 : (false :: u).count false = (u ++ [false]).count false := by simp
    rw [h1, h2]
    refine Prod.Lex.right _ (Prod.Lex.right _ ?_)
    rw [List.reverse_cons, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.idxOf_append_of_mem (List.mem_reverse.mpr hu), List.idxOf_cons_ne _ (by decide)]
    exact Nat.lt_succ_self _
  all_goals
    have h1 : (true :: u).length = (u ++ [false]).length := by simp
    rw [h1]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ (by simp))

end TriplyGraded
