/-
Shuffles and the cross product of two ordered simplices.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Shuffles and the cross product of ordered simplices

The product of a `p`-simplex and a `q`-simplex is cut into simplices of dimension `p + q`, one for
each shuffle, a lattice path from the corner `(0, 0)` of a `p × q` rectangle to the corner `(p, q)`.
Their signed sum is the cross product of the two simplices.

## Main definitions

* `Published2.Shuffle p q`: the shuffles.
* `Published2.Shuffle.sign s`: the sign of a shuffle.
* `Published2.Shuffle.crossProduct a b`: the cross product of two ordered simplices.
-/

noncomputable section

namespace Published2

/-- A **shuffle** of `[p] = {0, …, p}` and `[q] = {0, …, q}`: a non-degenerate simplex of the
highest dimension `p + q` in the product of the `p`-simplex and the `q`-simplex.  It is a sequence
`(i₀, j₀) ≤ (i₁, j₁) ≤ ⋯ ≤ (i_{p+q}, j_{p+q})` of pairs in `[p] × [q]` with `i_t + j_t = t`, that
is, a lattice path from `(0, 0)` to `(p, q)` each step of which adds one to one of the coordinates.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.516.
See more: Verity, Weak complicial sets I: basic homotopy theory, arXiv:math/0604414, Definition 65;
Lurie, Kerodon -/
def Shuffle (p q : ℕ) : Type :=
  {s : Fin (p + q + 1) → Fin (p + 1) × Fin (q + 1) //
    Monotone s ∧ ∀ t, ((s t).1 : ℕ) + (s t).2 = t}

namespace Shuffle

variable {p q : ℕ}

open Classical in
instance : Fintype (Shuffle p q) :=
  inferInstanceAs (Fintype {s : Fin (p + q + 1) → Fin (p + 1) × Fin (q + 1) //
    Monotone s ∧ ∀ t, ((s t).1 : ℕ) + (s t).2 = t})

/-- The **sign of a shuffle**: `-1` to the power of the number of unit squares below the lattice
path.  A step in the first direction from `(i, j)` to `(i + 1, j)` has `j` of them below it.

See more: standard notion (Friedl, Algebraic topology I - VI, Section 80.6, Definition (after Eilenberg and Mac
Lane, 1953)) -/
def sign (s : Shuffle p q) : ℤ :=
  (-1) ^ ∑ t : Fin (p + q),
    if (s.1 t.castSucc).1 < (s.1 t.succ).1 then ((s.1 t.castSucc).2 : ℕ) else 0

/-- The **cross product of two ordered simplices** with the vertices `a₀, …, a_p` and
`b₀, …, b_q`: the sum, over all shuffles and with their signs, of the ordered simplices with the
vertices `(a_{i₀}, b_{j₀}), …, (a_{i_{p+q}}, b_{j_{p+q}})`.  These simplices triangulate the product
of the two simplices.

See more: standard notion (Friedl, Algebraic topology I - VI, Section 80.6, Definition (after Eilenberg and Mac
Lane, 1953)) -/
def crossProduct {V W : Type*} (a : Fin (p + 1) → V) (b : Fin (q + 1) → W) :
    (Fin (p + q + 1) → V × W) →₀ ℤ :=
  ∑ s : Shuffle p q, Finsupp.single (fun t => (a (s.1 t).1, b (s.1 t).2)) s.sign

end Shuffle

end Published2
