/-
The Euler form of a Coxeter element.
-/
import Canon.Coxeter.TitsCone
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The Euler form of a Coxeter element

Let `V` be the real vector space with the simple roots `e_s` of a Coxeter group as a basis, with the
invariant symmetric form `⟨e_s, e_t⟩ = -2 cos (π / m_st)`, `⟨e_s, e_s⟩ = 2`.  An order `s₁, …, s_n`
of the simple reflections gives the Coxeter element `c = s₁ ⋯ s_n` and splits the form into two
triangular halves.  One of them is the Euler form `E` of `c`, with `⟨x, y⟩ = E (x, y) + E (y, x)`.

The names come from quivers.  An arrow between two vertices corresponds to `m_st = 3`, no arrow to
`m_st = 2`.  If there is at most one arrow between two vertices, and all arrows lead from later to
earlier vertices, then `E` is the Euler form of the quiver.

## Main definitions

* `Published3.Coxeter.eulerMatrix M l`: the matrix of the Euler form in the basis of simple roots.
* `Published3.Coxeter.eulerForm M l`: the Euler form.
* `Published3.Coxeter.projectiveRoot M l s`: the root `s₁ ⋯ s_(i-1) e_(s_i)`.
-/

namespace Published3.Coxeter

variable {B : Type*} [DecidableEq B] (M : CoxeterMatrix B) (l : List B)

/-- The matrix of the **Euler form** in the basis of the simple roots, for the order of the simple
reflections that is given by the list `l`: it has the entries `1` on the diagonal, and the entry at
`(s, t)`, `s ≠ t`, is `⟨e_s, e_t⟩ = -2 cos (π / m_st)` if `s` comes after `t` in `l` and `0` if
not.

See more: standard notion (N. Reading and D. E. Speyer, Sortable elements in infinite Coxeter groups, Section 3)
Convention: of the two triangular halves of the invariant form the one is taken for which the Coxeter element `c = s₁ ⋯ s_n` satisfies `E (c x, y) = -E (y, x)`, so an entry can differ from `0` only where `s` comes after `t`; the other half is the Euler form of `c⁻¹`; a letter that is not in the list counts as coming after all letters of the list, and a repeated letter counts at its first place. -/
noncomputable def eulerMatrix : Matrix B B ℝ :=
  Matrix.of fun s t => if s = t then 1
    else if l.idxOf t < l.idxOf s then M.geometricCartanMatrix s t else 0

variable [Fintype B]

/-- The **Euler form** of the Coxeter element `c = s₁ ⋯ s_n`, for the order `l = [s₁, …, s_n]` of
the simple reflections: the bilinear form `E` on the space with the simple roots as a basis that has
`E (e_s, e_s) = 1`, `E (e_s, e_t) = ⟨e_s, e_t⟩` if `s` comes after `t`, and `E (e_s, e_t) = 0` if
`s` comes before `t`.

See more: standard notion (N. Reading and D. E. Speyer, Sortable elements in infinite Coxeter groups, Section 3)
Convention: of the two triangular halves of the invariant form the one is taken for which `E (c x, y) = -E (y, x)`, as for a quiver with arrows from later to earlier letters; the other half is the Euler form of `c⁻¹`; for lists that do not contain every letter once see `eulerMatrix`. -/
noncomputable def eulerForm : LinearMap.BilinForm ℝ (B → ℝ) :=
  Matrix.toBilin' (eulerMatrix M l)

/-- The root `s₁ ⋯ s_(i-1) e_(s_i)` at the letter `s = s_i` of the word `l = [s₁, …, s_n]` in the
simple reflections.  For a quiver with at most one arrow between two vertices, whose arrows lead
from later to earlier vertices, it is the dimension vector of the indecomposable **projective
representation** at the vertex `s`.

See more: standard notion (I. N. Bernstein, I. M. Gelfand and V. A. Ponomarev, Coxeter functors and Gabriel's theorem)
Convention: the order of the letters is that of a quiver with arrows from later to earlier letters, as for `eulerForm`; for a letter that is not in the word the whole word is applied. -/
noncomputable def projectiveRoot (s : B) : B → ℝ :=
  M.titsRepresentation (M.toCoxeterSystem.wordProd (l.take (l.idxOf s))) (Pi.single s 1)

end Published3.Coxeter
