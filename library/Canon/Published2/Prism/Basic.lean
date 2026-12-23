/-
The standard triangulation of the prism over a simplex with labelled vertices.
-/
import Mathlib.Algebra.BigOperators.Fin

/-!
# The standard triangulation of a prism

The prism `Δⁿ × I` is the union of `n + 1` simplices of dimension `n + 1`.  If the vertices of
its bottom are called `a 0, …, a n` and the vertices above them `b 0, …, b n`, then the `i`-th
simplex has the vertices `a 0, …, a i, b i, …, b n`.

## Main definitions

* `Published2.Prism.vertices a b i`: the list of the vertices of the `i`-th simplex.
* `Published2.Prism.operator f a b`: the prism operator on cochains, the alternating sum over the
  simplices of the prism of the values of a function of ordered simplices.
-/

namespace Published2.Prism

variable {V : Type*} {n : ℕ}

/-- The **vertices of the `i`-th simplex of a prism**.  The bottom of the prism has the vertices
`a 0, …, a n`, its top the vertices `b 0, …, b n`, with `b j` above `a j`.  The `i`-th of the
`n + 1` simplices into which the prism is cut runs along the bottom as far as `a i`, goes up to
`b i` and runs on along the top: the list is `a 0, …, a i, b i, …, b n`, of length `n + 2`.

See more: standard textbooks
Convention: the vertices are labelled by the elements of any type; labels may be equal. -/
def vertices (a b : Fin (n + 1) → V) (i : Fin (n + 1)) : Fin (n + 2) → V :=
  fun j => if j ≤ i.castSucc then a (i.predAbove j) else b (i.predAbove j)

/-- The **prism operator on cochains**.  A cochain `f` of degree `n + 1` is a function of lists of
`n + 2` vertices with values in a commutative group.  Its value on the prism with bottom
`a 0, …, a n` and top `b 0, …, b n` is the sum over the `n + 1` simplices of the prism of the values
`(-1) ^ i • f (a 0, …, a i, b i, …, b n)`.  For two maps `φ` and `ψ` of sets of vertices and a list
`v` of vertices, the case `a = φ ∘ v` and `b = ψ ∘ v` is the value at `v` of the homotopy operator
between `φ` and `ψ`.

Original citation: Bott, Tu, Differential Forms in Algebraic Topology.
See more: Stacks Project, Tag 09UY; Møller, From singular chains to Alexander Duality, 1.15; Friedman,
Singular intersection homology
See more: standard textbooks
Convention: the operator is defined for every function of ordered simplices. For a homotopy `F` and a singular simplex `σ`, let `f t` be the singular simplex `F ∘ (σ × 1) ∘ [t]`, where `[t]` is the affine simplex of `Δⁿ × I` with vertices `t`; then the sum is the chain `P σ`. -/
def operator {A : Type*} [AddCommGroup A] (f : (Fin (n + 2) → V) → A) (a b : Fin (n + 1) → V) :
    A :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • f (vertices a b i)

end Published2.Prism
