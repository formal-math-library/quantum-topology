/-
The collage of a map of simplicial sets.
-/
import Canon.AlgebraicTopology.Quasicategory.TwoCategory.CorrespondenceDuality

/-!
# The collage of a map

The collage of a map `f : A ⟶ B` of simplicial sets joins `A` and `B`: it has an edge from a vertex
`a` of `A` to a vertex `b` of `B` for every edge of `B` from `f a` to `b`.  For quasi-categories it
is the ∞-category in which the objects of `A` and `B` lie side by side and `f` is the correspondence
between them.

## Main definitions

* `Published2.collage f`: the collage of `f`.
-/

universe u

open CategoryTheory

namespace Published2

/-- The *collage* of a map `f : A ⟶ B` of simplicial sets.  A simplex is a map `ρ : [n] → [1]`, a
simplex of `B` and a lift of its part over `0` to `A`.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.579.
See more: Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 3.3.1;
coll(f,B) before Lemma 3.3.4; Kawase, Double categories of profunctors, arXiv:2504.11099, Example
3.38; Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definition 5.2.2 -/
def collage {A B : SSet.{u}} (f : A ⟶ B) : SSet.{u} :=
  SSet.collageId f

end Published2
