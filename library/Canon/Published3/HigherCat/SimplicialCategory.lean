/-
The Segal condition for simplicial categories.
-/
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Simplicial categories with the Segal condition

A simplicial category `X` can be read as a diagram of strings: `X_n` is the category of strings of
length `n`, which have `n + 1` vertices in `X_0`.  The Segal condition says that strings of length
`m` and `n` can be joined at a vertex, and that every string of length `m + n` arises in this way.
Simplicial categories with this property are the double categories whose composition in one
direction is associative up to isomorphism.

## Main definitions

* `Published3.SimplicialCategory.segalFunctor X m n`: the functor from `X_(m + n)` to the
  categorical pullback of `X_m` and `X_n` over `X_0`.
* `Published3.SimplicialCategory.IsSegal X`: the Segal condition.
-/

universe v u

open CategoryTheory Simplicial Opposite Limits

namespace Published3.SimplicialCategory

variable (X : SimplexCategoryᵒᵖ ⥤ Cat.{v, u})

/-- The vertex number `i` of strings of length `n`. -/
def vertex {n : ℕ} (i : Fin (n + 1)) : X.obj (op ⦋n⦌) ⥤ X.obj (op ⦋0⦌) :=
  (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op).toFunctor

/-- The part of length `l` that begins at the vertex number `j` of strings of length `n`. -/
def part {n : ℕ} (j l : ℕ) (h : j + l ≤ n) : X.obj (op ⦋n⦌) ⥤ X.obj (op ⦋l⦌) :=
  (X.map (SimplexCategory.subinterval j l h).op).toFunctor

/-- The vertices of a part are vertices of the string. -/
theorem part_comp_vertex {n : ℕ} (j l : ℕ) (h : j + l ≤ n) (i : Fin (l + 1)) :
    part X j l h ⋙ vertex X i = vertex X ⟨j + i, by lia⟩ :=
  congrArg Cat.Hom.toFunctor ((X.map_comp _ _).symm.trans
    (congrArg (X.map ·.op) (SimplexCategory.const_subinterval_eq j l h i)))

/-- The **Segal functor** of a simplicial category `X` at `(m, n)`: it sends a string of length
`m + n` to its first part, of length `m`, and its last part, of length `n`, in the categorical
pullback `X_m ×_(X_0) X_n`.  The objects of this pullback are the triples of a string of length `m`,
a string of length `n` and an isomorphism from the last vertex of the first to the first vertex of
the second.

See more: standard notion (Lurie, On the classification of topological field theories, Definition 2.1.15, for simplicial spaces) -/
def segalFunctor (m n : ℕ) :
    X.obj (op ⦋m + n⦌) ⥤ CategoricalPullback (vertex X (Fin.last m)) (vertex X (0 : Fin (n + 1))) :=
  (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    { fst := part X 0 m (by lia)
      snd := part X m n le_rfl
      iso := eqToIso ((part_comp_vertex X 0 m _ _).trans
        ((congrArg (vertex X) (Fin.ext (by simp))).trans (part_comp_vertex X m n _ _).symm)) }

/-- A simplicial category satisfies the **Segal condition** when all its Segal functors
`X_(m + n) ⥤ X_m ×_(X_0) X_n` are equivalences of categories.

See more: standard notion (Lurie, On the classification of topological field theories, Definition 2.1.15, for simplicial spaces) -/
def IsSegal : Prop :=
  ∀ m n, (segalFunctor X m n).IsEquivalence

end Published3.SimplicialCategory
