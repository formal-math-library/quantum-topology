import Canon.BraidRep.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Combinatorics.Quiver.Covering

/-!
# Splitting trees

Let `V` be an object of a monoidal category and let `W a`, for `a` in a set `I` of charges, be
further objects.  The fusion graph of `V` has an arrow from `a` to `b` for each way in which `V` and
`W a` fuse to `W b`.

* `Published2.FusionTree.Vertices V W`: splitting and fusion operators for the arrows of the fusion
  graph.
* `Published2.FusionTree.tree D u p`: the splitting tree of a path `p` of charges, a morphism to a
  tensor power of `V`.
-/

namespace Published2.FusionTree

open CategoryTheory MonoidalCategory

universe t w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {I : Type w} [Quiver.{t} I]

/-- **Splitting and fusion operators** for the products of an object `V` with the objects `W a`.
Each arrow `e` from `a` to `b` has a splitting operator from `W b` to `V ⊗ W a` and a fusion
operator back. These are dual to each other, and the identity of `V ⊗ W a` is the sum over the
arrows that start at `a`, where one fuses and splits again. For simple objects the splitting
operators of the arrows from `a` to `b` are a basis of the morphisms from `W b` to `V ⊗ W a`, and
the fusion operators are the dual basis.

See more: muger-subfactors-categories-ii p.17
See more: kitaev-anyons p.68
Convention: the first factor is one fixed object V; the W a may be any objects, not only simple ones, and then V ⊗ W a is decomposed as a direct sum of them; no inner product is asked. -/
structure Vertices (V : C) (W : I → C) [∀ a : I, Fintype (Quiver.Star a)] where
  /-- The splitting operator of an arrow. -/
  split {a b : I} (e : a ⟶ b) : W b ⟶ V ⊗ W a
  /-- The fusion operator of an arrow. -/
  fuse {a b : I} (e : a ⟶ b) : V ⊗ W a ⟶ W b
  /-- Splitting and fusing along the same arrow is the identity. -/
  split_fuse_self {a b : I} (e : a ⟶ b) : split e ≫ fuse e = 𝟙 (W b)
  /-- Splitting along an arrow and fusing along another one is zero. -/
  split_fuse_of_ne {a : I} {e f : Quiver.Star a} (h : e ≠ f) : split e.2 ≫ fuse f.2 = 0
  /-- The identity is the sum of all ways of fusing and splitting. -/
  sum_fuse_split (a : I) : ∑ e : Quiver.Star a, fuse e.2 ≫ split e.2 = 𝟙 (V ⊗ W a)

variable {V : C} {W : I → C} [∀ a : I, Fintype (Quiver.Star a)]

/-- The **splitting tree** of a path `a = a₀ → a₁ → ⋯ → aₙ = b` of charges: the morphism from `W b`
to the tensor power `V^{⊗n}` in which a particle `V` is split off on the left at each step, so that
the charges `aₙ₋₁, …, a₀` are left one after the other.  The charge `a` is the vacuum, and `u`
identifies `W a` with the unit object.

See more: rowell-stong-wang-classification-mtc p.45
See more: rowell-wang-math-tqc p.31
Convention: all particles are of the same type `V`, and the tree is the mirror image of the first source's, as the tensor powers are bracketed to the right. -/
def tree (D : Vertices V W) {a : I} (u : W a ⟶ 𝟙_ C) : ∀ {b : I} (p : Quiver.Path a b),
    W b ⟶ BraidRep.tensorPow V p.length
  | _, .nil => u
  | _, .cons p e => D.split e ≫ V ◁ tree D u p

end Published2.FusionTree
