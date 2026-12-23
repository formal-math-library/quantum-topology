/-
The blocks into which a normal surface cuts a tetrahedron.
-/
import Canon.NormalSurfaces.Counting

/-!
# Blocks

A normal surface cuts a tetrahedron into blocks.  However many discs there are, all but a few of the
blocks lie between two discs of one type and are products of a disc and an interval.

## Main definitions

* `Published3.IsBlock S B`: the set `B` is a block of the tetrahedron cut along `S`.
* `Published3.IsProductBlock S B`: this block is a product block.
-/

namespace Published3

open NormalSurface NormalSurfaces

/-- The set `B` is a **block** of the tetrahedron cut along its subset `S`: the closure of a
component of the complement of `S`.  Here `S` is the part of a normal or an almost normal surface in
the tetrahedron, a union of disjoint normal discs and at most one almost normal piece.

See more: schleimer-sphere-recognition-lies p.9
Convention: a condition on any two subsets of the tetrahedron; nothing is asked of `S`. -/
def IsBlock (S B : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  ∃ y ∉ S, B = closure (connectedComponentIn Sᶜ y)

/-- The set `B` is a **product block** of the tetrahedron cut along its subset `S`: a block that
contains exactly two normal discs, and these are of the same type.

See more: schleimer-sphere-recognition-lies p.9
Convention: the block has no other point in common with `S` than those of the two discs, so it contains no part of an almost normal piece; the type `k` of a disc is given by the corners `discSide k` on one side of it. -/
def IsProductBlock (S B : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  IsBlock S B ∧ ∃ k D D', IsDiscSeparating (discSide k) D ∧ IsDiscSeparating (discSide k) D' ∧
    Disjoint D D' ∧ B ∩ S = D ∪ D'

end Published3
