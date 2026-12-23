/-
Vertex models for diagrams of links and tangles.
-/
import Canon.Diagram.Sliced
import Mathlib.Data.Matrix.Mul

/-!
# Vertex models of link diagrams

A diagram of a link or a tangle in general position with respect to the height is cut by its
crossings, maxima and minima into segments.  A vertex model computes a number from it as in
statistical mechanics: the segments are labelled in all possible ways by the elements of a finite
set, each labelling has as its weight the product of local weights at the crossings, maxima and
minima, and the weights of all labellings are added.  For a tangle the labels of the end points are
kept fixed, and the sums are the entries of the matrix of a linear map between tensor powers.

## Main definitions

* `Published2.VertexModel S k`: the local weights, for the labels `S` and with values in `k`.
* `Published2.VertexModel.simpleOperator`, `Published2.VertexModel.operator`: the operators of a row
  of elementary pieces and of a sliced tangle diagram.
* `Published2.VertexModel.IsRegular`: the operators respect the Turaev moves of framed tangles.
-/

namespace Published2

universe u v

open Diagram

/-- A **vertex model** for diagrams of links and tangles in general position with respect to the
height.  For a set `S` of labels it gives a weight in `k` to every crossing, maximum and minimum
whose ends are labelled by elements of `S`.  A vertical strand is a part of one segment: it has the
weight `1` if its two ends have the same label, and `0` otherwise.

See more: Jones, On knot invariants related to some statistical mechanical models (1989)
See more: gaiotto-witten-knot-invariants-four p.70
See more: gaiotto-witten-knot-invariants-four p.68
Convention: the second source has two labels and the weights of the Jones polynomial, here the labels and the weights are arbitrary; the weights of a piece form a matrix, whose rows are the labellings of its top ends and whose columns are those of its bottom ends, read from left to right. -/
structure VertexModel (S : Type u) (k : Type v) [DecidableEq S] [CommSemiring k] where
  /-- The weights of an elementary piece with labelled ends. -/
  weight (e : Elementary) : Matrix (Fin (e.ends true) → S) (Fin (e.ends false) → S) k
  /-- The two ends of a vertical strand have the same label. -/
  weight_id (a b : S) : weight .id (fun _ => a) (fun _ => b) = if a = b then 1 else 0

namespace VertexModel

variable {S : Type u} {k : Type v} [DecidableEq S] [CommSemiring k]

/-- The **operator of a simple tangle**, a row of elementary pieces side by side, in a vertex model:
the tensor product of the operators of its pieces.  It is given by its matrix, whose entry at a
labelling `x` of the top ends and a labelling `y` of the bottom ends is the product of the weights
of the pieces.

See more: cdm-vassiliev-book p.53
See more: gaiotto-witten-knot-invariants-four p.70 -/
def simpleOperator (M : VertexModel S k) :
    ∀ s : List Elementary, Matrix (Fin (simpleEnds s true) → S) (Fin (simpleEnds s false) → S) k
  | [] => fun _ _ => 1
  | e :: s => fun x y =>
    M.weight e (fun i => x (Fin.castAdd _ i)) (fun i => y (Fin.castAdd _ i)) *
      M.simpleOperator s (fun i => x (Fin.natAdd _ i)) fun i => y (Fin.natAdd _ i)

variable [Fintype S]

/-- The **operator of a sliced tangle diagram** with `b` end points at the bottom and `t` at the
top, in a vertex model.  It is given by its matrix: the entry at a labelling of the top ends and a
labelling of the bottom ends is the sum of the weights of all labellings of the diagram that agree
with them at the ends, where the weight of a labelling is the product of the weights of the pieces.
The operator of a product of diagrams is the composition of their operators, and vertical strands
have the identity.

See more: cdm-vassiliev-book p.53
See more: costantino-le-stated-skein p.48
See more: gaiotto-witten-knot-invariants-four p.70
Convention: a diagram is cut into rows of elementary pieces, listed from the top one down, and its operator is the product of the matrices of its rows; the operator of a link diagram has a single entry, the state sum of the link diagram. -/
def operator (M : VertexModel S k) :
    ∀ (w : List (List Elementary)) (b t : ℕ), IsSliced w b t → Matrix (Fin t → S) (Fin b → S) k
  | [], _, _, h => (1 : Matrix _ _ k).submatrix (fun x => x ∘ Fin.cast h) id
  | s :: w, b, _, h =>
    (M.simpleOperator s).submatrix (fun x => x ∘ Fin.cast h.1) id * M.operator w b _ h.2

/-- A vertex model is **regular** if the operators of the two sides of each of the Turaev moves of
framed tangles agree.  The operator of a diagram then depends only on the framed tangle that the
diagram represents.

See more: cdm-vassiliev-book p.31
See more: cdm-vassiliev-book p.33
See more: cdm-vassiliev-book p.53
Convention: the moves of the unoriented case, with the framed version of the first one; the remaining move, which changes the heights of pieces far from each other, is respected by all vertex models. -/
structure IsRegular (M : VertexModel S k) : Prop where
  /-- The framed version of the first move: a curl changes sides. -/
  move_one : M.operator [[.id, .max], [.crossPos, .id], [.id, .min]] 1 1 (by decide) =
      M.operator [[.max, .id], [.id, .crossPos], [.min, .id]] 1 1 (by decide) ∧
    M.operator [[.id, .max], [.crossNeg, .id], [.id, .min]] 1 1 (by decide) =
      M.operator [[.max, .id], [.id, .crossNeg], [.min, .id]] 1 1 (by decide)
  /-- The second move: two crossings cancel. -/
  move_two : M.operator [[.crossPos], [.crossNeg]] 2 2 (by decide) = 1 ∧
    M.operator [[.crossNeg], [.crossPos]] 2 2 (by decide) = 1
  /-- The third move: a strand passes a crossing. -/
  move_three : M.operator [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]] 3 3 (by decide) =
    M.operator [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]] 3 3 (by decide)
  /-- The fourth move: a maximum and a minimum cancel. -/
  move_four : M.operator [[.max, .id], [.id, .min]] 1 1 (by decide) = 1 ∧
    M.operator [[.id, .max], [.min, .id]] 1 1 (by decide) = 1
  /-- The fifth move: a strand below a maximum changes sides. -/
  move_five : M.operator [[.id, .max], [.crossPos, .id]] 3 1 (by decide) =
    M.operator [[.max, .id], [.id, .crossNeg]] 3 1 (by decide)
  /-- The fifth move with the other crossings. -/
  move_five' : M.operator [[.id, .max], [.crossNeg, .id]] 3 1 (by decide) =
    M.operator [[.max, .id], [.id, .crossPos]] 3 1 (by decide)

end VertexModel

end Published2
