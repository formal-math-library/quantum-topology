/-
State sums over labelled planar tangles, after V. F. R. Jones, Planar algebras I, Example 2.6.
-/
import Canon.PlanarAlgebra.Tangle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# State sums over labelled planar tangles

Let `I` be a finite set of indices and let every label of size `k` stand for a tensor with `k`
upper and `k` lower indices. A state of a labelled planar tangle gives each string an index. It
gives an entry of the tensor at each box, and the tensor of the tangle is obtained by summing the
products of these entries over the states whose indices at the end points are prescribed.

A tangle in generic position is read slice by slice from the top. A state is then a sequence of
rows of indices, one between any two slices, which agree along the strings.

## Main definitions

* `Published.PlanarAlgebra.sliceTensor`: the tensor of one slice.
* `Published.PlanarAlgebra.stateSum`: the tensor of a tangle in generic position.
-/

universe u v w

namespace Published.PlanarAlgebra

open PlanarAlgebraB

variable {L : ℕ → Type u} {I : Type v} {K : Type w} [DecidableEq I] [CommRing K]

/-- The tensor of a slice, in the indices at its upper and at its lower end points: that of the
label for a box, and for a cup or a cap the one whose entry is `1` if the two ends of the string
have the same index and `0` otherwise. -/
def sliceTensor (A : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) :
    (g : Slice L) → Matrix (Fin g.top → I) (Fin g.bot → I) K
  | (_, Sum.inl false) => fun (x : Fin 2 → I) _ => if x 0 = x 1 then 1 else 0
  | (_, Sum.inl true) => fun _ (y : Fin 2 → I) => if y 0 = y 1 then 1 else 0
  | (_, Sum.inr ⟨k, l⟩) => A k l

/-- The state sum of a labelled planar tangle in generic position, given by its slices from top
to bottom, for tensors `A k l` at the boxes labelled `l`. The entry at the rows of indices `r` and
`r'` is the sum over the states of the tangle, which give an index to every string, with the
indices `r` at the top and `r'` at the bottom; a state contributes the product over the boxes of
the entries of their tensors at the indices of the strings that end there.

See more: jones-planar-algebras-i p.38
Convention: the indices at the top of a tangle or box come first, those at the bottom second, both read from the left; a state is read row by row, one row of indices above each slice; only words whose slices fit together below the row `r` are tangles, and for all others the value has no meaning. -/
def stateSum [Fintype I] (A : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) :
    List (Slice L) → List I → List I → K
  | [], r, r' => if r = r' then 1 else 0
  | g :: w, r, r' => ∑ x : Fin g.top → I, ∑ y : Fin g.bot → I,
      if (r.drop g.pos).take g.top = List.ofFn x then
        sliceTensor A g x y *
          stateSum A w (r.take g.pos ++ List.ofFn y ++ r.drop (g.pos + g.top)) r'
      else 0

end Published.PlanarAlgebra
