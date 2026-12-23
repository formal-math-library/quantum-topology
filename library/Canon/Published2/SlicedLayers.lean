import Canon.Diagram.RegularIsotopy
import Canon.Diagram.Sliced

/-!
# The layers of a sliced tangle diagram

A sliced diagram is a product of rows, each of them elementary tangles side by side. It can be cut
further into layers that hold a single crossing, cup or cap among straight strands. These layers,
from the bottom up, are the word of the diagram in the generators of the category of oriented
tangles.

## Main definitions

* `Published2.SlicedLayers.rowLayers p s t b`: the layers of a row.
* `Published2.SlicedLayers.layers w o`: the layers of an oriented sliced diagram.
-/

namespace Published2.SlicedLayers

open Diagram Diagram.Layered

/-- The layers of the row `s` of elementary tangles with the directions `t` of its upper and `b` of
its lower ends, from the bottom up: each piece other than a vertical strand has a layer of its own,
and pieces on the left come before those on the right. The strands `p` run straight on the left of
the row.

See more: cdm-vassiliev-book p.31
Convention: upwards is `true`; a maximum is a cap and a minimum a cup, as the layers are read from the bottom up; the reading of a row stops where the numbers of ends do not fit its pieces. -/
def rowLayers (p : List Bool) :
    List Elementary → List Bool → List Bool → List (Layer Bool PEmpty.{1})
  | .id :: s, x :: t, _ :: b => rowLayers (p ++ [x]) s t b
  | .crossPos :: s, x :: x' :: t, y :: y' :: b =>
    (p, .cross y y' true, b) :: rowLayers (p ++ [x, x']) s t b
  | .crossNeg :: s, x :: x' :: t, y :: y' :: b =>
    (p, .cross y y' false, b) :: rowLayers (p ++ [x, x']) s t b
  | .max :: s, t, _ :: y' :: b => (p, .cap y', b) :: rowLayers p s t b
  | .min :: s, x :: x' :: t, b => (p, .cup x, b) :: rowLayers (p ++ [x, x']) s t b
  | _, _, _ => []

/-- The word in oriented elementary tangles of the sliced diagram `w` with the orientation `o`: the
layers of its rows, from the bottom up.

See more: cdm-vassiliev-book p.31
Convention: the rows and the lines of directions are listed from the top down, the layers from the bottom up. -/
def layers : List (List Elementary) → List (List Bool) → List (Layer Bool PEmpty.{1})
  | s :: w, t :: b :: o => layers w (b :: o) ++ rowLayers [] s t b
  | _, _ => []

end Published2.SlicedLayers
