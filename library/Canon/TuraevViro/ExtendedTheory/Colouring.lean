/-
The colourings of an extended surface by objects of the Drinfeld centre.
-/
import Canon.TensorCat.DrinfeldCenter
import Canon.TuraevViro.Extended.DiscClosure

/-!
# Coloured extended surfaces

An extended surface is a closed surface with disjoint embedded discs.  In the extended
Turaev–Viro theory of a category each disc carries an object of the Drinfeld centre.

* `TuraevViro.colouring`: the colourings of an extended surface with a cell decomposition.
-/

open CategoryTheory TensorCat

universe v u

namespace TuraevViro

/-- The colourings of an extended surface by objects of the Drinfeld centre of `C`: the choices
of one object for every embedded disc.  The surface is given by a cell decomposition `S`, whose
2-cells are triangles and the discs, numbered by `ι`; the triangles carry no colour.

See more: kirillov-balsam-turaev-viro-extended-tqft p.25
See more: kirillov-balsam-turaev-viro-extended-tqft p.23 -/
abbrev colouring {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (_S : DiscClosure K P v) (C : Type u) [Category.{v} C]
    [MonoidalCategory C] : Type (max u v) :=
  ι → DrinfeldCenter C

end TuraevViro
