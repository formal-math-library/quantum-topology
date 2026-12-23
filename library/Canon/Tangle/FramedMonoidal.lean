/-
The tensor product of the category of framed tangles of Etingof–Gelaki–Nikshych–Ostrik, Tensor
categories, Example 2.3.14 and Remark 8.10.3: sign words are concatenated and framed tangles
are placed side by side.

Main declaration: `TangleB.FT.monoidalCategory`.
-/
import Canon.Tangle.FramedCategory
import Canon.Lemmas.Tangle.Ribbon.ClassCategory

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

/-- The tensor product of the category `FT` of framed tangles. The tensor product of two sign
words is their concatenation, and the unit object is the empty word. The tensor product
`f ⊗ₘ g` of two morphisms is the class of a member of `f` with a member of `g` placed to its
right (`TangleB.FramedHom.tensor`): there is exactly one such class
(`TangleB.FramedHom.existsUnique_isTensor`), so the tensor product does not depend on the
members chosen. The whiskerings `v ◁ f` and `f ▷ w` are the tensor products of `f` with the
class of the vertical strands on `v`, placed to its left, and on `w`, placed to its right. The
associators and the unitors are the identities of the words, moved along the equalities
`(u ++ v) ++ w = u ++ (v ++ w)` and `v ++ [] = v`: they are classes of vertical strands.

See more: egno-tensor-categories p.46
See more: egno-tensor-categories p.233
See more: egno-tensor-categories p.233
Convention: of the notions that the pages define this is the tensor product with its unit and associativity; the category itself (objects, morphisms, composition, identities) is `TangleB.FT`, the braiding `TangleB.FT.braidedCategory`, the duals `TangleB.FT.rigidCategory`, the twist `TangleB.FT.twist`; the objects are sign words, so the sum `m + n` of Example 2.3.14 is the concatenation, whose length is the sum; the first tangle stands on the left, the side of the smaller first coordinate, as in the source; members of the two classes are taken of the same height.
-/
noncomputable instance monoidalCategory : MonoidalCategory FT where
  tensorObj := fun v w : List Bool => v ++ w
  tensorHom f g := FramedHom.tensor f g
  whiskerLeft v _ _ f := FramedHom.tensor (FramedHom.strands v) f
  whiskerRight f w := FramedHom.tensor f (FramedHom.strands w)
  tensorUnit := ([] : List Bool)
  associator u v w := eqToIso (List.append_assoc u v w)
  leftUnitor v := Iso.refl v
  rightUnitor v := eqToIso (List.append_nil v)
  tensorHom_def := FramedHom.monoidal.tensorHom_def
  id_tensorHom_id := FramedHom.monoidal.id_tensorHom_id
  tensorHom_comp_tensorHom := FramedHom.monoidal.tensorHom_comp_tensorHom
  whiskerLeft_id := FramedHom.monoidal.whiskerLeft_id
  id_whiskerRight := FramedHom.monoidal.id_whiskerRight
  associator_naturality := FramedHom.monoidal.associator_naturality
  leftUnitor_naturality := FramedHom.monoidal.leftUnitor_naturality
  rightUnitor_naturality := FramedHom.monoidal.rightUnitor_naturality
  pentagon := FramedHom.monoidal.pentagon
  triangle := FramedHom.monoidal.triangle

/-- The sign word `w` as an object of the category of framed tangles. -/
abbrev of (w : List Bool) : FT := w

end FT

end TangleB
