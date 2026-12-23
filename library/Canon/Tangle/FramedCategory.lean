/-
The category of framed tangles of Etingof–Gelaki–Nikshych–Ostrik, Tensor categories,
Remark 8.10.3, as a category: the objects are the sign words, the morphisms are the classes of
framed oriented tangles up to isotopy, and the composition is induced by stacking.

Main declaration: `TangleB.FT`.
-/
import Canon.Tangle.Category
import Canon.Lemmas.Tangle.Ribbon.StackingComp
import Mathlib.CategoryTheory.Category.Cat

open CategoryTheory

namespace TangleB

/-- The category `FT` of framed tangles. Its objects are the words in the two signs, `true`
for a strand directed downwards. The morphisms from `v` to `w` are the classes, up to isotopy
with free ends, of the framed oriented tangles with bottom word `v` and top word `w`
(`TangleB.FramedHom v w`). The identity of `v` is the class of the vertical strands on `v` with
the blackboard framing (`TangleB.FramedHom.strands`). The composite `f ≫ g` is the class of a
member of `g` put on top of a member of `f` (`TangleB.FramedHom.comp`): there is exactly one such
class (`TangleB.FramedHom.existsUnique_isComp`), so the composite does not depend on the members.

See more: le-murakami-universal-vk p.5
See more: le-murakami-universal-vk p.6
See more: egno-tensor-categories p.233
Convention: of the several notions that the pages define this one is the category; its tensor product, braiding and twist are notions apart (`FT.monoidalCategory` and so on); `false` is upwards, as Le–Murakami's -; their end vector `(0, -1, 0)` is taken, a quarter turn from `(1, 0, 0)`: an isomorphic category.
-/
noncomputable def FT : Cat.{0, 0} :=
  @Cat.of (List Bool)
    { Hom := fun v w => FramedHom v w
      id := fun v => FramedHom.strands v
      comp := fun f g => FramedHom.comp f g
      id_comp := FramedHom.strands_comp
      comp_id := FramedHom.comp_strands
      assoc := FramedHom.comp_assoc }

/-- The framed tangle `T` is a member of the morphism `f` of the category of framed tangles: its
class is `f`. -/
def FT.IsMember {v w : FT} (f : v ⟶ w) {a c : ℕ} (T : FramedTangleB a c) : Prop :=
  FramedHom.IsClassOf f T

end TangleB
