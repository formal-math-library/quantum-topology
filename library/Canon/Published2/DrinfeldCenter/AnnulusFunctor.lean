import Canon.Lemmas.Links2.DrinfeldCenter.AnnularNet
import Canon.Published2.DrinfeldCenter.Induction

/-!
# From the string nets on the annulus to the Drinfeld centre

Kirillov's functor `J` from the category of the string nets on the annulus with colours in `C` to
the Drinfeld centre `Z(C)`. For a spherical fusion category it becomes an equivalence after
idempotent completion.

## Main definitions

* `Published2.DrinfeldCenter.annulusFunctor k C`: the functor `J`.
-/

universe w v u

noncomputable section

namespace Published2.DrinfeldCenter

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.DrinfeldCenter (forget)

/-- The functor `J` from the category of the string nets on the annulus to the Drinfeld centre, for
a pivotal linear monoidal category `C` in which induction `I : C ⥤ Z(C)` exists. A family of
coloured points on the circle, given as the list `V₁, …, Vₙ` of its colours, goes to
`I(V₁ ⊗ ⋯ ⊗ Vₙ)`. A net on the annulus from `V` to `W`, cut open along a radius, is a morphism
`f : X ⊗ V ⟶ W ⊗ X`, where `X` is the strand that crosses the radius. It goes to the morphism
`I(V) ⟶ I(W)` of the centre whose composite with the unit `V ⟶ I(V)` is the partial trace over
`X` of the composite `X ⊗ V ⟶ W ⊗ X ⟶ I(W) ⊗ X ⟶ X ⊗ I(W)` of `f`, the unit of `W` and the
half-braiding of `I(W)`.

Convention: the source has a spherical fusion category, for which this is the category `TensorCat.TubeCat`; it draws the morphism on all summands `Xᵢ ⊗ V ⊗ Xᵢ*` of `I(V)`, here it is given by its restriction to the summand `V` of the unit object, which determines it.

See more: kirillov-string-net-turaev-viro p.18
See more: kirillov-string-net-turaev-viro p.19 -/
def annulusFunctor (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [(forget C).IsRightAdjoint] :
    CutNetCat k C ⥤ DrinfeldCenter C where
  obj L := (induction C).obj (Autonomous.listObj (fun X : C => X) L)
  map a := inducedByNet k a
  map_id _ := inducedByNet_id k _
  map_comp a b := inducedByNet_comp k a b

end Published2.DrinfeldCenter
