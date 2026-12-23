/-
The symmetric monoidal category of the representations of a group functor.
-/
import Canon.Published2.GroupFunctor.Tensor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The monoidal category of representations

The representations of a group functor `G` over a commutative ring `k` form a symmetric monoidal
category under the tensor product, with the trivial representation on `k` as unit.  The associator,
the unitors and the braiding are those of the modules.

## Main definitions

* `Published2.GroupFunctor.Rep.monoidalCategory`: the monoidal category of the representations.
* `Published2.GroupFunctor.Rep.symmetricCategory`: its symmetric braiding.
-/

universe u

open CategoryTheory TensorProduct MonoidalCategory

noncomputable section

namespace Published2.GroupFunctor.Rep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

instance instMonoidalCategoryStruct : MonoidalCategoryStruct (Rep G) where
  tensorObj := tensorObj
  tensorUnit := trivial G k
  tensorHom f g := ⟨TensorProduct.map f.1 g.1, fun R t => endMul_comp_map (f.2 R t) (g.2 R t)⟩
  whiskerLeft V _ _ g := ⟨g.1.lTensor V, fun R t => endMul_comp_map ((𝟙 V : V ⟶ V).2 R t) (g.2 R t)⟩
  whiskerRight f W :=
    ⟨f.1.rTensor W, fun R t => endMul_comp_map (f.2 R t) ((𝟙 W : W ⟶ W).2 R t)⟩
  associator V W U := isoOfLinearEquiv (TensorProduct.assoc k V W U) fun _ _ =>
    endMul_comp_assoc _ _ _
  leftUnitor V := isoOfLinearEquiv (TensorProduct.lid k V) fun _ _ => comp_lid _
  rightUnitor V := isoOfLinearEquiv (TensorProduct.rid k V) fun _ _ => comp_rid _

instance instFaithfulForget : (forget G).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

/-- The **monoidal category of the representations** of `G`: the tensor product of representations,
with the trivial representation on `k` as unit; the tensor product of morphisms, the associator
and the unitors are those of the modules.

See more: Ciappara, Williamson, Lectures on the geometry and modular representation theory of algebraic
groups, arXiv:2004.14791, Remark 2.5; Heunen and Vicary, Categorical Quantum Mechanics -/
instance monoidalCategory : MonoidalCategory (Rep G) :=
  Monoidal.induced (forget G)
    { μIso := fun V W => Iso.refl _
      εIso := Iso.refl _
      associator_eq := fun V W U => ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      leftUnitor_eq := fun V => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      rightUnitor_eq := fun V => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

instance instMonoidalPreadditive : MonoidalPreadditive (Rep G) where
  whiskerLeft_zero := hom_ext (LinearMap.lTensor_zero _)
  zero_whiskerRight := hom_ext (LinearMap.rTensor_zero _)
  whiskerLeft_add _ _ := hom_ext (LinearMap.lTensor_add _ _ _)
  add_whiskerRight _ _ := hom_ext (LinearMap.rTensor_add _ _ _)

instance instMonoidalLinear : MonoidalLinear k (Rep G) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext (LinearMap.lTensor_smul _ _ _)
  smul_whiskerRight _ _ _ _ _ := hom_ext (LinearMap.rTensor_smul _ _ _)

/-- The **symmetry of the representations** of `G`: the flip of the tensor factors is an
isomorphism from `V ⊗ W` to `W ⊗ V`, and makes the monoidal category of the representations
symmetric.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: Naaijkens, Quantum Spin Systems on Infinite Lattices, arXiv:1311.2717, Remark 5.3.8; Cohen,
Bundles, Homotopy, and Manifolds, Definition 10.13 -/
instance symmetricCategory : SymmetricCategory (Rep G) where
  braiding V W := isoOfLinearEquiv (TensorProduct.comm k V W) fun _ _ => endMul_comp_comm _ _
  braiding_naturality_right _ _ _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)
  braiding_naturality_left _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)
  hexagon_forward _ _ _ := hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  hexagon_reverse _ _ _ := hom_ext (TensorProduct.ext (LinearMap.ext fun _ =>
    TensorProduct.ext' fun _ _ => rfl))
  symmetry _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)

end Published2.GroupFunctor.Rep
