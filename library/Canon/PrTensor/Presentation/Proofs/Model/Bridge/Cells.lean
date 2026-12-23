import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.PrTensor.Presentation.Proofs.Model.BimHom

/-!
# Bimodule functors of the Morita 3-category as cocontinuous bimodule functors

A morphism of bimodule categories in the sense of `PrTensor.BimodCatB` is the same as a
cocontinuous bimodule functor between the translated bimodules, and their transformations are the
same.

## Main definitions

* `BraidedDualizability.TensModel.toBimHom`, `BraidedDualizability.TensModel.ofBimHom`: the
  translations of 2-morphisms.
* `BraidedDualizability.TensModel.toBimHomTransformation`: the bijection on 3-morphisms.
-/

universe u

noncomputable section

open CategoryTheory Canon.Bridge.PrTensorCells

namespace BraidedDualizability.TensModel

attribute [local instance] bimoduleCategory

variable {k : Type u} [Field k] {C D : PrTensor.TensCat k} {M N P : PrTensor.BimodCatB C D}

/-- A morphism of bimodule categories as a cocontinuous bimodule functor. -/
abbrev toBimHom (f : M ⟶ N) :
    BimHom k (tens C).carrier (tens D).carrier (bimod M).carrier (bimod N).carrier :=
  ⟨bimodHom f, (bimodHom f).rightExactLinear.additive, (bimodHom f).rightExactLinear.linear,
    f.preservesColimits⟩

/-- A cocontinuous bimodule functor as a morphism of bimodule categories. -/
abbrev ofBimHom
    (F : BimHom k (tens C).carrier (tens D).carrier (bimod M).carrier (bimod N).carrier) : M ⟶ N :=
  bimodHomBack F.obj F.property.preservesColimits

/-- Transformations of morphisms of bimodule categories are those of the cocontinuous bimodule
functors. -/
def toBimHomTransformation {f g : M ⟶ N} : (f ⟶ g) ≃ (toBimHom f ⟶ toBimHom g) :=
  transEquiv.trans
    { toFun := fun η ↦ ObjectProperty.homMk η
      invFun := fun θ ↦ θ.hom
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end BraidedDualizability.TensModel

end
