/-
Finite-dimensional vector spaces as a finite tensor category: the unit object of the
3-category of finite tensor categories.
-/
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.Vec
import Canon.TensorCat.TC.Cells

/-!
# The finite tensor category of finite-dimensional vector spaces

`TensorCat.FinTensorCat.vect k` is Mathlib's category `FGModuleCat k` of finite-dimensional
vector spaces over the field `k`, with its tensor product, as a finite tensor category. It
is the unit object for the Deligne tensor product of finite tensor categories.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w

/-- The finite tensor category `Vect_k` of finite-dimensional vector spaces over a field
`k`, with the tensor product of vector spaces. It is the unit object of the symmetric
monoidal 3-category of finite tensor categories: evaluations take values in it and
coevaluations start from it.

See more: dsps-dualizable-tensor-categories p.38
See more: dsps-dualizable-tensor-categories p.42
Convention: the category of finite-dimensional vector spaces is taken with its usual tensor product over k, with which the source uses it as a tensor category and as the unit object of the 3-category. -/
noncomputable def FinTensorCat.vect (k : Type w) [Field k] : FinTensorCat.{w, w, w + 1} k where
  carrier := FGModuleCat.{w} k
  isFiniteAbelian :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun _ _ => inferInstance
      hasFiniteLength := fun V =>
        fgModuleCat_induction_simple_extension HasFiniteLength.zero HasFiniteLength.step V
      enoughProjectives := fgModuleCat_enoughProjectives
      finite_simples := fgModuleCat_finite_simples }
  tensor_bilinear :=
    isRightExactBilinear_curriedTensor_of_rigid k _ fgModuleCat_nonempty_rigidCategory
  rigid := fgModuleCat_nonempty_rigidCategory

end TensorCat
