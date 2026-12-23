import Canon.CategoryTheory.Linear.LinearTensor
import Canon.TensorCat.Unitary

/-!
# The dagger on a linear product

The linear product of two complex linear categories `C` and `D` has as objects the pairs formed from
an object of each, and as morphism spaces the tensor products of those of `C` and `D`. When both
categories carry a dagger, so does their linear product, and this file constructs it.

## Main definitions

* `Published3.LinearTensor.dagger P Q`: the conjugate-linear map on morphisms `P ⟶ Q` that takes
  `a ⊗ b` to `a† ⊗ b†`.
* `Published3.LinearTensor.daggerCategory`: the linear product as a dagger category, with this map
  as its dagger.
-/

universe v v' u u'

namespace Published3.LinearTensor

open CategoryTheory TensorCat

variable {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear ℂ C] [DaggerCategory C]

variable {D : Type u'} [Category.{v'} D]
  [Preadditive D] [Linear ℂ D] [DaggerCategory D]

/-- For complex linear categories `C` and `D` with daggers, the conjugate-linear map from morphisms
`X ⟶ Y` of the linear product to morphisms `Y ⟶ X`. It is the tensor product of the dagger of `C` on
the first components and the dagger of `D` on the second, so that `(a ⊗ b)† = a† ⊗ b†`.

See more: standard notion (tensor product of ∗-categories) -/
noncomputable def dagger (X Y : LinearTensor ℂ C D) :
    (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X) :=
  TensorProduct.map (DaggerCategory.dagger (Y := Y.fst) (X := X.fst))
    (DaggerCategory.dagger (Y := Y.snd) (X := X.snd))

/-- The dagger reverses composition: `(s ≫ t)† = t† ≫ s†`. -/
theorem dagger_comp {P Q R : LinearTensor ℂ C D}
    (s : P ⟶ Q) (t : Q ⟶ R) :
    dagger P R (s ≫ t) =
      dagger Q R t ≫ dagger P Q s := by
  -- Composition is bilinear, so it is enough to compare the two sides on pure tensors.
  suffices key : dagger P R (P.compₗ Q R s t) =
      R.compₗ Q P (dagger Q R t) (dagger P Q s) from key
  induction s using TensorProduct.induction_on
  case tmul a b =>
    induction t using TensorProduct.induction_on
    case tmul c d =>
      have first := DaggerCategory.dagger_comp a c
      have second := DaggerCategory.dagger_comp b d
      exact congrArg₂ (TensorProduct.tmul ℂ) first second
    case add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    case zero => simp only [LinearMap.zero_apply, map_zero]
  case add s₁ s₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  case zero => simp only [LinearMap.zero_apply, map_zero]

/-- The dagger is an involution: `s†† = s`. -/
theorem dagger_dagger {P Q : LinearTensor ℂ C D}
    (s : P ⟶ Q) :
    dagger Q P (dagger P Q s) = s := by
  induction s using TensorProduct.induction_on
  case zero => simp only [map_zero]
  case add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  case tmul a b =>
    have first := DaggerCategory.dagger_dagger a
    have second := DaggerCategory.dagger_dagger b
    exact congrArg₂ (TensorProduct.tmul ℂ) first second

/-- The linear product of two complex linear categories with daggers, as a dagger category. Its
objects are pairs of objects and its morphism spaces are tensor products of morphism spaces; the
dagger is the conjugate-linear map with `(a ⊗ b)† = a† ⊗ b†`.

See more: standard notion (tensor product of ∗-categories) -/
noncomputable abbrev daggerCategory :
    DaggerCategory (LinearTensor ℂ C D) :=
  { dagger {P Q} := dagger P Q
    dagger_comp := dagger_comp
    dagger_dagger := dagger_dagger }

end Published3.LinearTensor
