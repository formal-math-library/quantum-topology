/-
The category of finite-dimensional Hilbert spaces.
-/
import Canon.TensorCat.Unitary
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The category of finite-dimensional Hilbert spaces

The finite-dimensional complex Hilbert spaces and all linear maps between them form a symmetric
monoidal category, with the tensor product of Hilbert spaces.  The adjoints of linear maps are a
dagger on it, for which the structure isomorphisms are unitary.

## Main definitions

* `Published3.Hilb`: the category, with its linear and symmetric monoidal structures.
* `Published3.Hilb.adjoint`: the dagger.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace Published3

/-- The **category of finite-dimensional Hilbert spaces** over the complex numbers.  A morphism is
any linear map.  The tensor product is that of Hilbert spaces, in which `x ⊗ y` and `x' ⊗ y'` have
the inner product `⟪x, x'⟫ * ⟪y, y'⟫`, and the unit object is `ℂ`.

See more: standard textbooks -/
structure Hilb : Type 1 where
  /-- The underlying vector space. -/
  space : Type
  /-- The norm of the Hilbert space. -/
  [normedAddCommGroup : NormedAddCommGroup space]
  /-- The inner product. -/
  [innerProductSpace : InnerProductSpace ℂ space]
  /-- The space has finite dimension. -/
  [finiteDimensional : FiniteDimensional ℂ space]

namespace Hilb

instance (X : Hilb) : NormedAddCommGroup X.space := X.normedAddCommGroup

instance (X : Hilb) : InnerProductSpace ℂ X.space := X.innerProductSpace

instance (X : Hilb) : FiniteDimensional ℂ X.space := X.finiteDimensional

instance : Category Hilb where
  Hom X Y := X.space →ₗ[ℂ] Y.space
  id _ := LinearMap.id
  comp f g := g ∘ₗ f

instance : Preadditive Hilb where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.space →ₗ[ℂ] Y.space))
  add_comp _ _ _ _ _ g := LinearMap.comp_add _ _ g
  comp_add _ _ _ f _ _ := LinearMap.add_comp f _ _

instance : Linear ℂ Hilb where
  homModule X Y := inferInstanceAs (Module ℂ (X.space →ₗ[ℂ] Y.space))
  smul_comp _ _ _ c f g := LinearMap.comp_smul g c f
  comp_smul _ _ _ f c g := LinearMap.smul_comp c g f

/-- A linear equivalence of Hilbert spaces as an isomorphism. -/
def isoOf {X Y : Hilb} (e : X.space ≃ₗ[ℂ] Y.space) : X ≅ Y where
  hom := e.toLinearMap
  inv := e.symm.toLinearMap
  hom_inv_id := LinearMap.ext e.symm_apply_apply
  inv_hom_id := LinearMap.ext e.apply_symm_apply

instance : MonoidalCategoryStruct Hilb where
  tensorObj X Y := ⟨X.space ⊗[ℂ] Y.space⟩
  tensorUnit := ⟨ℂ⟩
  whiskerLeft X _ _ f := f.lTensor X.space
  whiskerRight f Y := f.rTensor Y.space
  tensorHom f g := TensorProduct.map f g
  associator X Y Z := isoOf (TensorProduct.assoc ℂ X.space Y.space Z.space)
  leftUnitor X := isoOf (TensorProduct.lid ℂ X.space)
  rightUnitor X := isoOf (TensorProduct.rid ℂ X.space)

instance : MonoidalCategory Hilb where
  tensorHom_def _ _ := TensorProduct.ext' fun _ _ => rfl
  id_tensorHom_id _ _ := TensorProduct.map_id
  tensorHom_comp_tensorHom _ _ _ _ := TensorProduct.ext' fun _ _ => rfl
  whiskerLeft_id X Y := LinearMap.lTensor_id X.space Y.space
  id_whiskerRight X Y := LinearMap.rTensor_id Y.space X.space
  associator_naturality _ _ _ := TensorProduct.ext_threefold fun _ _ _ => rfl
  leftUnitor_naturality {X Y} (f : X.space →ₗ[ℂ] Y.space) :=
    TensorProduct.ext' fun (a : ℂ) x => (map_smul f a x).symm
  rightUnitor_naturality {X Y} (f : X.space →ₗ[ℂ] Y.space) :=
    TensorProduct.ext' fun x (a : ℂ) => (map_smul f a x).symm
  pentagon _ _ _ _ := TensorProduct.ext_fourfold fun _ _ _ _ => rfl
  triangle _ _ := TensorProduct.ext_threefold fun x (a : ℂ) y =>
    (TensorProduct.smul_tmul a x y).symm

instance : SymmetricCategory Hilb where
  braiding X Y := isoOf (TensorProduct.comm ℂ X.space Y.space)
  braiding_naturality_right _ _ _ _ := TensorProduct.ext' fun _ _ => rfl
  braiding_naturality_left _ _ := TensorProduct.ext' fun _ _ => rfl
  hexagon_forward _ _ _ := TensorProduct.ext_threefold fun _ _ _ => rfl
  hexagon_reverse _ _ _ :=
    TensorProduct.ext <| LinearMap.ext fun _ => TensorProduct.ext' fun _ _ => rfl
  symmetry _ _ := TensorProduct.ext' fun _ _ => rfl

/-- The **dagger** of the category of finite-dimensional Hilbert spaces: the adjoint `f† : Y ⟶ X` of
a linear map `f : X ⟶ Y`.

See more: baez-dolan-higher-dimensional-algebra-tqft p.5 -/
@[instance_reducible]
def adjoint : TensorCat.DaggerCategory Hilb where
  dagger {X Y} := (LinearMap.adjoint : (X.space →ₗ[ℂ] Y.space) ≃ₗ⋆[ℂ] _).toLinearMap
  dagger_comp f g := LinearMap.adjoint_comp g f
  dagger_dagger f := LinearMap.adjoint_adjoint f

end Hilb

end Published3

end
