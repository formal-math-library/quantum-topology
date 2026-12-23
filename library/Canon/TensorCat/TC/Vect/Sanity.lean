import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.TC.Cells.Sanity
import Canon.TensorCat.TC.Vect
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Tests for the finite tensor category of finite-dimensional vector spaces

* Its objects are the finite-dimensional vector spaces and its unit object is the field.
* It is a fusion category: semisimple, with the field as the only simple object up to
  isomorphism and with scalar endomorphisms of the unit object.
* Dimensions multiply under its tensor product, and a space of dimension two is not simple.
* It is the finite tensor category `fgModuleCat k` of finitely generated modules over `k`, over
  which the tests of finite bimodule categories are written.
* It is the unit object for the Deligne tensor product.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Module

universe w

namespace FinTensorCat

variable (k : Type w) [Field k]

/-- The objects of `vect k` are the finite-dimensional vector spaces over `k`. -/
theorem vect_carrier : (vect k).carrier = FGModuleCat.{w} k :=
  rfl

/-- An object of `vect k`, as a finite-dimensional vector space. -/
def vectSpace (X : (vect k).carrier) : FGModuleCat.{w} k :=
  X

/-- The unit object of `vect k` is the field, of dimension one. -/
theorem vect_finrank_unit : finrank k (vectSpace k (𝟙_ (vect k).carrier)) = 1 :=
  finrank_self k

/-- `vect k` is a fusion category: a finite semisimple tensor category with simple unit. -/
theorem vect_isFusion : IsFusion k (vect k).carrier :=
  TensorCat.fgModuleCat_isFusion

/-- `vect k` is semisimple. -/
theorem vect_isSemisimple : IsSemisimple (vect k).carrier :=
  fgModuleCat_isSemisimple

/-- Every simple object of `vect k` is isomorphic to the unit object. -/
theorem vect_simple_iso_unit (X : (vect k).carrier) (hX : Simple X) :
    Nonempty (X ≅ 𝟙_ (vect k).carrier) :=
  letI : Simple (vectSpace k X) := hX
  fgModuleCat_simple_iso (vectSpace k X)

/-- The endomorphisms of the unit object of `vect k` are the scalars. -/
theorem vect_unit_end : Function.Bijective (algebraMap k (End (𝟙_ (vect k).carrier))) :=
  fgModuleCat_unit_end

/-- The dimension of a tensor product in `vect k` is the product of the dimensions. -/
theorem vect_finrank_tensor (V W : (vect k).carrier) :
    finrank k (vectSpace k (V ⊗ W)) = finrank k (vectSpace k V) * finrank k (vectSpace k W) :=
  finrank_tensorProduct

/-- A simple object of `vect k` has dimension one. -/
theorem vect_finrank_of_simple (X : (vect k).carrier) (hX : Simple X) :
    finrank k (vectSpace k X) = 1 :=
  (fgModuleCat_simple_iff_finrank_eq_one (vectSpace k X)).1 hX

/-- The plane `k × k` is an object of `vect k` that is not simple. -/
theorem vect_not_simple_plane : ¬ Simple (FGModuleCat.of k (k × k) : (vect k).carrier) := by
  intro h
  have h1 := vect_finrank_of_simple k (FGModuleCat.of k (k × k)) h
  have h2 : finrank k (k × k) = 2 := by simp
  have h3 : finrank k (vectSpace k (FGModuleCat.of k (k × k))) = finrank k (k × k) := rfl
  omega

/-- `vect k` is the finite tensor category of finitely generated modules over the algebra
`k`, over which the tests of finite bimodule categories are written. -/
theorem vect_eq_fgModuleCat : vect k = fgModuleCat k :=
  rfl

/-- `vect k` is the unit object for the Deligne tensor product: each finite tensor category `C`
is `C ⊠ Vect` and `Vect ⊠ C`, through the unit constraints. -/
theorem exists_product_vect (C : FinTensorCat.{w, w, w + 1} k) :
    (∃ T : Product C (vect k) C, T.IsRightUnit) ∧ ∃ T : Product (vect k) C C, T.IsLeftUnit :=
  ⟨C.exists_product_isRightUnit, C.exists_product_isLeftUnit⟩

end FinTensorCat

end TensorCat
