/-
The monoidal category of comodules over a bialgebra.
-/
import Canon.Lemmas.RingTheory.CoquasitriangularBraiding
import Canon.RingTheory.Coalgebra.ComoduleCategory
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.RingTheory.Bialgebra.GroupLike

/-!
# The monoidal category of left comodules over a bialgebra

Over a bialgebra `H` the tensor product over `k` of two left comodules has the coaction
`x ⊗ y ↦ ∑ x₋₁ y₋₁ ⊗ x₀ ⊗ y₀`, and `k` has the coaction `1 ↦ 1 ⊗ 1`. With the associativity
and unit maps of modules this makes `ComodCat k H` a monoidal category.
-/

noncomputable section

open CategoryTheory TensorProduct ComoduleBraiding

universe u

namespace ComodCat

variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]

/-- An invertible linear map that commutes with the coactions is an isomorphism of comodules. -/
def isoOfLinearEquiv {P Q : ComodCat.{u} k H} (e : P.carrier ≃ₗ[k] Q.carrier)
    (h : Q.comodule.coact ∘ₗ e.toLinearMap = e.toLinearMap.lTensor H ∘ₗ P.comodule.coact) :
    P ≅ Q where
  hom := ⟨e.toLinearMap, h⟩
  inv := ⟨e.symm.toLinearMap, LinearMap.ext fun y => by
    have hy := congrArg (e.symm.toLinearMap.lTensor H) (LinearMap.congr_fun h (e.symm y))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply,
      ← LinearMap.lTensor_comp_apply, LinearEquiv.symm_comp, LinearMap.lTensor_id,
      LinearMap.id_apply] at hy
    exact hy.symm⟩
  hom_inv_id := Subtype.ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := Subtype.ext (LinearMap.ext e.apply_symm_apply)

/-- The tensor product of two comodules, with the diagonal coaction. -/
def tensorObj (P Q : ComodCat.{u} k H) : ComodCat.{u} k H :=
  ⟨ModuleCat.of k (P.carrier ⊗[k] Q.carrier), P.comodule.tensor Q.comodule⟩

/-- The comodule `k` with the coaction `1 ↦ 1 ⊗ 1`. -/
def unitObj : ComodCat.{u} k H :=
  ⟨ModuleCat.of k k, LeftComodule.trivial k ⟨1, IsGroupLikeElem.one⟩⟩

/-- The tensor product of two morphisms. -/
def tensorHom {P P' Q Q' : ComodCat.{u} k H} (f : P ⟶ P') (g : Q ⟶ Q') :
    tensorObj P Q ⟶ tensorObj P' Q' :=
  ⟨TensorProduct.map f.1 g.1, TensorProduct.ext' fun x y => by
    show mulTensor (P'.comodule.coact (f.1 x) ⊗ₜ Q'.comodule.coact (g.1 y)) =
      (TensorProduct.map f.1 g.1).lTensor H
        (mulTensor (P.comodule.coact x ⊗ₜ Q.comodule.coact y))
    rw [mulTensor_natural]
    exact congr_arg₂ (fun u v => mulTensor (u ⊗ₜ[k] v))
      (LinearMap.congr_fun f.2 x) (LinearMap.congr_fun g.2 y)⟩

/-- The associativity isomorphism of modules, as an isomorphism of comodules. -/
def associator (P Q S : ComodCat.{u} k H) :
    tensorObj (tensorObj P Q) S ≅ tensorObj P (tensorObj Q S) :=
  isoOfLinearEquiv (TensorProduct.assoc k P.carrier Q.carrier S.carrier) <|
    TensorProduct.ext_threefold fun x y z => by
      show mulTensor (P.comodule.coact x ⊗ₜ mulTensor (Q.comodule.coact y ⊗ₜ S.comodule.coact z)) =
        (TensorProduct.assoc k P.carrier Q.carrier S.carrier).toLinearMap.lTensor H
          (mulTensor (mulTensor (P.comodule.coact x ⊗ₜ Q.comodule.coact y) ⊗ₜ S.comodule.coact z))
      induction P.comodule.coact x using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
      | tmul a x =>
        induction Q.comodule.coact y using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [add_tmul, tmul_add, map_add, hu, hv]
        | tmul b y =>
          induction S.comodule.coact z using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv => simp only [tmul_add, map_add, hu, hv]
          | tmul c z => simp [mul_assoc]

/-- The left unit isomorphism of modules, as an isomorphism of comodules. -/
def leftUnitor (P : ComodCat.{u} k H) : tensorObj unitObj P ≅ P :=
  isoOfLinearEquiv (TensorProduct.lid k P.carrier) <| TensorProduct.ext' fun (r : k) x => by
    show P.comodule.coact (r • x) = (TensorProduct.lid k P.carrier).toLinearMap.lTensor H
      (mulTensor (((1 : H) ⊗ₜ[k] r) ⊗ₜ P.comodule.coact x))
    rw [map_smul]
    induction P.comodule.coact x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [smul_add, tmul_add, map_add, hu, hv]
    | tmul a y => simp [TensorProduct.tmul_smul]

/-- The right unit isomorphism of modules, as an isomorphism of comodules. -/
def rightUnitor (P : ComodCat.{u} k H) : tensorObj P unitObj ≅ P :=
  isoOfLinearEquiv (TensorProduct.rid k P.carrier) <| TensorProduct.ext' fun x (r : k) => by
    show P.comodule.coact (r • x) = (TensorProduct.rid k P.carrier).toLinearMap.lTensor H
      (mulTensor (P.comodule.coact x ⊗ₜ ((1 : H) ⊗ₜ[k] r)))
    rw [map_smul]
    induction P.comodule.coact x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [smul_add, add_tmul, map_add, hu, hv]
    | tmul a y => simp [TensorProduct.tmul_smul]

/-- The monoidal category of left comodules over a bialgebra `H`: the tensor product over `k`
with the coaction `x ⊗ y ↦ ∑ x₋₁ y₋₁ ⊗ x₀ ⊗ y₀`, the unit `k` with `1 ↦ 1 ⊗ 1` and the
constraints of modules.

See more: egno-tensor-categories p.218
Convention: left comodules, of any dimension, over a bialgebra over a commutative ring. -/
instance monoidalCategory : MonoidalCategory (ComodCat.{u} k H) :=
  letI S : MonoidalCategoryStruct (ComodCat.{u} k H) :=
    { tensorObj := tensorObj
      whiskerLeft P _ _ g := tensorHom (𝟙 P) g
      whiskerRight f Q := tensorHom f (𝟙 Q)
      tensorHom := tensorHom
      tensorUnit := unitObj
      associator := associator
      leftUnitor := leftUnitor
      rightUnitor := rightUnitor }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => Subtype.ext (TensorProduct.ext' fun _ _ => rfl))
    (tensorHom_comp_tensorHom := fun _ _ _ _ =>
      Subtype.ext (TensorProduct.ext' fun _ _ => rfl))
    (associator_naturality := fun _ _ _ =>
      Subtype.ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
    (leftUnitor_naturality := fun {P Q} f =>
      Subtype.ext (TensorProduct.ext' fun (r : k) x => (f.1.map_smul r x).symm))
    (rightUnitor_naturality := fun {P Q} f =>
      Subtype.ext (TensorProduct.ext' fun x (r : k) => (f.1.map_smul r x).symm))
    (pentagon := fun _ _ _ _ => Subtype.ext (TensorProduct.ext_fourfold fun _ _ _ _ => rfl))
    (triangle := fun _ _ => Subtype.ext (TensorProduct.ext_threefold fun x (r : k) y =>
      (TensorProduct.smul_tmul r x y).symm))

end ComodCat
