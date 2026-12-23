import Mathlib.CategoryTheory.Monoidal.Center
import Canon.Hopf.DrinfeldDoubleInclusion

/-!
# The action of the dual Hopf algebra given by a half-braiding

Let `H` be a finite-dimensional Hopf algebra over a field `k` and `γ_X : X ⊗ V ≅ V ⊗ X` a
half-braiding on a finite-dimensional representation `V` of `H`. The dual `H*`, with the convolution
product, acts on `V` by `f v = (id ⊗ f) γ_H (1 ⊗ v)`, where `H` is the regular representation. With
this action `V` is a representation of the Drinfeld double `D(H)`.

## Main definitions

* `Published.DrinfeldDouble.dualAction γ`: the action of `H*` given by a half-braiding `γ`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorProduct Coalgebra
open Hopf (FDRep IsRepHom tensorRep extTensorRep)

noncomputable section

namespace Published.DrinfeldDouble

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

section HalfBraiding

variable {V : FDRep k H} (γ : HalfBraiding (mop V))

/-- The isomorphism `γ_X : X ⊗ V ≅ V ⊗ X` of a half-braiding on `V`, as a linear map. -/
def braidMap (X : FDRep k H) : X.V ⊗[k] V.V →ₗ[k] V.V ⊗[k] X.V :=
  FDRep.underlyingMap (γ.β (mop X)).hom.unmop

/-- A half-braiding is natural. -/
theorem braidMap_naturality {X Y : FDRep k H} (f : X ⟶ Y) (x : X.V) (v : V.V) :
    braidMap γ Y (f.1 x ⊗ₜ v) = f.1.lTensor V.V (braidMap γ X (x ⊗ₜ v)) :=
  LinearMap.congr_fun (congrArg (fun g => g.unmop.1) (γ.naturality f.mop)) (x ⊗ₜ v)

/-- A half-braiding is compatible with tensor products. -/
theorem braidMap_tensor (X Y : FDRep k H) (x : X.V) (y : Y.V) (v : V.V) :
    braidMap γ (X ⊗ Y) ((x ⊗ₜ y) ⊗ₜ v) =
      TensorProduct.assoc k V.V X.V Y.V ((braidMap γ X).rTensor Y.V
        ((TensorProduct.assoc k X.V V.V Y.V).symm (x ⊗ₜ braidMap γ Y (y ⊗ₜ v)))) :=
  LinearMap.congr_fun (congrArg (fun g => g.unmop.1) (γ.monoidal (mop Y) (mop X)))
    ((x ⊗ₜ y) ⊗ₜ v)

/-- A half-braiding commutes with the action of `H`. -/
theorem braidMap_tensorRep (X : FDRep k H) (a : H) (x : X.V) (v : V.V) :
    braidMap γ X (tensorRep X.ρ V.ρ a (x ⊗ₜ v)) =
      tensorRep V.ρ X.ρ a (braidMap γ X (x ⊗ₜ v)) :=
  IsRepHom.apply (γ.β (mop X)).hom.unmop.2 a (x ⊗ₜ v)

/-- The maps of a half-braiding are injective. -/
theorem braidMap_injective (X : FDRep k H) : Function.Injective (braidMap γ X) :=
  Function.LeftInverse.injective (g := (γ.β (mop X)).inv.unmop.1)
    fun t => LinearMap.congr_fun (congrArg (fun g => g.unmop.1) (γ.β (mop X)).hom_inv_id) t

variable [FiniteDimensional k H]

variable (k H) in
/-- The left regular representation of `H`. -/
abbrev regularRep : FDRep k H where
  V := H
  ρ := Algebra.lmul k H

/-- The coproduct of `H`, as a morphism from the regular representation to its tensor square. -/
def comulHom : regularRep k H ⟶ regularRep k H ⊗ regularRep k H :=
  ⟨comul, fun a => LinearMap.ext fun (h : H) => by
    have hm : extTensorRep (Algebra.lmul k H) (Algebra.lmul k H) = Algebra.lmul k (H ⊗[k] H) :=
      Algebra.TensorProduct.ext' fun b c => TensorProduct.ext' fun x y => by simp
    change comul (R := k) (a * h) = extTensorRep _ _ (comul a) (comul h)
    rw [hm, Bialgebra.comul_mul]
    rfl⟩

/-- The counit of `H`, as a morphism from the regular representation to the trivial one. -/
def counitHom : regularRep k H ⟶ 𝟙_ (FDRep k H) :=
  ⟨counit, fun a => LinearMap.ext fun (h : H) => Bialgebra.counit_mul a h⟩

/-- The linear map `f ↦ (v ↦ (id ⊗ f) γ_H (1 ⊗ v))`, for a half-braiding `γ` on `V`; here `H` is the
regular representation. -/
def dualMap : Module.Dual k H →ₗ[k] Module.End k V.V where
  toFun f := (TensorProduct.rid k V.V).toLinearMap ∘ₗ f.lTensor V.V ∘ₗ
    braidMap γ (regularRep k H) ∘ₗ TensorProduct.mk k H V.V 1
  map_add' f g := by rw [LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c f := by rw [LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul]; rfl

/-- The value of `dualMap`. -/
theorem dualMap_apply (f : Module.Dual k H) (v : V.V) :
    dualMap γ f v =
      TensorProduct.rid k V.V (f.lTensor V.V (braidMap γ (regularRep k H) ((1 : H) ⊗ₜ v))) :=
  rfl

/-- A half-braiding is `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x`, where the forms act by `dualMap`. -/
theorem braidMap_tmul {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) (X : FDRep k H) (x : X.V)
    (v : V.V) : braidMap γ X (x ⊗ₜ v) = ∑ i, dualMap γ (b.coord i) v ⊗ₜ[k] X.ρ (b i) x := by
  let f : regularRep k H ⟶ X := ⟨X.ρ.toLinearMap.flip x, fun a => LinearMap.ext fun (h : H) => by
    change X.ρ (a * h) x = X.ρ a (X.ρ h x)
    rw [map_mul, Module.End.mul_apply]⟩
  have h := braidMap_naturality γ f (1 : H) v
  have hf : ∀ a : H, f.1 a = X.ρ a x := fun a => rfl
  rw [hf, map_one, Module.End.one_apply] at h
  rw [h]
  simp only [dualMap_apply, ← hf]
  generalize braidMap γ (regularRep k H) ((1 : H) ⊗ₜ v) = t
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hs, ht]
  | tmul w a =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum]
    congr 1
    conv_lhs => rw [← b.sum_repr a, map_sum]
    simp only [map_smul]
    rfl

/-- `dualMap` takes the product of two linear forms to the composite. -/
theorem dualMap_mul (f g : Hopf.Dual k H) (v : V.V) :
    dualMap γ (Hopf.Dual.linearEquiv k H (f * g)) v =
      dualMap γ (Hopf.Dual.linearEquiv k H f) (dualMap γ (Hopf.Dual.linearEquiv k H g) v) := by
  let D : Module.Dual k (H ⊗[k] H) := Hopf.Dual.dualDistrib k H (f ⊗ₜ g)
  have hD : Hopf.Dual.linearEquiv k H (f * g) = D ∘ₗ comul :=
    LinearMap.ext fun x => Hopf.Dual.mul_apply_eq_dualDistrib f g x
  have h1 : ∀ t : V.V ⊗[k] H, TensorProduct.rid k V.V (D.lTensor V.V (TensorProduct.assoc k V.V H H
      ((braidMap γ (regularRep k H)).rTensor H ((TensorProduct.assoc k H V.V H).symm
        ((1 : H) ⊗ₜ t))))) = dualMap γ (Hopf.Dual.linearEquiv k H f)
          (TensorProduct.rid k V.V ((Hopf.Dual.linearEquiv k H g).lTensor V.V t)) := by
    intro t
    induction t with
    | zero => simp
    | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
    | tmul w a =>
      rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, map_smul, dualMap_apply]
      generalize braidMap γ (regularRep k H) ((1 : H) ⊗ₜ w) = s
      induction s with
      | zero => simp
      | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, smul_add, hs, ht]
      | tmul u b =>
        rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
          TensorProduct.rid_tmul, TensorProduct.rid_tmul, smul_smul, mul_comm]
        exact congrArg (· • u) (Hopf.Dual.dualDistrib_tmul ..)
  have h2 := braidMap_naturality γ (comulHom (k := k) (H := H)) (1 : H) v
  have h3 : (comulHom (k := k) (H := H)).1 (1 : H) = (1 : H) ⊗ₜ[k] (1 : H) :=
    Bialgebra.comul_one
  rw [h3] at h2
  have h4 := (braidMap_tensor γ (regularRep k H) (regularRep k H) (1 : H) (1 : H) v).symm.trans h2
  have h5 := congrArg (fun t => TensorProduct.rid k V.V (D.lTensor V.V t)) h4
  rw [dualMap_apply, hD, LinearMap.lTensor_comp]
  exact h5.symm.trans (h1 _)

/-- `dualMap` takes the counit to the identity. -/
theorem dualMap_one (v : V.V) : dualMap γ (Hopf.Dual.linearEquiv k H 1) v = v := by
  have hinj : Function.Injective (dualMap γ (Hopf.Dual.linearEquiv k H 1)) := fun v w h => by
    have h1 : ∀ v, TensorProduct.rid k V.V (braidMap γ (𝟙_ (FDRep k H)) ((1 : k) ⊗ₜ v)) =
        dualMap γ (Hopf.Dual.linearEquiv k H 1) v := fun v => by
      have := braidMap_naturality γ (counitHom (k := k) (H := H)) (1 : H) v
      have h2 : (counitHom (k := k) (H := H)).1 (1 : H) = (1 : k) := Bialgebra.counit_one
      rw [h2] at this
      exact congrArg _ this
    rw [← h1, ← h1] at h
    have h2 := braidMap_injective γ _ ((TensorProduct.rid k V.V).injective h)
    exact (TensorProduct.lid k V.V).symm.injective h2
  refine hinj ?_
  rw [← dualMap_mul, mul_one]

/-- The action of `H*` on the underlying space of an object `(V, γ)` of the centre of the category
of representations of `H`, where `γ_X : X ⊗ V ≅ V ⊗ X`: the form `f` acts by
`f v = (id ⊗ f) γ_H (1 ⊗ v)` for the regular representation `H`. It is an action of the algebra `H*`
with the convolution product.

See more: egno-tensor-categories p.181 -/
def dualAction : Hopf.Dual k H →ₐ[k] Module.End k V.V :=
  AlgHom.ofLinearMap (dualMap γ ∘ₗ (Hopf.Dual.linearEquiv k H).toLinearMap)
    (LinearMap.ext (dualMap_one γ)) fun f g => LinearMap.ext (dualMap_mul γ f g)

end HalfBraiding

variable [FiniteDimensional k H]

/-- A linear map that commutes with two half-braidings commutes with the actions of `H*`. -/
theorem apply_dualAction {V W : FDRep k H} {γ : HalfBraiding (mop V)} {δ : HalfBraiding (mop W)}
    (g : V ⟶ W) (hg : ∀ v, braidMap δ (regularRep k H) ((1 : H) ⊗ₜ g.1 v) =
      g.1.rTensor H (braidMap γ (regularRep k H) ((1 : H) ⊗ₜ v)))
    (f : Hopf.Dual k H) (v : V.V) : g.1 (dualAction γ f v) = dualAction δ f (g.1 v) := by
  change g.1 (dualMap γ (Hopf.Dual.linearEquiv k H f) v) =
    dualMap δ (Hopf.Dual.linearEquiv k H f) (g.1 v)
  rw [dualMap_apply, dualMap_apply, hg]
  generalize braidMap γ (regularRep k H) ((1 : H) ⊗ₜ v) = t
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul w a => simp

end Published.DrinfeldDouble
