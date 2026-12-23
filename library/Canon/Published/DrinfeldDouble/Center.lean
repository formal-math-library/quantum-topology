import Canon.CategoryTheory.Monad.CentralHopfMonad
import Canon.CategoryTheory.Monoidal.Center.Right
import Canon.Published.DrinfeldDouble.DualAction
import Canon.Published.DrinfeldDouble.HalfBraiding
import Canon.Published.Hopf.DoubleLift

/-!
# The Drinfeld double and the centre of the category of representations

Let `H` be a finite-dimensional Hopf algebra over a field `k`, with Drinfeld double `D(H)`. The
finite-dimensional representations of `D(H)` form the centre of the category of those of `H`: a
representation of `D(H)` is its restriction to `H` with a half-braiding, and the half-braiding gives
the action of the dual `H*` back.

## Main definitions

* `Published.DrinfeldDouble.toCenter`: the functor from the representations of `D(H)` to the centre.
* `Published.DrinfeldDouble.ofCenter`: the functor from the centre to the representations of `D(H)`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorProduct Coalgebra
open Hopf (FDRep IsRepHom doubleLift tensorRep_eq_sum)
open Hopf.DrinfeldDouble (inl inr)

noncomputable section

namespace Published.DrinfeldDouble

section ToCenter

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The half-braiding is natural in the representation of the double. -/
theorem halfMap_hom {V W : FDRep k (Hopf.DrinfeldDouble k H)} {X : FDRep k H} (f : V ⟶ W) (x : X.V)
    (v : V.V) : halfMap W X (x ⊗ₜ f.1 v) = f.1.rTensor X.V (halfMap V X (x ⊗ₜ v)) := by
  have hf : ∀ a, dualPart W a (f.1 v) = f.1 (dualPart V a v) := fun a =>
    (IsRepHom.apply f.2 _ v).symm
  simp only [halfMap_tmul _ _ (Module.finBasis k H), hf, map_sum, LinearMap.rTensor_tmul]

/-- The functor from the finite-dimensional representations of the Drinfeld double `D(H)` to the
centre of the category of those of `H`. It takes `V` to its restriction to `H` with the
half-braiding `γ_X (x ⊗ v) = ∑ eⁱ v ⊗ eᵢ x`, and a morphism to the same linear map.

See more: egno-tensor-categories p.182 -/
def toCenter : FDRep k (Hopf.DrinfeldDouble k H) ⥤ RightCenter (FDRep k H) :=
  liftToRightCenter (restriction k H) halfBraiding fun f X => Quiver.Hom.unmop_inj <|
    FDRep.hom_ext <| TensorProduct.ext' fun x v => halfMap_hom (X := X.unmop) f x v

end ToCenter

section OfCenter

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- A linear map that commutes with the actions of `H` and of `H*` commutes with that of the
double. -/
theorem isRepHom_lift {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : H →ₐ[k] Module.End k V} {φ : Hopf.Dual k H →ₐ[k] Module.End k V} (h : IsCrossed ρ φ)
    {ρ' : H →ₐ[k] Module.End k W} {φ' : Hopf.Dual k H →ₐ[k] Module.End k W} (h' : IsCrossed ρ' φ')
    {g : V →ₗ[k] W} (hρ : IsRepHom ρ ρ' g) (hφ : IsRepHom φ φ' g) :
    IsRepHom (lift ρ φ h) (lift ρ' φ' h') g := by
  have key : LinearMap.compRight k g ∘ₗ (lift ρ φ h).toLinearMap =
      LinearMap.lcomp k W g ∘ₗ (lift ρ' φ' h').toLinearMap :=
    TensorProduct.ext' fun f x => by
      change g ∘ₗ φ f ∘ₗ ρ x = (φ' f ∘ₗ ρ' x) ∘ₗ g
      rw [← LinearMap.comp_assoc, hφ, LinearMap.comp_assoc, hρ, LinearMap.comp_assoc]
  exact fun t => LinearMap.congr_fun key t

/-- The actions of `H` and of `H*` on an object of the centre satisfy the commutation relation of
the double. -/
theorem isCrossed_dualAction {V : FDRep k H} (γ : HalfBraiding (mop V)) :
    IsCrossed V.ρ (dualAction γ) := by
  intro a f
  refine LinearMap.ext fun v => ?_
  rw [← (ℛ k a).eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.sum_apply,
    Module.End.mul_apply]
  have h := congrArg
    (fun t => TensorProduct.rid k V.V ((Hopf.Dual.linearEquiv k H f).lTensor V.V t))
    (braidMap_tensorRep γ (regularRep k H) a (1 : H) v)
  rw [tensorRep_eq_sum, tensorRep_eq_sum] at h
  simp only [LinearMap.sum_apply, map_sum, TensorProduct.map_tmul] at h
  have hl : ∀ (c : H) (w : V.V), TensorProduct.rid k V.V ((Hopf.Dual.linearEquiv k H f).lTensor V.V
      (braidMap γ (regularRep k H) (Algebra.lmul k H c 1 ⊗ₜ w))) =
      dualAction γ (rightTranslates f c) w := fun c w => by
    let g : regularRep k H ⟶ regularRep k H := ⟨LinearMap.mulRight k c, fun b =>
      LinearMap.ext fun (h : H) => mul_assoc b h c⟩
    have hg : g.1 (1 : H) = Algebra.lmul k H c 1 := (one_mul c).trans (mul_one c).symm
    change _ = dualMap γ (Hopf.Dual.linearEquiv k H f ∘ₗ LinearMap.mulRight k c) w
    rw [← hg, braidMap_naturality, dualMap_apply, LinearMap.lTensor_comp]
    rfl
  have hr : ∀ (c d : H) (t : V.V ⊗[k] H), TensorProduct.rid k V.V
      ((Hopf.Dual.linearEquiv k H f).lTensor V.V
        (TensorProduct.map (V.ρ c) (Algebra.lmul k H d) t)) =
      V.ρ c (TensorProduct.rid k V.V
        ((Hopf.Dual.linearEquiv k H (leftTranslates f d)).lTensor V.V t)) := fun c d t => by
    induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul w b =>
      simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
      rfl
  refine Eq.trans ?_ (h.symm.trans ?_)
  · exact Finset.sum_congr rfl fun j _ => (hr _ _ _).symm
  · exact Finset.sum_congr rfl fun j _ => hl _ _

/-- The functor from the centre of the category of finite-dimensional representations of `H` to the
category of those of the Drinfeld double `D(H)`. It takes `(V, γ)` to the space `V` with the given
action of `H` and the action `dualAction` of `H*`, and a morphism to the same linear map.

See more: egno-tensor-categories p.182 -/
def ofCenter : RightCenter (FDRep k H) ⥤ FDRep k (Hopf.DrinfeldDouble k H) where
  obj Z :=
    { V := Z.unmop.1.unmop.V
      ρ := lift Z.unmop.1.unmop.ρ (dualAction Z.unmop.2) (isCrossed_dualAction Z.unmop.2) }
  map {Z W} g := ⟨g.unmop.f.unmop.1, isRepHom_lift (isCrossed_dualAction Z.unmop.2)
    (isCrossed_dualAction W.unmop.2) g.unmop.f.unmop.2
    fun f => LinearMap.ext fun v => apply_dualAction g.unmop.f.unmop (fun v =>
      LinearMap.congr_fun (congrArg (fun h => h.unmop.1) (g.unmop.comm (mop (regularRep k H))))
        ((1 : H) ⊗ₜ v)) f v⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end OfCenter

end Published.DrinfeldDouble
