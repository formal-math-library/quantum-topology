import Canon.Published.DrinfeldDouble.DualAction
import Canon.Published.DrinfeldDouble.HalfBraiding

/-!
# Tests for the action of the dual Hopf algebra given by a half-braiding

The half-braiding of a representation of the Drinfeld double gives the action of `H*` in the double
back. Every half-braiding is `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x` for the action that it gives, so the action
determines it. A form acts as the scalar `f g` on a vector of degree `g`.
-/

namespace Published.DrinfeldDouble

namespace DualActionSanity

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorProduct Coalgebra
open Hopf (FDRep)
open Hopf.DrinfeldDouble (inl dualInclusion)

/-- The action of `H*` recovered from the half-braiding of a representation of the double is the
action of `H*` in the double. -/
theorem dualAction_halfBraiding {k H : Type} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] (V : FDRep k (Hopf.DrinfeldDouble k H)) (f : Hopf.Dual k H) :
    dualAction (halfBraiding V) f = V.ρ (inl k H f) := by
  refine LinearMap.ext fun v => ?_
  let b := Module.finBasis k H
  change TensorProduct.rid k V.V ((Hopf.Dual.linearEquiv k H f).lTensor V.V
    (halfMap V (regularRep k H) ((1 : H) ⊗ₜ v))) = _
  rw [halfMap_tmul V (regularRep k H) b]
  have h := b.sum_dual_apply_smul_coord (Hopf.Dual.linearEquiv k H f)
  have h1 : V.ρ (inl k H f) = dualPart V (Hopf.Dual.linearEquiv k H f) := rfl
  conv_rhs => rw [h1, ← h]
  simp [LinearMap.sum_apply]

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Every half-braiding is `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x` for the action of `H*` that it gives. -/
theorem halfBraiding_tmul {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) {V : FDRep k H}
    (γ : HalfBraiding (mop V)) (X : FDRep k H) (x : X.V) (v : V.V) :
    FDRep.underlyingMap (γ.β (mop X)).hom.unmop (x ⊗ₜ[k] v) =
      ∑ i, dualAction γ ((Hopf.Dual.linearEquiv k H).symm (b.coord i)) v ⊗ₜ[k] X.ρ (b i) x :=
  braidMap_tmul γ b X x v

/-- Two half-braidings with the same action of `H*` are equal. -/
theorem dualAction_injective {V : FDRep k H} {γ δ : HalfBraiding (mop V)}
    (h : dualAction γ = dualAction δ) (X : FDRep k H) : γ.β (mop X) = δ.β (mop X) :=
  Iso.ext <| Quiver.Hom.unmop_inj <| FDRep.hom_ext <| TensorProduct.ext' fun x v => by
    have h1 := halfBraiding_tmul (Module.finBasis k H) γ X x v
    rw [h, ← halfBraiding_tmul] at h1
    exact h1

/-- On a vector `v` of degree `g`, for which `γ_X (x ⊗ v) = v ⊗ g x`, every form `f` acts as the
scalar `f g`. -/
theorem dualAction_of_degree {V : FDRep k H} (γ : HalfBraiding (mop V)) (g : H) (v : V.V)
    (hv : ∀ (X : FDRep k H) (x : X.V),
      FDRep.underlyingMap (γ.β (mop X)).hom.unmop (x ⊗ₜ[k] v) = v ⊗ₜ[k] X.ρ g x)
    (f : Hopf.Dual k H) : dualAction γ f v = Hopf.Dual.linearEquiv k H f g • v := by
  have h : braidMap γ (regularRep k H) ((1 : H) ⊗ₜ v) = v ⊗ₜ[k] (g * 1) :=
    hv (regularRep k H) (1 : H)
  change dualMap γ (Hopf.Dual.linearEquiv k H f) v = _
  rw [dualMap_apply, h, mul_one, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

end DualActionSanity

end Published.DrinfeldDouble
