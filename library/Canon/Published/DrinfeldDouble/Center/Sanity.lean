import Canon.Published.DrinfeldDouble.Center

/-!
# Tests for the Drinfeld double and the centre

The functor from the representations of the double to the centre and the functor back are inverse to
each other: neither round trip changes the action or the half-braiding. So the first one is an
equivalence of categories. It takes the braiding of the double by the canonical R-matrix to the
half-braiding of the centre.
-/

namespace Published.DrinfeldDouble

namespace CenterSanity

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorProduct Coalgebra
open Hopf (FDRep)
open Hopf.DrinfeldDouble (inl inr dualInclusion)

section RoundTrip

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The action of `H*` recovered from the half-braiding is the action of `H*` in the double. -/
theorem dualAction_toCenter (V : FDRep k (Hopf.DrinfeldDouble k H)) (f : Hopf.Dual k H) :
    dualAction (toCenter.obj V).unmop.2 f = V.ρ (inl k H f) := by
  refine LinearMap.ext fun v => ?_
  let b := Module.finBasis k H
  change TensorProduct.rid k V.V ((Hopf.Dual.linearEquiv k H f).lTensor V.V
    (halfMap V (regularRep k H) ((1 : H) ⊗ₜ v))) = _
  rw [halfMap_tmul V (regularRep k H) b]
  have h := b.sum_dual_apply_smul_coord (Hopf.Dual.linearEquiv k H f)
  have h1 : V.ρ (inl k H f) = dualPart V (Hopf.Dual.linearEquiv k H f) := rfl
  conv_rhs => rw [h1, ← h]
  simp [LinearMap.sum_apply]

/-- A representation of the double is determined by its half-braiding: the functor to the centre
followed by the functor back does not change the action. -/
theorem ofCenter_toCenter (V : FDRep k (Hopf.DrinfeldDouble k H)) :
    (ofCenter.obj (toCenter.obj V)).ρ = V.ρ :=
  AlgHom.toLinearMap_injective <| TensorProduct.ext' fun f x => by
    change dualAction (toCenter.obj V).unmop.2 f * V.ρ (inr k H x) =
      V.ρ (f ⊗ₜ[k] x : Hopf.Dual k H ⊗[k] H)
    rw [dualAction_toCenter, ← map_mul, Hopf.DrinfeldDouble.inl_mul_inr]

/-- The half-braiding of the object of the centre given by `V` is, on the restriction of a
representation `U` of the double, the braiding of `U` and `V` by the canonical R-matrix. -/
theorem toCenter_restriction (U V : FDRep k (Hopf.DrinfeldDouble k H)) :
    FDRep.underlyingMap ((toCenter.obj V).unmop.2.β (mop ((restriction k H).obj U))).hom.unmop =
      FDRep.underlyingMap ((Hopf.DrinfeldDouble.fdRepBraidedCategory k H).braiding U V).hom := by
  refine TensorProduct.ext' fun u v => ?_
  refine (halfMap_tmul V ((restriction k H).obj U) (Module.finBasis k H) u v).trans ?_
  change _ = TensorProduct.comm k U.V V.V
    (FDRep.tensorAction U V (Hopf.DrinfeldDouble.rMatrix k H) (u ⊗ₜ v))
  rw [Hopf.DrinfeldDouble.rMatrix_eq_sum k H (Module.finBasis k H)]
  simp only [map_sum, LinearMap.sum_apply]
  rfl

/-- In the representation of the double given by an object of the centre the forms act by
`dualAction`. -/
theorem ofCenter_dualInclusion (Z : RightCenter (FDRep k H)) (f : Module.Dual k H) :
    (ofCenter.obj Z).ρ (dualInclusion k H f) =
      dualAction Z.unmop.2 ((Hopf.Dual.linearEquiv k H).symm f) :=
  (congrArg (dualAction Z.unmop.2 _ * ·) (map_one Z.unmop.1.unmop.ρ)).trans (mul_one _)

/-- In the representation of the double given by an object of the centre, `H` acts as before. -/
theorem ofCenter_inr (Z : RightCenter (FDRep k H)) (a : H) :
    (ofCenter.obj Z).ρ (inr k H a) = Z.unmop.1.unmop.ρ a :=
  (congrArg (· * Z.unmop.1.unmop.ρ a) (map_one (dualAction Z.unmop.2))).trans (one_mul _)

/-- The half-braiding of the representation of the double given by an object of the centre is that
of the object. -/
theorem toCenter_ofCenter (Z : RightCenter (FDRep k H)) (X : FDRep k H) :
    halfMap (ofCenter.obj Z) X = braidMap Z.unmop.2 X := by
  let b := Module.finBasis k H
  have h : ∀ f, dualPart (ofCenter.obj Z) f = dualMap Z.unmop.2 f := ofCenter_dualInclusion Z
  exact TensorProduct.ext' fun x v => (halfMap_tmul (ofCenter.obj Z) X b x v).trans
    ((Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ[k] X.ρ (b i) x)
      (LinearMap.congr_fun (h (b.coord i)) v)).trans (braidMap_tmul Z.unmop.2 b X x v).symm)

/-- **The centre of the representations of `H`.** The functor from the finite-dimensional
representations of the double to the centre is an equivalence of categories. -/
theorem isEquivalence_toCenter : (toCenter (k := k) (H := H)).IsEquivalence := by
  let η : 𝟭 (FDRep k (Hopf.DrinfeldDouble k H)) ≅ toCenter ⋙ ofCenter :=
    NatIso.ofComponents (fun V => FDRep.isoOfLinearEquiv (M := V)
      (N := ofCenter.obj (toCenter.obj V)) (LinearEquiv.refl k V.V) fun t =>
        congrArg (fun ρ => ρ t) (ofCenter_toCenter V).symm) fun f => rfl
  let e (Z : RightCenter (FDRep k H)) :
      (restriction k H).obj (ofCenter.obj Z) ≅ Z.unmop.1.unmop :=
    FDRep.isoOfLinearEquiv (LinearEquiv.refl k Z.unmop.1.unmop.V) fun a => ofCenter_inr Z a
  let g (Z : RightCenter (FDRep k H)) : (toCenter.obj (ofCenter.obj Z)).unmop ⟶ Z.unmop :=
    { f := (e Z).hom.mop
      comm := fun X => Quiver.Hom.unmop_inj <| FDRep.hom_ext <| TensorProduct.ext' fun x v =>
        (LinearMap.congr_fun (toCenter_ofCenter Z X.unmop) (x ⊗ₜ v)).symm.trans
          (LinearMap.rTensor_id_apply X.unmop.V Z.unmop.1.unmop.V _).symm }
  have hg (Z : RightCenter (FDRep k H)) : IsIso (g Z).f :=
    ((mopFunctor _).mapIso (e Z)).isIso_hom
  let ε : ofCenter ⋙ toCenter ≅ 𝟭 (RightCenter (FDRep k H)) :=
    NatIso.ofComponents (fun Z => (Center.isoMk (g Z)).mop) fun f =>
      Quiver.Hom.unmop_inj <| Center.ext _ _ <| Quiver.Hom.unmop_inj <| FDRep.hom_ext rfl
  exact (CategoryTheory.Equivalence.mk toCenter ofCenter η ε).isEquivalence_functor

end RoundTrip

/-- **Example.** On the regular representation of the double, sent to the centre and back, a linear
form takes `1` to itself. -/
theorem ofCenter_toCenter_regular {k H : Type} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] (f : Hopf.Dual k H) :
    (ofCenter.obj (toCenter.obj
      (⟨Hopf.DrinfeldDouble k H, Algebra.lmul k _⟩ : FDRep k (Hopf.DrinfeldDouble k H)))).ρ
        (inl k H f) (1 : Hopf.DrinfeldDouble k H) = inl k H f := by
  rw [ofCenter_toCenter]
  exact mul_one (inl k H f)

end CenterSanity

end Published.DrinfeldDouble
