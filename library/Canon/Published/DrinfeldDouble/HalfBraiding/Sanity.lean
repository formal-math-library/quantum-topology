import Canon.Published.DrinfeldDouble.HalfBraiding

/-!
# Tests for the half-braiding of a representation of the Drinfeld double

The half-braiding in any basis, its inverse, and its value on a vector of degree `g`. With a second
representation of the double it is the braiding by the canonical R-matrix. For the group algebra of
`G` it moves a vector of degree `g` past `x` and replaces `x` by `g x`.
-/

namespace Published.DrinfeldDouble

namespace HalfBraidingSanity

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorProduct Coalgebra
open Hopf (FDRep)
open Hopf.DrinfeldDouble (inl dualInclusion)

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- In every basis of `H` the half-braiding is `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x`. -/
theorem halfBraidingIso_hom_tmul {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    (V : FDRep k (Hopf.DrinfeldDouble k H)) (X : FDRep k H) (x : X.V) (v : V.V) :
    FDRep.underlyingMap (halfBraidingIso V X).hom (x ⊗ₜ[k] v) =
      ∑ i, V.ρ (dualInclusion k H (b.coord i)) v ⊗ₜ[k] X.ρ (b i) x :=
  halfMap_tmul V X b x v

/-- The inverse of the half-braiding is `v ⊗ x ↦ ∑ S(eᵢ) x ⊗ eⁱ v`. -/
theorem halfBraidingIso_inv_tmul {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    (V : FDRep k (Hopf.DrinfeldDouble k H)) (X : FDRep k H) (x : X.V) (v : V.V) :
    FDRep.underlyingMap (halfBraidingIso V X).inv (v ⊗ₜ[k] x) =
      ∑ i, X.ρ (HopfAlgebra.antipode k (b i)) x ⊗ₜ[k] V.ρ (dualInclusion k H (b.coord i)) v := by
  have h := sum_tmul_apply V (Module.finBasis k H) b LinearMap.id
    (X.ρ.toLinearMap.flip x ∘ₗ HopfAlgebra.antipode k) v
  have h' := congrArg (TensorProduct.comm k V.V X.V) h
  simp only [map_sum, TensorProduct.comm_tmul] at h'
  refine Eq.trans ?_ h'
  change halfMapInv V X (v ⊗ₜ[k] x) = _
  simp [halfMapInv]

/-- On a vector `v` of degree `g`, on which every form `f` acts as the scalar `f g`, the
half-braiding is `x ⊗ v ↦ v ⊗ g x`. -/
theorem halfBraidingIso_of_degree (V : FDRep k (Hopf.DrinfeldDouble k H)) (X : FDRep k H) (g : H)
    (v : V.V) (hv : ∀ f, V.ρ (dualInclusion k H f) v = f g • v) (x : X.V) :
    FDRep.underlyingMap (halfBraidingIso V X).hom (x ⊗ₜ[k] v) = v ⊗ₜ[k] X.ρ g x := by
  rw [halfBraidingIso_hom_tmul (Module.finBasis k H)]
  simp only [hv, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
  congr 1
  conv_rhs => rw [← (Module.finBasis k H).sum_repr g, map_sum]
  simp [LinearMap.sum_apply]

/-- With the restriction of a representation `U` of the double, the half-braiding of `V` is the
braiding of `U` and `V` by the canonical R-matrix. -/
theorem halfBraiding_restriction (U V : FDRep k (Hopf.DrinfeldDouble k H)) :
    FDRep.underlyingMap ((halfBraiding V).β (mop ((restriction k H).obj U))).hom.unmop =
      FDRep.underlyingMap ((Hopf.DrinfeldDouble.fdRepBraidedCategory k H).braiding U V).hom := by
  refine TensorProduct.ext' fun u v => ?_
  change FDRep.underlyingMap (halfBraidingIso V ((restriction k H).obj U)).hom (u ⊗ₜ v) = _
  rw [halfBraidingIso_hom_tmul (Module.finBasis k H)]
  change _ = TensorProduct.comm k U.V V.V
    (FDRep.tensorAction U V (Hopf.DrinfeldDouble.rMatrix k H) (u ⊗ₜ v))
  rw [Hopf.DrinfeldDouble.rMatrix_eq_sum k H (Module.finBasis k H)]
  simp only [map_sum, LinearMap.sum_apply]
  rfl

/-- **Example, a finite group `G`.** In the regular representation of the double of the group
algebra the coefficient form `δ_g` has degree `g`, and its half-braiding with a representation `X`
of `G` is `x ⊗ δ_g ↦ δ_g ⊗ g x`. -/
theorem halfBraiding_groupAlgebra {k G : Type} [Field k] [Group G] [Finite G]
    (X : FDRep k (MonoidAlgebra k G)) (g : G) (x : X.V) :
    FDRep.underlyingMap ((halfBraiding (k := k) (H := MonoidAlgebra k G)
      ⟨Hopf.DrinfeldDouble k (MonoidAlgebra k G), Algebra.lmul k _⟩).β (mop X)).hom.unmop
        (x ⊗ₜ[k] dualInclusion k _ ((MonoidAlgebra.basis G k).coord g)) =
      dualInclusion k _ ((MonoidAlgebra.basis G k).coord g) ⊗ₜ[k]
        X.ρ (MonoidAlgebra.single g 1) x := by
  refine halfBraidingIso_of_degree
    ⟨Hopf.DrinfeldDouble k (MonoidAlgebra k G), Algebra.lmul k _⟩ X _ _ (fun f => ?_) x
  let e := Hopf.Dual.linearEquiv k (MonoidAlgebra k G)
  have h : e (e.symm f * e.symm ((MonoidAlgebra.basis G k).coord g)) =
      f (MonoidAlgebra.single g 1) • (MonoidAlgebra.basis G k).coord g := by
    classical
    refine (MonoidAlgebra.basis G k).ext fun a => ?_
    refine (Hopf.Dual.mul_apply_eq_dualDistrib _ _ _).trans ?_
    have hc : comul (R := k) (MonoidAlgebra.basis G k a) =
        MonoidAlgebra.basis G k a ⊗ₜ[k] MonoidAlgebra.basis G k a := by simp
    rw [hc, Hopf.Dual.dualDistrib_tmul]
    change f (MonoidAlgebra.basis G k a) * (MonoidAlgebra.basis G k).coord g _ =
      f _ * (MonoidAlgebra.basis G k).coord g _
    rcases eq_or_ne a g with rfl | hag
    · rfl
    · have h0 : (MonoidAlgebra.basis G k).coord g (MonoidAlgebra.basis G k a) = 0 := by
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hag.symm]
      rw [h0, mul_zero, mul_zero]
  change inl k _ (e.symm f) * inl k _ (e.symm ((MonoidAlgebra.basis G k).coord g)) = _
  rw [Hopf.DrinfeldDouble.inl_mul_inl, ← e.symm_apply_apply (_ * _), h, map_smul, map_smul]
  rfl

end HalfBraidingSanity

end Published.DrinfeldDouble
