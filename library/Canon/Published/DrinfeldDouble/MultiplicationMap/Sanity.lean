/-
Tests for the multiplication map of the Drinfeld double.
-/
import Canon.Published.DrinfeldDouble.MultiplicationMap
import Canon.Hopf.DrinfeldDoubleInclusion
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Lemmas.Hopf.GroupDouble

/-!
# Tests for the multiplication map of the Drinfeld double

`H` is a finite-dimensional Hopf algebra over a field `k`.

* The map multiplies the two inclusions `Hopf.DrinfeldDouble.inrBialgHom` and
  `Hopf.DrinfeldDouble.dualInclusion`, the element first, and it restricts to each of them.
* Followed by the antipode of the double it is the flip and the antipode on each factor; so it is
  bijective.
* In the double of the algebra of a finite group it sends `x ⊗ δ_y` to `δ_{x y x⁻¹} ⊗ x`. So it
  differs from the flip `h ⊗ f ↦ f ⊗ h` as soon as two elements of the group do not commute.
-/

namespace Published.DrinfeldDouble

namespace MultiplicationMapSanity

open TensorProduct Hopf.DrinfeldDouble

universe u

section General

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Value. The image of `h ⊗ f` is the product of `1 ⊗ h` and `f ⊗ 1` in the double. -/
theorem multiplicationMap_tmul (h : H) (f : Hopf.Dual k H) :
    multiplicationMap k H (h ⊗ₜ[k] f) = inr k H h * inl k H f :=
  rfl

/-- Property. On `H ⊗ 1` the map is the inclusion `h ↦ 1 ⊗ h` of `H`. -/
theorem multiplicationMap_tmul_one (h : H) :
    multiplicationMap k H (h ⊗ₜ[k] 1) = (1 : Hopf.Dual k H) ⊗ₜ[k] h := by
  rw [multiplicationMap_tmul, inl_one, mul_one]
  rfl

/-- Property. On `1 ⊗ H*` the map is the inclusion `f ↦ f ⊗ 1` of the dual. -/
theorem multiplicationMap_one_tmul (f : Hopf.Dual k H) :
    multiplicationMap k H (1 ⊗ₜ[k] f) = f ⊗ₜ[k] (1 : H) := by
  rw [multiplicationMap_tmul, inr_one, one_mul]
  rfl

/-- Property. The antipode of the double sends the image of `h ⊗ f` to `(f ∘ S⁻¹) ⊗ S h`. -/
theorem antipode_multiplicationMap (h : H) (f : Hopf.Dual k H) :
    HopfAlgebra.antipode k (multiplicationMap k H (h ⊗ₜ[k] f)) =
      Hopf.dualPrecomp k (antipodeInv k H) f ⊗ₜ[k] HopfAlgebra.antipode k h := by
  rw [multiplicationMap_tmul, HopfAlgebra.antipode_mul_antidistrib, antipode_def, antipode_inl,
    antipode_inr, inl_mul_inr]

/-- Property. The multiplication map is an isomorphism of vector spaces. -/
theorem bijective_multiplicationMap : Function.Bijective (multiplicationMap k H) := by
  let S : H ≃ₗ[k] H := LinearEquiv.ofBijective (HopfAlgebra.antipode k) (Hopf.antipode_bijective k H)
  let T : Hopf.Dual k H ≃ₗ[k] Hopf.Dual k H :=
    Hopf.Dual.linearEquiv k H ≪≫ₗ S.symm.dualMap ≪≫ₗ (Hopf.Dual.linearEquiv k H).symm
  have h : HopfAlgebra.antipode k (A := Hopf.DrinfeldDouble k H) ∘ₗ multiplicationMap k H =
      (TensorProduct.comm k H (Hopf.Dual k H) ≪≫ₗ TensorProduct.congr T S).toLinearMap :=
    TensorProduct.ext' fun h f => antipode_multiplicationMap k H h f
  have hS := Hopf.antipode_bijective k (Hopf.DrinfeldDouble k H)
  refine (Function.Bijective.of_comp_iff' hS _).1 ?_
  rw [← LinearMap.coe_comp, h]
  exact LinearEquiv.bijective _

end General

/-- Property. The map multiplies the inclusions of `H` and of its dual, the element first. -/
theorem multiplicationMap_eq_inrBialgHom_mul_dualInclusion (k H : Type u) [Field k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] (h : H) (f : Module.Dual k H) :
    multiplicationMap k H (h ⊗ₜ[k] (Hopf.Dual.linearEquiv k H).symm f) =
      inrBialgHom k H h * dualInclusion k H f :=
  rfl

section Group

variable (k G : Type*) [Field k] [Group G] [Fintype G] [DecidableEq G]

/-- Example. For a finite group `G` and the linear form `δ_y` that reads the coefficient of `y`, the
image of `x ⊗ δ_y` is `δ_{x y x⁻¹} ⊗ x`. -/
theorem multiplicationMap_single_groupForm (x y : G) :
    multiplicationMap k (MonoidAlgebra k G) (MonoidAlgebra.single x 1 ⊗ₜ[k] groupForm k G y) =
      groupForm k G (x * y * x⁻¹) ⊗ₜ[k] MonoidAlgebra.single x 1 := by
  rw [multiplicationMap_tmul, inr_single_mul_inl_groupForm, inl_mul_inr]

/-- Non-example. For a finite group that is not commutative, the map is not the flip. -/
theorem multiplicationMap_ne_comm (x y : G) (h : x * y ≠ y * x) :
    multiplicationMap k (MonoidAlgebra k G) ≠
      (TensorProduct.comm k (MonoidAlgebra k G) (Hopf.Dual k (MonoidAlgebra k G))).toLinearMap := by
  intro he
  have h1 : groupForm k G (x * y * x⁻¹) ⊗ₜ[k] MonoidAlgebra.single x (1 : k) =
      groupForm k G y ⊗ₜ[k] MonoidAlgebra.single x 1 :=
    (multiplicationMap_single_groupForm k G x y).symm.trans (LinearMap.congr_fun he _)
  have h2 := congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map
    (LinearMap.applyₗ (MonoidAlgebra.single y 1) ∘ₗ (Hopf.Dual.linearEquiv k _).toLinearMap)
    ((MonoidAlgebra.basis G k).coord x)) h1
  have h3 : y ≠ x * y * x⁻¹ := fun h' => h (eq_mul_inv_iff_mul_eq.1 h').symm
  have h4 : (MonoidAlgebra.basis G k).coord x (MonoidAlgebra.single x 1) = 1 := by
    rw [← MonoidAlgebra.basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  have h5 (z : G) : Hopf.Dual.linearEquiv k _ (groupForm k G z) (MonoidAlgebra.single y 1) =
    if y = z then 1 else 0 := groupForm_single k G z y
  simp [h3, h4, h5] at h2

end Group

end MultiplicationMapSanity

end Published.DrinfeldDouble
