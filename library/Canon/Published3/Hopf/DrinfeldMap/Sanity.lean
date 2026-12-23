/-
Tests of the Drinfeld map of a quasitriangular Hopf algebra.
-/
import Canon.Published3.Hopf.DrinfeldMap
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.DrinfeldMapTrace
import Canon.Lemmas.Hopf.FactorizableFirstLeg
import Canon.Lemmas.Hopf.GroupDouble
import Canon.RingTheory.HopfAlgebra.BraidedDual.Reflection

/-!
# The Drinfeld map, tested

The value of the Drinfeld map in terms of `R = ∑ αᵢ ⊗ βᵢ`; it sends the counit to `1`, and the
counit of a value is `f 1`; it is bijective exactly when the Hopf algebra is factorizable; for a
triangular structure it is `f ↦ f(1) 1`; linear forms with `f(S²(a) b) = f(b a)`, such as quantum
traces, go to the centre.  For the quantum double of a finite group the map permutes the standard
basis, in a way that tells the first leg of `R₂₁ R` from the second.
-/

namespace Published3

namespace DrinfeldMapSanity

open TensorProduct Hopf HopfAlgebra Coalgebra WithConv

section General

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- For `R = ∑ᵢ αᵢ ⊗ βᵢ` the Drinfeld map sends `f` to `∑ᵢⱼ f(βᵢ αⱼ) αᵢ βⱼ`. -/
theorem drinfeldMap_sum {ι : Type*} (s : Finset ι) (α β : ι → A) (f : Module.Dual k A) :
    drinfeldMap k (∑ i ∈ s, α i ⊗ₜ[k] β i) f =
      ∑ i ∈ s, ∑ j ∈ s, f (β i * α j) • (α i * β j) := by
  simp [drinfeldMap, Finset.sum_mul_sum, map_sum]

/-- The Drinfeld map contracts the second leg of `R R₂₁`, the flip of `R₂₁ R`. -/
theorem drinfeldMap_eq_contractSnd (f : Module.Dual k A) :
    drinfeldMap k R f = contractSnd k (R * TensorProduct.comm k A A R) f := by
  refine (contractSnd_comm (TensorProduct.comm k A A R * R) f).symm.trans ?_
  rw [comm_mul, TensorProduct.comm_comm]

/-- The Drinfeld map sends the counit to `1`. -/
theorem drinfeldMap_counit (hR : IsUniversalRMatrix k R) :
    drinfeldMap k R (counit (R := k) (A := A)) = 1 := by
  refine (counitLeft_apply (TensorProduct.comm k A A R * R)).symm.trans ?_
  rw [map_mul, counitLeft_comm, hR.counitRight_eq_one, hR.counitLeft_eq_one, mul_one]

/-- The counit of the image of a linear form under the Drinfeld map is its value at `1`. -/
theorem counit_drinfeldMap (hR : IsUniversalRMatrix k R) (f : Module.Dual k A) :
    counit (R := k) (drinfeldMap k R f) = f 1 := by
  have h : ∀ X : A ⊗[k] A, counit (R := k) (contractSnd k X f) = f (counitLeft k A X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp [hX, hY]
    | tmul a b => simp [mul_comm]
  rw [drinfeldMap_eq_contractSnd, h, map_mul, counitLeft_comm, hR.counitRight_eq_one,
    hR.counitLeft_eq_one, mul_one]

/-- For a triangular structure the Drinfeld map is `f ↦ f(1) 1`. -/
theorem drinfeldMap_of_isTriangular (hR : IsTriangular k R) (f : Module.Dual k A) :
    drinfeldMap k R f = f 1 • (1 : A) := by
  simp [drinfeldMap, hR.flip_mul, Algebra.TensorProduct.one_def]

/-- A quasitriangular Hopf algebra that is finite and free over `k` is factorizable exactly when
its Drinfeld map is bijective. -/
theorem isFactorizable_iff [Module.Free k A] [Module.Finite k A] (hR : IsUniversalRMatrix k R) :
    IsFactorizable k R ↔ Function.Bijective (drinfeldMap k R) := by
  classical
  refine ⟨fun h => h.bijective_lid_rTensor, fun h => ?_⟩
  have h' : Function.Bijective
      (contractSnd k (TensorProduct.comm k A A (TensorProduct.comm k A A R * R))) := by
    convert h using 1
    exact funext fun f => contractSnd_comm _ f
  obtain ⟨b, hb⟩ := exists_basis_of_bijective_contractSnd (Module.Free.chooseBasis k A) h'
  refine (isFactorizable_iff_exists_basis (Module.Free.chooseBasis k A) hR).mpr
    ⟨Module.Free.chooseBasis k A, b, ?_⟩
  have h2 := congrArg (TensorProduct.comm k A A) hb
  rwa [TensorProduct.comm_comm, map_sum] at h2

/-- Linear forms `f` with `f(S²(a) b) = f(b a)`, such as the quantum trace in a finite-dimensional
module, go to central elements. -/
theorem drinfeldMap_mul_comm (hR : IsUniversalRMatrix k R) {f : Module.Dual k A}
    (hf : ∀ a b, f (antipode k (antipode k a) * b) = f (b * a)) (x : A) :
    x * drinfeldMap k R f = drinfeldMap k R f * x := by
  obtain ⟨z, rfl⟩ := hR.antipode_bijective.2 x
  set i₁ : A →ₐ[k] A ⊗[k] A := Algebra.TensorProduct.includeLeft
  set i₂ : A →ₐ[k] A ⊗[k] A := Algebra.TensorProduct.includeRight
  have hΔ : toConv (comul : A →ₗ[k] A ⊗[k] A) =
      toConv i₁.toLinearMap * toConv i₂.toLinearMap := by
    ext c
    rw [(ℛ k c).convMul_apply]
    simp [i₁, i₂, (ℛ k c).eq]
  have h1 : toConv (i₁.toLinearMap ∘ₗ antipode k) * toConv (comul : A →ₗ[k] A ⊗[k] A) =
      toConv i₂.toLinearMap := by
    rw [hΔ, ← mul_assoc, toConv_comp_antipode_mul, one_mul]
  have h2 : toConv (comul ∘ₗ antipode k : A →ₗ[k] A ⊗[k] A) * toConv i₁.toLinearMap =
      toConv (i₂.toLinearMap ∘ₗ antipode k) := by
    have h : toConv (comul ∘ₗ antipode k : A →ₗ[k] A ⊗[k] A) *
        toConv (comul : A →ₗ[k] A ⊗[k] A) = 1 :=
      toConv_comp_antipode_mul (Bialgebra.comulAlgHom k A)
    rw [hΔ, ← mul_assoc] at h
    calc _ = toConv (comul ∘ₗ antipode k : A →ₗ[k] A ⊗[k] A) * toConv i₁.toLinearMap *
          (toConv i₂.toLinearMap * toConv (i₂.toLinearMap ∘ₗ antipode k)) := by
          rw [toConv_mul_comp_antipode, mul_one]
      _ = _ := by rw [← mul_assoc, h, one_mul]
  have h1' : ∑ i ∈ (ℛ k z).index, (antipode k (antipode k ((ℛ k z).right i)) ⊗ₜ[k] (1 : A)) *
      comul (R := k) (antipode k ((ℛ k z).left i)) = (1 : A) ⊗ₜ[k] antipode k z := by
    have h := congrArg (fun F => F.ofConv (antipode k z)) h1
    simp only [LinearMap.convMul_apply] at h
    rw [comul_antipode_eq_sum _ _ _ (ℛ k z).eq.symm] at h
    simpa [i₁, i₂] using h
  have h2' : ∑ i ∈ (ℛ k z).index, comul (R := k) (antipode k ((ℛ k z).left i)) *
      ((ℛ k z).right i ⊗ₜ[k] (1 : A)) = (1 : A) ⊗ₜ[k] antipode k z := by
    have h := congrArg (fun F => F.ofConv z) h2
    simp only [(ℛ k z).convMul_apply] at h
    simpa [i₁, i₂] using h
  have hl : ∀ (w : A) (X : A ⊗[k] A), TensorProduct.lid k A (f.rTensor A
      ((1 : A) ⊗ₜ[k] w * X)) = w * TensorProduct.lid k A (f.rTensor A X) := by
    intro w X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp [mul_add, hX, hY]
    | tmul a b => simp
  have hr : ∀ (w : A) (X : A ⊗[k] A), TensorProduct.lid k A (f.rTensor A
      (X * (1 : A) ⊗ₜ[k] w)) = TensorProduct.lid k A (f.rTensor A X) * w := by
    intro w X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp [add_mul, hX, hY]
    | tmul a b => simp
  have hc : ∀ (w : A) (X : A ⊗[k] A), f.rTensor A
      ((antipode k (antipode k w) ⊗ₜ[k] (1 : A)) * X) = f.rTensor A (X * (w ⊗ₜ[k] (1 : A))) := by
    intro w X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp [add_mul, mul_add, hX, hY]
    | tmul a b => simp [hf]
  have h3 : ∑ i ∈ (ℛ k z).index, f.rTensor A ((antipode k (antipode k ((ℛ k z).right i)) ⊗ₜ[k]
        (1 : A)) * comul (R := k) (antipode k ((ℛ k z).left i)) *
          (TensorProduct.comm k A A R * R)) =
      ∑ i ∈ (ℛ k z).index, f.rTensor A (TensorProduct.comm k A A R * R *
        (comul (R := k) (antipode k ((ℛ k z).left i)) * ((ℛ k z).right i ⊗ₜ[k] (1 : A)))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← hR.comm_mul_mul_comul, hc, mul_assoc]
  rw [← map_sum, ← map_sum, ← Finset.sum_mul, ← Finset.mul_sum, h1', h2'] at h3
  exact (hl _ _).symm.trans ((congrArg (TensorProduct.lid k A) h3).trans (hr _ _))

end General

section Field

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- On the restricted dual, spanned by the matrix coefficients of the finite-dimensional modules,
the Drinfeld map is the homomorphism of Rosso. -/
theorem drinfeldMap_eq_rossoHom (R : A ⊗[k] A) (x : finiteDual k A) :
    drinfeldMap k R x.1.ofConv = rossoHom R x := by
  have h : ∀ (f : Module.Dual k A) (X : A ⊗[k] A),
      TensorProduct.lid k A (f.rTensor A X) = HopfAlgebra.secondLegs X f := by
    intro f X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp [hX, hY]
    | tmul a b => simp [HopfAlgebra.secondLegs, HopfAlgebra.firstLegs]
  exact h _ _

/-- The Drinfeld map of the flip of `R` is the Drinfeld–Reshetikhin map of `R`, which contracts the
second leg of `R₂₁ R`. -/
theorem drinfeldMap_comm (R : A ⊗[k] A) :
    drinfeldMap k (TensorProduct.comm k A A R) = HopfAlgebra.drinfeldReshetikhinMap R := by
  have h : ∀ (f : Module.Dual k A) (X : A ⊗[k] A),
      contractSnd k X f = HopfAlgebra.firstLegs X f := by
    intro f X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp [hX, hY]
    | tmul a b => simp [HopfAlgebra.firstLegs]
  refine LinearMap.ext fun f => ?_
  rw [drinfeldMap_eq_contractSnd, TensorProduct.comm_comm]
  exact h _ _

end Field

/-! ### The quantum double of a finite group -/

section GroupDouble

variable (k G : Type*) [Field k] [Group G] [Fintype G] [DecidableEq G]

/-- For the quantum double of the group algebra of a finite group `G`, with basis `δ_g ⊗ h`, the
Drinfeld map sends the form that reads the coefficient of `δ_x ⊗ y` to `δ_{x y x⁻¹} ⊗ x`. -/
theorem drinfeldMap_groupCoeff (x y : G) :
    drinfeldMap k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))
        (DrinfeldDouble.groupCoeff k G x y) =
      DrinfeldDouble.inl k (MonoidAlgebra k G) (DrinfeldDouble.groupForm k G (x * y * x⁻¹)) *
        DrinfeldDouble.inr k (MonoidAlgebra k G) (MonoidAlgebra.single x 1) := by
  have h : drinfeldMap k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))
      (DrinfeldDouble.groupCoeff k G x y) = TensorProduct.lid k _
        ((DrinfeldDouble.groupCoeff k G x y).rTensor _
          (TensorProduct.comm k _ _ (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) *
            DrinfeldDouble.rMatrix k (MonoidAlgebra k G))) := rfl
  rw [h, DrinfeldDouble.comm_rMatrix_mul_rMatrix_group]
  simp [map_sum, DrinfeldDouble.groupCoeff_inl_mul_inr]

end GroupDouble

end DrinfeldMapSanity

end Published3
