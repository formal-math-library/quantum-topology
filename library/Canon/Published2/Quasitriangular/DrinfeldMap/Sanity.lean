/-
Tests for the Drinfeld–Reshetikhin map.
-/
import Canon.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.DrinfeldMapTrace
import Canon.Published2.Quasitriangular.DrinfeldMap

/-!
# Tests for `Published2.Quasitriangular.drinfeldMap`

The map is written out for an R-matrix given as a sum, and for the flip of an R-matrix. It is
bijective exactly for factorizable Hopf algebras, such as the Drinfeld double, and has rank one for
a triangular Hopf algebra. It sends the counit to `1` and quantum characters to central elements.
-/

namespace Published2.Quasitriangular.DrinfeldMapSanity

open TensorProduct Coalgebra HopfAlgebra

section Algebra

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- For `R = ∑ aᵢ ⊗ bᵢ` the image of `f` is `∑ f(aᵢ bⱼ) bᵢ aⱼ`. -/
theorem drinfeldMap_sum {ι : Type*} (s : Finset ι) (a b : ι → A) (f : Module.Dual k A) :
    drinfeldMap k (∑ i ∈ s, a i ⊗ₜ[k] b i) f =
      ∑ i ∈ s, ∑ j ∈ s, f (a i * b j) • (b i * a j) := by
  simp [drinfeldMap, Finset.sum_mul_sum, map_sum]

/-- For the flip of `R` the linear form stands on the first factor of `R₂₁ R`. -/
theorem drinfeldMap_comm (R : A ⊗[k] A) (f : Module.Dual k A) :
    drinfeldMap k (TensorProduct.comm k A A R) f =
      TensorProduct.lid k A (f.rTensor A (TensorProduct.comm k A A R * R)) := by
  have h1 : ∀ X Y : A ⊗[k] A, TensorProduct.comm k A A (X * Y) =
      TensorProduct.comm k A A X * TensorProduct.comm k A A Y :=
    fun X Y => map_mul (Algebra.TensorProduct.comm k A A) X Y
  have h2 : ∀ X : A ⊗[k] A, TensorProduct.rid k A (f.lTensor A (TensorProduct.comm k A A X)) =
      TensorProduct.lid k A (f.rTensor A X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp only [map_add, hX, hY]
    | tmul a b => simp
  rw [← h2, h1]
  rfl

/-- For `R = E₁₂ ⊗ E₂₁` in two by two matrices the entry in the upper left corner goes to `E₂₂`. -/
theorem drinfeldMap_single : drinfeldMap ℚ
    ((Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₜ[ℚ]
      (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ)) (Matrix.entryLinearMap ℚ ℚ 0 0) =
    Matrix.single 1 1 1 := by
  simp [drinfeldMap]

end Algebra

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- A Hopf algebra with universal R-matrix is factorizable exactly when the map is bijective. -/
theorem isFactorizable_iff : Hopf.IsFactorizable k R ↔
    Hopf.IsUniversalRMatrix k R ∧ Function.Bijective (drinfeldMap k R) :=
  ⟨fun h => ⟨h.toIsUniversalRMatrix, h.bijective⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The map of the Drinfeld double of a finite-dimensional Hopf algebra is bijective. -/
theorem bijective_double (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] :
    Function.Bijective (drinfeldMap k (Hopf.DrinfeldDouble.rMatrix k H)) :=
  (isFactorizable_iff.1 (Hopf.DrinfeldDouble.isFactorizable_rMatrix k H)).2

/-- The map of a universal R-matrix sends the counit to `1`. -/
theorem drinfeldMap_counit (hR : Hopf.IsUniversalRMatrix k R) :
    drinfeldMap k R (counit (A := A)) = 1 :=
  hR.contractSnd_monodromy_counit

/-- The counit of the image of a linear form is its value at `1`. -/
theorem counit_drinfeldMap (hR : Hopf.IsUniversalRMatrix k R) (f : Module.Dual k A) :
    counit (R := k) (drinfeldMap k R f) = f 1 :=
  hR.counit_contractSnd_monodromy f

/-- For a triangular Hopf algebra the image of `f` is the scalar `f(1)`. -/
theorem drinfeldMap_triangular (hR : Hopf.IsTriangular k R) (f : Module.Dual k A) :
    drinfeldMap k R f = f 1 • (1 : A) := by
  change TensorProduct.rid k A (f.lTensor A (TensorProduct.comm k A A R * R)) = _
  rw [hR.flip_mul, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- If `T` is inverse to the antipode, then `∑ (1 ⊗ T(x₂)) Δ(x₁) = x ⊗ 1`. -/
private theorem sum_mul_comul {T : A →ₗ[k] A} (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) (x : A) :
    ∑ i ∈ (ℛ k x).index, ((1 : A) ⊗ₜ[k] T ((ℛ k x).right i)) *
      comul (R := k) ((ℛ k x).left i) = x ⊗ₜ[k] (1 : A) := by
  have h0 : ∀ y : A, LinearMap.mul' k A (TensorProduct.comm k A A (T.lTensor A (comul y))) =
      algebraMap k A (counit y) := by
    intro y
    have h := Hopf.sum_antipodeInv_mul hT hT' _ _ _ (ℛ k y).eq
    conv_lhs => rw [← (ℛ k y).eq]
    simpa using h
  have h1 : ∀ y z : A, ((1 : A) ⊗ₜ[k] T z) * comul (R := k) y =
      (LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ T.lTensor A).lTensor A
        (TensorProduct.assoc k A A A (comul (R := k) y ⊗ₜ[k] z)) := by
    intro y z
    rw [← (ℛ k y).eq]
    simp [Finset.mul_sum, map_sum, TensorProduct.sum_tmul]
  have h := Coalgebra.coassoc_apply (R := k) x
  rw [← (ℛ k x).eq] at h
  simp only [h1, ← map_sum]
  rw [map_sum] at h
  simp only [LinearMap.rTensor_tmul] at h
  rw [h, map_sum, map_sum]
  simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe, h0,
    Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rw [← TensorProduct.sum_tmul, Hopf.sum_counit_right_smul]

/-- The quantum trace in a representation goes to a central element. -/
theorem drinfeldMap_quantumCharacter_comm {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] (hR : Hopf.IsUniversalRMatrix k R)
    (ρ : A →ₐ[k] Module.End k V) {g : A}
    (hg : Hopf.IsPivotalElem k g) (x : A) :
    x * drinfeldMap k R (Hopf.quantumCharacter ρ g) =
      drinfeldMap k R (Hopf.quantumCharacter ρ g) * x := by
  set f := Hopf.quantumCharacter ρ g with hf
  have hg1 : g * antipode k g = 1 := hg.isGroupLikeElem.mul_antipode_cancel
  have hg2 : antipode k g * g = 1 := hg.isGroupLikeElem.antipode_mul_cancel
  let T : A →ₗ[k] A := LinearMap.mulLeft k (antipode k g) ∘ₗ LinearMap.mulRight k g ∘ₗ antipode k
  have hTa : ∀ y, T y = antipode k g * (antipode k y * g) := fun y => rfl
  have hT : ∀ y, T (antipode k y) = y := by
    intro y
    rw [hTa, hg.antipode_antipode, mul_assoc, mul_assoc, hg2, mul_one, ← mul_assoc, hg2, one_mul]
  have hgg : antipode k (antipode k g) = g := by
    rw [hg.antipode_antipode, mul_assoc, hg1, mul_one]
  have hT' : ∀ y, antipode k (T y) = y := by
    intro y
    rw [hTa, antipode_mul_antidistrib, antipode_mul_antidistrib, hg.antipode_antipode y, hgg,
      mul_assoc, mul_assoc, mul_assoc, hg2, mul_one, ← mul_assoc, hg2, one_mul]
  have hcyc : ∀ (y : A) (X : A ⊗[k] A), Hopf.contractSnd k (((1 : A) ⊗ₜ[k] T y) * X) f =
      Hopf.contractSnd k (X * ((1 : A) ⊗ₜ[k] antipode k y)) f := by
    intro y X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp only [mul_add, add_mul, map_add, LinearMap.add_apply, hX, hY]
    | tmul a b =>
      have h1 : f (T y * b) = f (b * antipode k y) := by
        rw [hTa, hf]
        simp only [Hopf.quantumCharacter, LinearMap.comp_apply, LinearMap.mul_apply',
          AlgHom.toLinearMap_apply]
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hg1, one_mul, mul_assoc, map_mul,
          LinearMap.trace_mul_comm, ← map_mul, mul_assoc]
      simp [h1]
  change x * Hopf.contractSnd k (TensorProduct.comm k A A R * R) f =
    Hopf.contractSnd k (TensorProduct.comm k A A R * R) f * x
  rw [← Hopf.contractSnd_tmul_one_mul, ← Hopf.contractSnd_mul_tmul_one]
  conv_lhs => rw [← sum_mul_comul hT hT' x]
  conv_rhs => rw [← Hopf.sum_comul_mul_one_tmul_antipode (k := k) x]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, hcyc, ← hR.comm_mul_mul_comul, mul_assoc]

end Published2.Quasitriangular.DrinfeldMapSanity
