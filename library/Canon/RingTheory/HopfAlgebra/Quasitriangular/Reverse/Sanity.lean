import Canon.RingTheory.HopfAlgebra.Quasitriangular.Reverse
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

namespace ReverseRMatrixSanity

open TensorProduct CategoryTheory HopfAlgebra

/-- The group algebra `ℚ[ℤ]`, `ℤ` written multiplicatively. -/
abbrev Hq : Type := MonoidAlgebra ℚ (Multiplicative ℤ)

/-- The generator `g` of `ℤ`, as a group-like element of `ℚ[ℤ]`. -/
noncomputable abbrev g : Hq := MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1

/-- The inverse `g⁻¹` of the generator. -/
noncomputable abbrev gInv : Hq := MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) 1

/-- The test element `R = g ⊗ 1` of `ℚ[ℤ] ⊗ ℚ[ℤ]`: a unit, not symmetric under the flip. -/
noncomputable abbrev Rg : Hq ⊗[ℚ] Hq := g ⊗ₜ 1

/-- `g g⁻¹ = 1`. -/
theorem g_mul_gInv : g * gInv = 1 := by
  rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, add_neg_cancel, ofAdd_zero, mul_one,
    MonoidAlgebra.one_def]

/-- `g⁻¹ g = 1`. -/
theorem gInv_mul_g : gInv * g = 1 := by
  rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, neg_add_cancel, ofAdd_zero, mul_one,
    MonoidAlgebra.one_def]

/-- The value computed: for `R = g ⊗ 1`, `(R₂₁)⁻¹ = 1 ⊗ g⁻¹`. -/
theorem reverseRMatrix_Rg : reverseRMatrix Rg = 1 ⊗ₜ gInv := by
  have h1 : (1 ⊗ₜ[ℚ] g : Hq ⊗[ℚ] Hq) * 1 ⊗ₜ gInv = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, g_mul_gInv, Algebra.TensorProduct.one_def]
  have h2 : (1 ⊗ₜ[ℚ] gInv : Hq ⊗[ℚ] Hq) * 1 ⊗ₜ g = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, gInv_mul_g, Algebra.TensorProduct.one_def]
  have hc : TensorProduct.comm ℚ Hq Hq Rg = 1 ⊗ₜ g := TensorProduct.comm_tmul _ _ _ _ _
  rw [reverseRMatrix, hc]
  exact (Ring.inverse_unit ⟨1 ⊗ₜ g, 1 ⊗ₜ gInv, h1, h2⟩ :)

/-- The functional `x ⊗ y ↦ ε(x) y` used to tell elements of `ℚ[ℤ] ⊗ ℚ[ℤ]` apart. -/
noncomputable def counitLeft : Hq ⊗[ℚ] Hq →ₗ[ℚ] Hq :=
  (TensorProduct.lid ℚ Hq).toLinearMap ∘ₗ TensorProduct.map Coalgebra.counit LinearMap.id

/-- `counitLeft (x ⊗ y) = ε(x) y`. -/
theorem counitLeft_tmul (x y : Hq) : counitLeft (x ⊗ₜ y) = Coalgebra.counit (R := ℚ) x • y := by
  simp [counitLeft]

/-- `g ≠ g⁻¹` in `ℚ[ℤ]`. -/
theorem g_ne_gInv : g ≠ gInv := by
  intro h
  have := MonoidAlgebra.single_left_injective (R := ℚ) (M := Multiplicative ℤ) one_ne_zero h
  exact absurd (Multiplicative.ofAdd.injective this) (by decide)

/-- `g⁻¹ ≠ 1` in `ℚ[ℤ]`. -/
theorem gInv_ne_one : gInv ≠ 1 := by
  intro h
  rw [MonoidAlgebra.one_def] at h
  have := MonoidAlgebra.single_left_injective (R := ℚ) (M := Multiplicative ℤ) one_ne_zero h
  exact absurd (Multiplicative.ofAdd.injective this) (by decide)

/-- Mis-reading ⸤`R₂₁`, no inverse⸥ fails: `(R₂₁)⁻¹ ≠ R₂₁` at `R = g ⊗ 1`. -/
theorem reverseRMatrix_Rg_ne_comm : reverseRMatrix Rg ≠ TensorProduct.comm ℚ Hq Hq Rg := by
  rw [reverseRMatrix_Rg, TensorProduct.comm_tmul]
  intro h
  have := congrArg counitLeft h
  simp only [counitLeft_tmul, Bialgebra.counit_one, one_smul] at this
  exact g_ne_gInv this.symm

/-- Mis-reading ⸤`R⁻¹`, no flip⸥ fails: `(R₂₁)⁻¹ ≠ R⁻¹ = g⁻¹ ⊗ 1` at `R = g ⊗ 1`. -/
theorem reverseRMatrix_Rg_ne_inv : reverseRMatrix Rg ≠ gInv ⊗ₜ 1 := by
  rw [reverseRMatrix_Rg]
  intro h
  have := congrArg counitLeft h
  simp only [counitLeft_tmul, Bialgebra.counit_one, one_smul, gInv,
    MonoidAlgebra.counit_single] at this
  exact gInv_ne_one (by simpa [gInv] using this)

/-- Mis-reading ⸤the identity⸥ fails: `(R₂₁)⁻¹ ≠ R` at `R = g ⊗ 1`. -/
theorem reverseRMatrix_Rg_ne_self : reverseRMatrix Rg ≠ Rg := by
  rw [reverseRMatrix_Rg]
  intro h
  have := congrArg counitLeft h
  simp only [counitLeft_tmul, Bialgebra.counit_one, one_smul, g,
    MonoidAlgebra.counit_single] at this
  exact gInv_ne_one (by simpa using this)

/-- The involution, at the computed value: `((R₂₁)⁻¹)₂₁⁻¹ = g ⊗ 1`. -/
theorem reverseRMatrix_reverseRMatrix_Rg : reverseRMatrix (reverseRMatrix Rg) = Rg := by
  have hR : IsUnit Rg := by
    refine ⟨⟨g ⊗ₜ 1, gInv ⊗ₜ 1, ?_, ?_⟩, rfl⟩
    · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, g_mul_gInv,
        Algebra.TensorProduct.one_def]
    · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, gInv_mul_g,
        Algebra.TensorProduct.one_def]
  exact reverseRMatrix_reverseRMatrix hR

section Printed

variable {k : Type} {H : Type} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- EGNO Remark 8.3.2, first clause: if `(H, R)` is quasitriangular then so is `(H, (R₂₁)⁻¹)`. -/
theorem printed_isQuasitriangular {R : H ⊗[k] H} (hR : IsQuasitriangular R) :
    IsQuasitriangular (reverseRMatrix R) :=
  hR.reverse

/-- EGNO Definition 8.3.3: for a triangular `(H, R)` (`R⁻¹ = R₂₁`) the change of sign does
nothing: `(R₂₁)⁻¹ = R`. -/
theorem reverseRMatrix_of_triangular {R : H ⊗[k] H}
    (h₁ : R * TensorProduct.comm k H H R = 1) (h₂ : TensorProduct.comm k H H R * R = 1) :
    reverseRMatrix R = R := by
  rw [reverseRMatrix]
  exact (Ring.inverse_unit ⟨TensorProduct.comm k H H R, R, h₂, h₁⟩ :)

/-- The junk value: where `R₂₁` is not a unit, `reverseRMatrix R = 0` (here `R = 0`). -/
theorem reverseRMatrix_zero : reverseRMatrix (0 : H ⊗[k] H) = 0 := by
  rw [reverseRMatrix, map_zero, Ring.inverse_zero]

end Printed

section Category

variable {k : Type} {U : Type} [Field k] [Ring U] [HopfAlgebra k U] {R : U ⊗[k] U}

/-- EGNO Remark 8.3.2, second clause, against Mathlib's carrier of Definition 8.1.4: the braiding
of `Rep(H, (R₂₁)⁻¹)` is the braiding of `reverseBraiding (Rep(H, R))`. -/
theorem printed_braiding_eq_reverseBraiding (hR : IsQuasitriangular R) (X Y : FDRep k U) :
    (BraidedCategory.braiding (C := BraidedFDRep hR.reverse) X Y).hom =
      (@BraidedCategory.braiding (BraidedFDRep hR) _ _ (reverseBraiding _) X Y).hom :=
  BraidedFDRep.braiding_reverse hR X Y

end Category

end ReverseRMatrixSanity
